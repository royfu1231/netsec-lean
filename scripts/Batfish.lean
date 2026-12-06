import Lean.Data.Json
import NetSec.Examples.Home

/-!
Cross-check the home model against Batfish (milestone 2.5).

    lake env lean --run scripts/Batfish.lean junos   -- the router as a Juniper SRX configuration
    lake env lean --run scripts/Batfish.lean flows   -- test flows with the model's answers

Batfish reads too little of `iptables-save` to check `examples/home.rules` itself (README
section 12), so `scripts/batfish_check.py` gives it this translation instead. The translation
starts from `HomeConfig`, the definitions the theorems are about. For each hop it decides every
interface and conntrack test for a new connection and spreads what is left into terms, one Junos
term or policy each: `INPUT` becomes an input filter on every interface, `FORWARD` a security
policy per pair of zones, DNAT a destination-NAT rule. It refuses what it cannot say instead of
guessing: an opaque condition other than the one below, a negated packet test, one field tested
twice in a term, ports without a protocol, DNAT to the router itself, an `INPUT` rule for none of
the router's addresses. The one opaque condition, `-m limit` on ICMP to the router, counts as
under the limit, here and in the flows.
-/

open NetSec

/-- What `iptables-save` does not record: each interface's Junos name, the router's address and
subnet on that side, the side's locations in `Home.net` (sends, router, receives), and a host
there that sends the test flows. -/
structure Side where
  name : String
  junos : String
  addr : BitVec 32
  len : Nat
  send : Fin 13
  router : Fin 13
  recv : Fin 13
  host : BitVec 32

def plan : List Side := [
  ⟨"wan0", "ge-0/0/0", ipv4 198 51 100 1, 24, 0, 6, 1, ipv4 203 0 113 7⟩,
  ⟨"guest0", "ge-0/0/1", ipv4 192 168 50 1, 24, 2, 7, 3, ipv4 192 168 50 5⟩,
  ⟨"lan0", "ge-0/0/2", ipv4 192 168 1 1, 24, 4, 8, 5, ipv4 192 168 1 5⟩,
  ⟨"wg0", "ge-0/0/3", ipv4 10 8 0 1, 24, 10, 12, 11, ipv4 10 8 0 2⟩]

/-- The internet router behind `wan0`. -/
def gateway : BitVec 32 := ipv4 198 51 100 254

/-- The plan agrees with `Home.net`: each side's three locations sit behind its interface. -/
example : plan.all fun s => [s.send, s.router, s.recv].all (Home.side · == some s.name) := by
  decide

/-- The opaque condition taken to hold: `-m limit --limit 5/sec`, the last `INPUT` rule. -/
def limit : Nat := 0

example : HomeConfig.input.getLast?.map (·.m) = some (.and (.proto 1#8) (.opaque limit)) := rfl

def dotted (a : BitVec 32) : String :=
  ".".intercalate ([24, 16, 8, 0].map fun s => toString ((a.toNat >>> s) % 256))

def pfx (a : BitVec 32) (n : Nat) : String := s!"{dotted a}/{n}"

/-- Packet-field tests that must all hold. -/
abbrev Term := List Match

/-- `m` as terms, any of which must hold, on a hop with interfaces `io`, for a new connection
whose opaque conditions hold. -/
def terms (io : Ifaces) : Match → Except String (List Term)
  | .any => pure [[]]
  | .opaque i => if i = limit then pure [[]] else throw s!"opaque condition {i}"
  | .ct s => pure (if s = .new then [[]] else [])
  | .iif x => pure (if io.iif = some x then [[]] else [])
  | .oif x => pure (if io.oif = some x then [[]] else [])
  | .and a b => do
    let tb ← terms io b
    return (← terms io a).flatMap fun t => tb.map (t ++ ·)
  | .or a b => return (← terms io a) ++ (← terms io b)
  | .not a => do
    let ta ← terms io a
    if ta.isEmpty then pure [[]]
    else if ta.any (·.isEmpty) then pure []
    else throw s!"negated packet test: {reprStr a}"
  | m => pure [[m]]

/-- One term's tests, by field. -/
structure Fields where
  src : Option (BitVec 32 × Nat) := none
  dst : Option (BitVec 32 × Nat) := none
  proto : Option (BitVec 8) := none
  ports : Option (BitVec 16 × BitVec 16) := none

def fields (t : Term) : Except String Fields := do
  let bad (why : String) : Except String Fields := throw s!"{why} in {reprStr t}"
  let mut f : Fields := {}
  for m in t do
    f ← match m with
      | .srcPrefix a n => if f.src.isNone then pure { f with src := some (a, n) } else bad "two"
      | .dstPrefix a n => if f.dst.isNone then pure { f with dst := some (a, n) } else bad "two"
      | .proto p => if f.proto.isNone then pure { f with proto := some p } else bad "two"
      | .dportRange lo hi =>
        if f.ports.isSome then bad "two"
        else if hi.toNat < lo.toNat then bad "empty port range"
        else pure { f with ports := some (lo, hi) }
      | _ => bad s!"untranslated test {reprStr m}"
  if f.ports.isSome && f.proto.isNone then bad "ports without a protocol" else pure f

def ports (lo hi : BitVec 16) : String :=
  if lo == hi then toString lo.toNat else s!"{lo.toNat}-{hi.toNat}"

/-- A firewall-filter term; `dsts` are its destination addresses, any of which may match. -/
def filterTerm (filter name : String) (f : Fields) (dsts : List String) (act : Action) :
    List String :=
  let p := s!"set firewall family inet filter {filter} term {name}"
  (f.src.toList.map fun (a, n) => s!"{p} from source-address {pfx a n}") ++
  (dsts.map (s!"{p} from destination-address {·}")) ++
  (f.proto.toList.map (s!"{p} from protocol {·.toNat}")) ++
  (f.ports.toList.map fun (lo, hi) => s!"{p} from destination-port {ports lo hi}") ++
  [s!"{p} then {match act with | .accept => "accept" | .drop => "discard"}"]

/-- Side `s`'s input filter: DNAT candidates pass on to NAT and `FORWARD`, packets for the
router's own addresses go through `INPUT`, everything else passes. -/
def inputFilter (s : Side) : Except String (List String) := do
  let io : Ifaces := { iif := some s.name }
  let own := plan.map (·.addr)
  let name := s!"IN-{s.name}"
  let mut out := []
  for (d, i) in HomeConfig.dnat.zipIdx do
    for (t, j) in (← terms io d.m).zipIdx do
      let f ← fields t
      out := out ++ filterTerm name s!"dnat{i}-{j}" { f with dst := none }
        (f.dst.toList.map fun (a, n) => pfx a n) .accept
  for (r, i) in HomeConfig.input.zipIdx do
    for (t, j) in (← terms io r.m).zipIdx do
      let f ← fields t
      let dsts := own.filter fun a => f.dst.all fun (b, n) => inPrefix b n a
      if dsts.isEmpty then throw s!"INPUT rule for none of the router's addresses: {reprStr t}"
      out := out ++ filterTerm name s!"in{i}-{j}" { f with dst := none } (dsts.map (pfx · 32))
        r.action
  return out ++ filterTerm name "in-policy" {} (own.map (pfx · 32)) HomeConfig.inputPolicy ++
    [s!"set firewall family inet filter {name} term transit then accept",
     s!"set interfaces {s.junos} unit 0 family inet filter input {name}"]

def addrName : Option (BitVec 32 × Nat) → String
  | none => "any"
  | some (a, n) => s!"a{(dotted a).replace "." "_"}_{n}"

def appName (f : Fields) : String :=
  match f.proto, f.ports with
  | none, _ => "any"
  | some p, none => s!"p{p.toNat}"
  | some p, some (lo, hi) => s!"p{p.toNat}-{lo.toNat}-{hi.toNat}"

/-- A security policy, with the address-book entries and application it names. -/
def policy (p name : String) (f : Fields) (act : Action) : List String :=
  let q := s!"{p} {name}"
  ([f.src, f.dst].filterMap id |>.map fun (a, n) =>
    s!"set security address-book global address {addrName (some (a, n))} {pfx a n}") ++
  (f.proto.toList.map fun pr => s!"set applications application {appName f} protocol {pr.toNat}") ++
  (f.ports.toList.map fun (lo, hi) =>
    s!"set applications application {appName f} destination-port {ports lo hi}") ++
  [s!"{q} match source-address {addrName f.src}",
   s!"{q} match destination-address {addrName f.dst}",
   s!"{q} match application {appName f}",
   s!"{q} then {match act with | .accept => "permit" | .drop => "deny"}"]

/-- `FORWARD` for every pair of zones, the same zone included (a packet sent back out the
interface it came in on). -/
def policies : Except String (List String) := do
  let mut out := []
  for x in plan do
    for y in plan do
      let io : Ifaces := { iif := some x.name, oif := some y.name }
      let p := s!"set security policies from-zone {x.name} to-zone {y.name} policy"
      for (r, i) in HomeConfig.forward.zipIdx do
        for (t, j) in (← terms io r.m).zipIdx do
          out := out ++ policy p s!"{x.name}-{y.name}-{i}-{j}" (← fields t) r.action
      out := out ++ policy p s!"{x.name}-{y.name}-policy" {} HomeConfig.forwardPolicy
  return out ++ ["set security policies default-policy deny-all"]

def dnatRules : Except String (List String) := do
  -- The input filter passes DNAT candidates by, so this would skip `INPUT`.
  if let some d := HomeConfig.dnat.find? fun d => plan.any (·.addr == d.toAddr) then
    throw s!"DNAT to the router's own address {dotted d.toAddr}"
  let mut out := HomeConfig.dnat.zipIdx.map fun (d, i) =>
    s!"set security nat destination pool d{i} address {pfx d.toAddr 32}" ++
      ((d.toPort.map (s!" port {·.toNat}")).getD "")
  for x in plan do
    let rs := s!"set security nat destination rule-set rs-{x.name}"
    let mut rules := []
    for (d, i) in HomeConfig.dnat.zipIdx do
      for (t, j) in (← terms { iif := some x.name } d.m).zipIdx do
        let f ← fields t
        let r := s!"{rs} rule d{i}-{j}"
        let dst := (f.dst.map fun (a, n) => pfx a n).getD "0.0.0.0/0"
        rules := rules ++ (f.src.toList.map fun (a, n) => s!"{r} match source-address {pfx a n}") ++
          [s!"{r} match destination-address {dst}"] ++
          (f.proto.toList.map (s!"{r} match protocol {·.toNat}")) ++
          (f.ports.toList.map fun (lo, hi) => s!"{r} match destination-port {lo.toNat}" ++
            if lo == hi then "" else s!" to {hi.toNat}") ++
          [s!"{r} then destination-nat pool d{i}"]
    unless rules.isEmpty do
      out := out ++ s!"{rs} from zone {x.name}" :: rules
  return out

def config : Except String (List String) := do
  let base := "set system host-name home" :: plan.flatMap fun s =>
    [s!"set interfaces {s.junos} unit 0 family inet address {pfx s.addr s.len}",
     s!"set security zones security-zone {s.name} interfaces {s.junos}.0"]
  return base ++ [s!"set routing-options static route 0.0.0.0/0 next-hop {dotted gateway}"] ++
    (← plan.flatMapM inputFilter) ++ (← policies) ++ (← dnatRules)

/-- TCP 22, 80, 443, 445, UDP 53, 67, 51820 and ICMP (port 0). -/
def services : List (BitVec 8 × BitVec 16) :=
  [(6, 22), (6, 80), (6, 443), (6, 445), (17, 53), (17, 67), (17, 51820), (1, 0)]

/-- The router's addresses, the NAS, another LAN host, a guest, a VPN client, a web server. -/
def targets : List (BitVec 32) :=
  plan.map (·.addr) ++ [ipv4 192 168 1 10, ipv4 192 168 1 20, ipv4 192 168 50 5, ipv4 10 8 0 2,
    ipv4 93 184 216 34]

/-- Every side × target × service as a new connection, with the sides (`self` for the router's
own services) at which `Home.net` can deliver it. Every path is send → router → receive, so two
steps suffice. -/
def flows : List Lean.Json := Id.run do
  let sem := Home.net.concrete fun i _ => i == limit
  let mut out := []
  for s in plan do
    for d in targets do
      for (pr, port) in services do
        let p : Packet := ⟨s.host, d, pr, port, .new⟩
        let seen := (plan.filter fun r => Home.net.reachK sem 2 s.send p r.recv).map (·.name) ++
          if Home.net.reachK sem 2 s.send p 9 then ["self"] else []
        out := out ++ [Lean.Json.mkObj [("iface", s.name), ("src", dotted s.host),
          ("dst", dotted d), ("proto", pr.toNat), ("dport", port.toNat),
          ("model", Lean.toJson seen)]]
  return out

def main : List String → IO UInt32
  | ["junos"] => match config with
    | .ok ls => do IO.println ("\n".intercalate ls); return 0
    | .error e => do IO.eprintln s!"cannot translate: {e}"; return 1
  | ["flows"] => do
    for j in flows do IO.println j.compress
    return 0
  | _ => do IO.eprintln "usage: junos | flows"; return 1
