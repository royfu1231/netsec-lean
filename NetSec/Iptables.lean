module

public import NetSec.PacketFilter

/-!
# Reading `iptables-save` output (milestone 1.5)

**Outside the trusted base.** Nothing in this file is proved. `scripts/GenConfig.lean` uses it to
print a Lean file with the parsed rules, and the theorems are about that printed file, so review
it against the source rules.

The one rule the reader must keep: never make a rule match *more definitely* than iptables does.
* An extra `Match.opaque` conjunct is always safe: the approximations of Step 1 treat it as
  unknown, and the real semantics may resolve it to `true`. So anything the model cannot
  interpret (`-i eth+` wildcards, `-f`, `--sport`, other module options, module options used
  outside their module) becomes a fresh opaque condition.
* `-i x` and `-o x` become `Match.iif x` and `Match.oif x` (milestone 2.6); `-i +` matches every
  interface. Names other than letters, digits and `._-` are an error.
* Dropping a condition, dropping a rule, or misreading one is not safe, so everything else that
  is not understood (unknown targets, unknown single-dash options, old-style `--opt ! x`
  negation, DNAT ranges, non-contiguous netmasks, unbalanced quotes, repeated tables) is an
  error with a line number.
* Only `filter` (`INPUT`, `FORWARD`) and `nat` (`PREROUTING`) are read, with user chains inlined
  for both `-j` and `-g`.
  The generated file lists the rules of every other built-in chain or table as not modelled.
-/

public section

namespace NetSec.Iptables

inductive Target where
  | verdict (a : Action)
  | ret
  | skip
  | call (chain : String)
  | goto (chain : String)
  | dnat (addr : BitVec 32) (port : Option (BitVec 16))

/-- One `-A` line, not yet parsed. -/
structure Raw where
  table : String
  chain : String
  line : Nat
  toks : List String

/-- What the reader produces. Every rule keeps the source lines it came from. -/
structure Config where
  inputPolicy : Action := .accept
  input : List (List Nat × Rule) := []
  forwardPolicy : Action := .accept
  forward : List (List Nat × Rule) := []
  dnat : List (List Nat × Dnat) := []
  /-- Text and source line of each opaque occurrence; the index is its id. -/
  opaques : Array String := #[]
  /-- `table chain` and rule count for every chain that is not modelled. -/
  ignored : List (String × Nat) := []
  source : Array String := #[]

/-- Parser state: the opaque conditions seen so far. -/
abbrev P := StateT (Array String) (Except String)

/-- A fresh opaque condition. Every occurrence gets its own id, because the same text can
evaluate differently at different rules (`-m statistic`, `-m limit`, `-m recent`). -/
def opaqueOf (line : Nat) (text : String) : P Match := do
  let tbl ← get
  set (tbl.push s!"{text} (l.{line})")
  pure (.opaque tbl.size)

def mkAnd : Match → Match → Match
  | .any, m | m, .any => m
  | m₁, m₂ => .and m₁ m₂

def mkNot : Match → Match
  | .not m => m
  | m => .not m

def mkOr : List Match → Match
  | [] => .not .any
  | m :: ms => ms.foldl .or m

/-- A plain decimal number. `String.toNat?` alone also accepts `1_000`. -/
def nat? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- Split on whitespace, keeping `"quoted strings"` (with `\"` escapes) whole. -/
def tokenize (s : String) : Except String (List String) := do
  let push (ws : List String) (w : String) := if w.isEmpty then ws else w :: ws
  let (ws, w, q, esc) := s.foldl (init := (([] : List String), "", false, false))
    fun (ws, w, q, esc) c =>
      if esc then (ws, w.push c, q, false)
      else if q && c == '\\' then (ws, w.push c, q, true)
      else if c == '"' then (ws, w.push c, !q, false)
      else if c.isWhitespace && !q then (push ws w, "", q, false)
      else (ws, w.push c, q, false)
  if q || esc then throw "unbalanced quote"
  pure (push ws w).reverse

/-- `[!] -opt arg…` groups, in order. -/
def groups (toks : List String) : Except String (List (Bool × String × List String)) := do
  let (gs, neg) ← toks.foldlM (init := (([] : List (Bool × String × List String)), false))
    fun (gs, neg) t =>
      if t == "!" then
        if neg then throw "double `!`" else pure (gs, true)
      else if t.startsWith "-" then pure ((neg, t, []) :: gs, false)
      else if neg then throw s!"`! {t}`: put `!` before the option it negates"
      else match gs with
        | (n, o, as) :: gs => pure ((n, o, as ++ [t]) :: gs, false)
        | [] => throw s!"unexpected word {t}"
  if neg then throw "`!` at the end of the rule"
  pure gs.reverse

def parseIPv4 (s : String) : Except String (BitVec 32) :=
  match s.splitOn "." |>.map nat? with
  | [some a, some b, some c, some d] =>
    if h : a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 then pure (ipv4 a b c d h)
    else throw s!"bad address {s}"
  | _ => throw s!"bad address {s}"

def parsePrefix (s : String) : Except String (BitVec 32 × Nat) :=
  match s.splitOn "/" with
  | [a] => return (← parseIPv4 a, 32)
  | [a, l] =>
    match nat? l with
    | some n => if n ≤ 32 then return (← parseIPv4 a, n) else throw s!"bad prefix {s}"
    | none => do
      -- Older `iptables-save` prints the mask dotted: `/255.255.255.0` is `/24`.
      let mask := (← parseIPv4 l).toNat
      match (List.range 33).find? (fun n => mask == 2 ^ 32 - 2 ^ (32 - n)) with
      | some n => return (← parseIPv4 a, n)
      | none => throw s!"netmask {s}: not contiguous"
  | _ => throw s!"bad prefix {s}"

def parsePort (s : String) : Except String Nat :=
  match nat? s with
  | some n => if n < 65536 then pure n else throw s!"bad port {s}"
  | none => throw s!"bad port {s} (service names are not supported)"

/-- `N`, `N:M`, `:M` or `N:`. -/
def parsePorts (s : String) : Except String Match := do
  let (lo, hi) ← match s.splitOn ":" with
    | [a] => do let n ← parsePort a; pure (n, n)
    | [a, b] =>
      pure (← if a.isEmpty then pure 0 else parsePort a,
        ← if b.isEmpty then pure 65535 else parsePort b)
    | _ => throw s!"bad port range {s}"
  -- A reversed range such as `60000:29` matches no port: the kernel tests `min ≤ port ≤ max`
  -- (`port_match` in `net/netfilter/xt_tcpudp.c`, and the same in `xt_multiport.c`).
  -- ponytail: no warning is printed; the rule shows up in the generated file next to its source
  -- line. Add a warnings list to `Config` if such typos should be flagged.
  pure (.dportRange (BitVec.ofNat 16 lo) (BitVec.ofNat 16 hi))

def ctOf (line : Nat) (s : String) : P Match :=
  match s with
  | "NEW" => pure (.ct .new)
  | "ESTABLISHED" => pure (.ct .established)
  | "RELATED" => pure (.ct .related)
  | "INVALID" => pure (.ct .invalid)
  | "UNTRACKED" => pure (.ct .untracked)
  | _ => opaqueOf line s!"--ctstate {s}"

def protoNumbers : List (String × Nat) :=
  [("icmp", 1), ("igmp", 2), ("tcp", 6), ("udp", 17), ("ipv6", 41), ("gre", 47), ("esp", 50),
    ("ah", 51), ("sctp", 132), ("udplite", 136)]

/-- Modules whose `--dport` is the destination port. `""`: `-p tcp --dport` without `-m`. -/
def portModules : List String := ["", "tcp", "udp", "sctp", "udplite", "dccp"]

/-- One condition group inside module `mod`; `none` if it does not restrict packets. -/
def cond (line : Nat) (mod o : String) (args : List String) : P (Option Match) := do
  let opq : P (Option Match) :=
    some <$> opaqueOf line (" ".intercalate ((if mod.isEmpty then [] else ["-m", mod]) ++ o :: args))
  match o, args with
  | "-s", [a] | "--source", [a] =>
    let (x, n) ← parsePrefix a
    pure (some (.srcPrefix x n))
  | "-d", [a] | "--destination", [a] =>
    let (x, n) ← parsePrefix a
    pure (some (.dstPrefix x n))
  | "-p", [p] | "--protocol", [p] =>
    -- `-p 0` means every protocol, like `-p all`.
    if p == "all" || p == "0" then return some .any
    match protoNumbers.lookup p.toLower <|> nat? p with
    | some k => if k < 256 then pure (some (.proto (BitVec.ofNat 8 k))) else throw s!"bad protocol {p}"
    | none => opq
  | "--dport", [s] | "--destination-port", [s] =>
    if portModules.contains mod then some <$> parsePorts s else opq
  | "--dports", [s] | "--destination-ports", [s] =>
    if mod != "multiport" then opq else
    let ms ← ((s.splitOn ",").mapM parsePorts : Except String (List Match))
    pure (some (mkOr ms))
  | "--ctstate", [s] | "--state", [s] =>
    if !(mod == "conntrack" && o == "--ctstate" || mod == "state" && o == "--state") then opq
    else some <$> mkOr <$> (s.splitOn ",").mapM (ctOf line)
  | "--comment", _ => if mod == "comment" then pure none else opq
  | "-i", [x] | "--in-interface", [x] | "-o", [x] | "--out-interface", [x] =>
    if x == "+" then pure (some .any)
    -- ponytail: `eth+` (a name prefix) stays opaque; Diekmann's interface algebra decides it.
    else if x.endsWith "+" then opq
    -- The name is printed as a Lean string literal, so keep it to characters needing no escape.
    else if x.isEmpty || !x.all (fun (c : Char) => c.isAlphanum || "._-".contains c) then
      throw s!"bad interface name {x}"
    else pure (some (if o == "-i" || o == "--in-interface" then .iif x else .oif x))
  | _, _ =>
    if o.startsWith "--" || o == "-f" then opq
    else throw s!"unsupported option {o}"

/-- Targets that log or mark and let the packet continue. -/
def nonTerminating : List String :=
  ["LOG", "NFLOG", "ULOG", "MARK", "CONNMARK", "TCPMSS", "CLASSIFY", "SET", "AUDIT", "TRACE",
    "CHECKSUM", "MASQUERADE", "SNAT"]

def parseDnat (s : String) : Except String Target :=
  match s.splitOn ":" with
  | [a] => return .dnat (← parseIPv4 a) none
  | [a, p] => return .dnat (← parseIPv4 a) (some (BitVec.ofNat 16 (← parsePort p)))
  | _ => throw s!"bad --to-destination {s}"

def target (name : String) (opts : List (String × List String)) (chains : List String) :
    Except String Target :=
  match name with
  | "ACCEPT" => pure (.verdict .accept)
  | "DROP" | "REJECT" => pure (.verdict .drop)
  | "RETURN" => pure .ret
  | "DNAT" =>
    match opts.filter (·.1 == "--to-destination") with
    | [(_, [d])] => parseDnat d
    | _ => throw "DNAT needs exactly one --to-destination"
  | _ =>
    if chains.contains name then pure (.call name)
    else if nonTerminating.contains name then pure .skip
    else throw s!"unsupported target {name}"

/-- Parse the words after `-A CHAIN`. `chains` are the user chains of the table. -/
def parseRule (line : Nat) (chains : List String) (toks : List String) : P (Match × Target) := do
  let mut m : Match := .any
  let mut mod := ""
  let mut tgt : Option String := none
  let mut goto := false
  let mut opts : List (String × List String) := []
  for (neg, o, args) in ← groups toks do
    if neg && (tgt.isSome || ["-j", "--jump", "-g", "--goto", "-m", "--match"].contains o) then
      throw s!"`! {o}` is not supported"
    if tgt.isSome && ["-j", "--jump", "-g", "--goto"].contains o then
      throw "two targets in one rule"
    else if tgt.isSome then
      opts := opts ++ [(o, args)]
    else if ["-j", "--jump", "-g", "--goto"].contains o then
      match args with
      | [t] => tgt := some t; goto := o == "-g" || o == "--goto"
      | _ => throw s!"bad {o}"
    else if o == "-m" || o == "--match" then
      match args with
      | [x] => mod := x
      | _ => throw "bad -m"
    else
      match ← cond line mod o args with
      | some c => m := mkAnd m (if neg then mkNot c else c)
      | none => pure ()
  match tgt with
  | none => return (m, .skip)
  | some t =>
    if !goto then return (m, ← target t opts chains)
    else if chains.contains t && opts.isEmpty then return (m, .goto t)
    else throw s!"-g {t}: only a user chain without options"

/-- Inline user chains. A `RETURN` becomes a guard `¬ m` on the rules after it. -/
def flatten (chains : List String) (rules : List Raw) :
    Nat → List Nat → Match → String → P (List (List Nat × Match × Target))
  | 0, _, _, c => throw s!"chain {c}: calls nested too deeply (loop?)"
  | fuel + 1, path, guard, c => do
    let mut g := guard
    let mut out := #[]
    for r in rules do
      if r.chain != c then continue
      let (m, t) ← try parseRule r.line chains r.toks catch e => throw s!"line {r.line}: {e}"
      let here := mkAnd g m
      match t with
      | .skip => pure ()
      | .ret => g := mkAnd g (mkNot m)
      | .call c' => out := out ++ (← flatten chains rules fuel (path ++ [r.line]) here c')
      | .goto c' =>
        -- After `-g`, a `RETURN` or the end of `c'` goes back to *our* caller, so the rest of
        -- this chain no longer sees the packets that matched.
        out := out ++ (← flatten chains rules fuel (path ++ [r.line]) here c')
        g := mkAnd g (mkNot m)
      | t => out := out.push (path ++ [r.line], here, t)
    return out.toList

def toRules (xs : List (List Nat × Match × Target)) : Except String (List (List Nat × Rule)) :=
  xs.mapM fun (path, m, t) =>
    match t with
    | .verdict a => pure (path, ⟨m, a⟩)
    | _ => throw s!"line {path.getLast!}: DNAT in the filter table"

/-- In `nat`, `ACCEPT` ends DNAT processing, so it guards the DNAT rules after it. -/
def toDnat (xs : List (List Nat × Match × Target)) : Except String (List (List Nat × Dnat)) := do
  let mut g := Match.any
  let mut out := #[]
  for (path, m, t) in xs do
    match t with
    | .verdict .accept => g := mkAnd g (mkNot m)
    | .dnat a p => out := out.push (path, { m := mkAnd g m, toAddr := a, toPort := p })
    | _ => throw s!"line {path.getLast!}: only ACCEPT and DNAT are supported in nat PREROUTING"
  return out.toList

def modelled : List (String × String) :=
  [("filter", "INPUT"), ("filter", "FORWARD"), ("nat", "PREROUTING")]

def builtins : List String := ["PREROUTING", "INPUT", "FORWARD", "OUTPUT", "POSTROUTING"]

def parse (text : String) : Except String Config := do
  let lines := (text.splitOn "\n").toArray
  let mut table := ""
  let mut seen : List String := []
  let mut decls : List (String × String × String) := []
  let mut raws : Array Raw := #[]
  for i in [0:lines.size] do
    let toks ← try tokenize lines[i]! catch e => throw s!"line {i + 1}: {e}"
    let toks := if toks.head?.any (·.startsWith "[") then toks.drop 1 else toks
    match toks with
    | [] => pure ()
    | t :: rest =>
      if t.startsWith "#" then pure ()
      else if t == "COMMIT" then table := ""
      else if t.startsWith "*" then
        table := (t.drop 1).toString
        -- A second block for the same table would replace the first in `iptables-restore`.
        if seen.contains table then throw s!"line {i + 1}: table {table} appears twice"
        seen := table :: seen
      else if table.isEmpty then throw s!"line {i + 1}: outside a `*table` ... `COMMIT` block"
      else if t.startsWith ":" then
        match rest with
        | pol :: _ => decls := decls ++ [(table, (t.drop 1).toString, pol)]
        | [] => throw s!"line {i + 1}: bad chain declaration"
      else if t == "-A" || t == "--append" then
        match rest with
        | c :: toks => raws := raws.push ⟨table, c, i + 1, toks⟩
        | [] => throw s!"line {i + 1}: -A without a chain"
      else throw s!"line {i + 1}: unsupported line"
  let userChains (tbl : String) :=
    decls.filterMap fun (t, c, _) => if t == tbl && !builtins.contains c then some c else none
  let policy (c : String) : Except String Action :=
    match decls.find? (fun (t, n, _) => t == "filter" && n == c) with
    | some (_, _, "DROP") => pure .drop
    | some (_, _, "ACCEPT") | none => pure .accept
    | some (_, _, p) => throw s!"chain {c}: unsupported policy {p}"
  let ofTable (tbl : String) := raws.toList.filter (·.table == tbl)
  let fuel := decls.length + 1
  let run : P (List (List Nat × Match × Target) × List (List Nat × Match × Target) ×
      List (List Nat × Match × Target)) := do
    let input ← flatten (userChains "filter") (ofTable "filter") fuel [] .any "INPUT"
    let forward ← flatten (userChains "filter") (ofTable "filter") fuel [] .any "FORWARD"
    let nat ← flatten (userChains "nat") (ofTable "nat") fuel [] .any "PREROUTING"
    pure (input, forward, nat)
  let ((input, forward, nat), opaques) ← run.run #[]
  let skipped := raws.toList.filter fun r =>
    (r.table != "filter" && r.table != "nat") ||
      (builtins.contains r.chain && !modelled.contains (r.table, r.chain))
  let keys := (skipped.map fun r => s!"{r.table} {r.chain}").eraseDups
  return {
    inputPolicy := ← policy "INPUT"
    input := ← toRules input
    forwardPolicy := ← policy "FORWARD"
    forward := ← toRules forward
    dnat := ← toDnat nat
    opaques
    ignored := keys.map fun k => (k, (skipped.filter fun r => s!"{r.table} {r.chain}" == k).length)
    source := lines }

/-! ## Printing the model as Lean source

Rule text and opaque text only ever land in `--` line comments, so a hostile rules file cannot
inject Lean code. Everything outside comments is built from numbers, fixed constructors and
interface names, which `cond` limits to letters, digits and `._-` and `String.quote` quotes. -/

def showAddr (x : BitVec 32) : String :=
  let n := x.toNat
  s!"(ipv4 {n / 2 ^ 24} {(n / 2 ^ 16) % 256} {(n / 2 ^ 8) % 256} {n % 256})"

def showCt : CtState → String
  | .new => ".new"
  | .established => ".established"
  | .related => ".related"
  | .invalid => ".invalid"
  | .untracked => ".untracked"

def showMatch : Match → String
  | .any => ".any"
  | .srcPrefix a l => s!"(.srcPrefix {showAddr a} {l})"
  | .dstPrefix a l => s!"(.dstPrefix {showAddr a} {l})"
  | .proto p => s!"(.proto {p.toNat}#8)"
  | .dportRange lo hi => s!"(.dportRange {lo.toNat}#16 {hi.toNat}#16)"
  | .ct s => s!"(.ct {showCt s})"
  | .iif x => s!"(.iif {x.quote})"
  | .oif x => s!"(.oif {x.quote})"
  | .not m => s!"(.not {showMatch m})"
  | .and a b => s!"(.and {showMatch a} {showMatch b})"
  | .or a b => s!"(.or {showMatch a} {showMatch b})"
  | .opaque i => s!"(.opaque {i})"

def showAction : Action → String
  | .accept => ".accept"
  | .drop => ".drop"

/-- The generated module: `inputPolicy`, `input`, `forwardPolicy`, `forward`, `dnat`. -/
def render (cfg : Config) (src ns : String) : String :=
  let origin (path : List Nat) :=
    let where_ := " > ".intercalate (path.map fun l => s!"l.{l}")
    s!"  -- {where_}: {(cfg.source[path.getLast! - 1]!).trimAscii.toString}"
  let list (items : List String) :=
    if items.isEmpty then "[]" else "[\n" ++ ",\n".intercalate items ++ "\n]"
  let rules (rs : List (List Nat × Rule)) := list <| rs.map fun (path, r) =>
    s!"{origin path}\n  ⟨{showMatch r.m}, {showAction r.action}⟩"
  let dnats := list <| cfg.dnat.map fun (path, d) =>
    let port := match d.toPort with
      | some p => s!"some {p.toNat}#16"
      | none => "none"
    s!"{origin path}\n  ⟨{showMatch d.m}, {showAddr d.toAddr}, {port}⟩"
  let opaques := cfg.opaques.toList.zipIdx.map fun (t, i) => s!"--   {i}: {t}"
  let ignored := cfg.ignored.map fun (k, n) => s!"--   {k}: {n} rule(s)"
  "\n".intercalate <| [
    "module",
    "",
    "public import NetSec.PacketFilter",
    "",
    "/-!",
    s!"# Generated from `{src}` by `scripts/GenConfig.lean`; do not edit",
    "",
    "The theorems are about these definitions, not about the source file. The reader is outside",
    "the trusted base, so review this file against the source. Each rule is preceded by the source",
    "line it came from; `l.a > l.b` means a jump at line `a`, then the rule at line `b`.",
    "-/",
    "",
    "-- Opaque conditions (`Match.opaque i`), unknown to the approximations:"] ++
    (if opaques.isEmpty then ["--   (none)"] else opaques) ++
    ["-- Not modelled:"] ++ (if ignored.isEmpty then ["--   (nothing)"] else ignored) ++ [
    "",
    "@[expose] public section",
    "",
    s!"namespace {ns}",
    "",
    s!"def inputPolicy : Action := {showAction cfg.inputPolicy}",
    "",
    s!"def input : List Rule := {rules cfg.input}",
    "",
    s!"def forwardPolicy : Action := {showAction cfg.forwardPolicy}",
    "",
    s!"def forward : List Rule := {rules cfg.forward}",
    "",
    s!"def dnat : List Dnat := {dnats}",
    "",
    s!"end {ns}",
    ""]

end NetSec.Iptables
