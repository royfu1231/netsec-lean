import Std.Data.HashMap
import NetSec.Iptables
import NetSec.Shadowing

/-!
Run the reader over many `iptables-save` files (milestone 1.5): one line per file, then how often
each kind of condition became `opaque`. A second line per file lists the rules that `shadowed`
flags (milestone 1.4). Each is a path, as in the generated file: `l.a > l.b` is the rule at line
`b`, reached through the jump at line `a`. A user chain is copied into every chain that jumps to
it, and each copy is checked on its own, so deleting line `b` is safe only when every path to it
is listed and no chain that is not modelled (`OUTPUT`, say) jumps to its chain.

    lake env lean --run scripts/CheckRules.lean <rules>...

The real rule sets in `README.md` section 6.6 come from github.com/diekmann/net-network at commit
0fb55c5. They are CC BY-NC-SA 3.0 or GPL, so they are not part of this repository.
-/

open NetSec.Iptables

/-- The paths of the rules that `shadowed` flags. -/
def shadowedPaths (rs : List (List Nat × NetSec.Rule)) : List String :=
  (rs.zip (NetSec.shadowed (rs.map (·.2)))).filterMap fun ((path, _), dead) =>
    if dead then some (" > ".intercalate (path.map fun l => s!"l.{l}")) else none

/-- `-m limit --limit 5/sec (l.22)` ↦ `-m limit --limit`; `-i eth+ (l.3)` ↦ `-i <name>+`. -/
def kind (s : String) : String :=
  match ((s.splitOn " (l.").head!).splitOn " " with
  | "-m" :: m :: o :: _ => s!"-m {m} {o}"
  | o :: x :: _ => if x.endsWith "+" then s!"{o} <name>+" else o
  | ws => " ".intercalate ws

def main (args : List String) : IO UInt32 := do
  let mut hist : Std.HashMap String Nat := {}
  let mut ok := 0
  let mut dead := 0
  let mut withDead := 0
  for f in args do
    let t0 ← IO.monoMsNow
    let text ← try IO.FS.readFile f catch e => do IO.println s!"IOERR {f}: {e}"; continue
    match parse text with
    | .error e => IO.println s!"ERR  {f}: {e}"
    | .ok cfg =>
      ok := ok + 1
      IO.println s!"OK   {f}: INPUT {cfg.input.length}, FORWARD {cfg.forward.length}, \
        DNAT {cfg.dnat.length}, opaque {cfg.opaques.size}, not modelled {cfg.ignored}, \
        {(← IO.monoMsNow) - t0} ms"
      let t1 ← IO.monoMsNow
      let (inp, fwd) := (shadowedPaths cfg.input, shadowedPaths cfg.forward)
      IO.println s!"     shadowed: INPUT {inp}, FORWARD {fwd}, {(← IO.monoMsNow) - t1} ms"
      dead := dead + inp.length + fwd.length
      if !(inp.isEmpty && fwd.isEmpty) then withDead := withDead + 1
      for o in cfg.opaques do
        hist := hist.insert (kind o) (hist.getD (kind o) 0 + 1)
  IO.println s!"{ok}/{args.length} parsed; {dead} shadowed paths in {withDead} files"
  for (k, n) in hist.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"{n}\t{k}"
  return if ok == args.length then 0 else 1
