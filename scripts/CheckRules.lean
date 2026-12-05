import Std.Data.HashMap
import NetSec.Iptables

/-!
Run the reader over many `iptables-save` files (milestone 1.5): one line per file, then how often
each kind of condition became `opaque`.

    lake env lean --run scripts/CheckRules.lean <rules>...

The real rule sets in `README.md` section 6.6 come from github.com/diekmann/net-network at commit
0fb55c5. They are CC BY-NC-SA 3.0 or GPL, so they are not part of this repository.
-/

open NetSec.Iptables

/-- `-m limit --limit 5/sec (l.22)` ↦ `-m limit --limit`; `-i eth+ (l.3)` ↦ `-i <name>+`. -/
def kind (s : String) : String :=
  match ((s.splitOn " (l.").head!).splitOn " " with
  | "-m" :: m :: o :: _ => s!"-m {m} {o}"
  | o :: x :: _ => if x.endsWith "+" then s!"{o} <name>+" else o
  | ws => " ".intercalate ws

def main (args : List String) : IO UInt32 := do
  let mut hist : Std.HashMap String Nat := {}
  let mut ok := 0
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
      for o in cfg.opaques do
        hist := hist.insert (kind o) (hist.getD (kind o) 0 + 1)
  IO.println s!"{ok}/{args.length} parsed"
  for (k, n) in hist.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"{n}\t{k}"
  return if ok == args.length then 0 else 1
