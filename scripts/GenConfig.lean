import NetSec.Iptables

/-!
Turn `iptables-save` output into a reviewable Lean model (milestone 1.5).

    lake env lean --run scripts/GenConfig.lean <rules>                       -- summary only
    lake env lean --run scripts/GenConfig.lean <rules> <Namespace> <out.lean>

Interpreted rather than compiled, so no executable linking Mathlib is needed.
-/

open NetSec.Iptables

def main (args : List String) : IO UInt32 := do
  let src ← match args with
    | [src] | [src, _, _] => pure src
    | _ => IO.eprintln "usage: <rules> [<Namespace> <out.lean>]"; return 1
  match parse (← IO.FS.readFile src) with
  | .error e =>
    IO.eprintln s!"{src}: {e}"
    return 1
  | .ok cfg =>
    match args with
    | [_, ns, out] => IO.FS.writeFile out (render cfg src ns)
    | _ => pure ()
    IO.println s!"{src}: INPUT {cfg.input.length} rules, FORWARD {cfg.forward.length}, \
      DNAT {cfg.dnat.length}, {cfg.opaques.size} opaque conditions, \
      {cfg.ignored.length} chains not modelled"
    return 0
