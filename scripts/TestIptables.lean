import NetSec.Iptables

/-!
Regression check for the `iptables-save` reader: `lake env lean --run scripts/TestIptables.lean`.
Each case is a rules file and either the INPUT rules it must produce or `none` (must be refused).
-/

open NetSec NetSec.Iptables

def filter (body : String) : String := s!"*filter\n:INPUT DROP [0:0]\n{body}COMMIT\n"

def cases : List (String × String × Option (List String)) := [
  ("old-style negation is refused", filter "-A INPUT -p tcp --dport ! 22 -j ACCEPT\n", none),
  ("escaped quote stays in the comment",
    filter "-A INPUT -m comment --comment \"a \\\" b -j DROP\" -j ACCEPT\n", some [".any .accept"]),
  ("unbalanced quote is refused", filter "-A INPUT -m comment --comment \"a -j ACCEPT\n", none),
  ("-p 0 means every protocol", filter "-A INPUT -p 0 -s 10.0.0.0/8 -j ACCEPT\n",
    some ["(.srcPrefix (ipv4 10 0 0 0) 8) .accept"]),
  ("reversed port range matches no port, as in the kernel",
    filter "-A INPUT -p tcp --dport 2000:1000 -j ACCEPT\n",
    some ["(.and (.proto 6#8) (.dportRange 2000#16 1000#16)) .accept"]),
  ("dotted netmask is a prefix length", filter "-A INPUT -s 10.0.0.0/255.0.0.0 -j ACCEPT\n",
    some ["(.srcPrefix (ipv4 10 0 0 0) 8) .accept"]),
  ("non-contiguous netmask is refused", filter "-A INPUT -s 10.0.0.0/255.0.255.0 -j ACCEPT\n",
    none),
  ("igmp is protocol 2", filter "-A INPUT -p igmp -j ACCEPT\n", some ["(.proto 2#8) .accept"]),
  ("UNTRACKED is a connection state",
    filter "-A INPUT -m conntrack --ctstate UNTRACKED -j DROP\n", some ["(.ct .untracked) .drop"]),
  ("underscore in a number is refused", filter "-A INPUT -s 10.1_0.0.0/16 -j ACCEPT\n", none),
  ("repeated table is refused", filter "" ++ filter "", none),
  ("rule outside a table is refused", "-A INPUT -j ACCEPT\n", none),
  ("! -j is refused", filter "-A INPUT ! -j ACCEPT\n", none),
  ("goto to an undeclared chain is refused", filter "-A INPUT -g X\n", none),
  ("goto skips the rest of the calling chain",
    "*filter\n:INPUT DROP [0:0]\n:X - [0:0]\n-A INPUT -s 10.0.0.0/8 -g X\n-A INPUT -j ACCEPT\n\
      -A X -p tcp -j DROP\nCOMMIT\n",
    some ["(.and (.srcPrefix (ipv4 10 0 0 0) 8) (.proto 6#8)) .drop",
      "(.not (.srcPrefix (ipv4 10 0 0 0) 8)) .accept"]),
  ("two targets in one rule are refused",
    "*filter
:INPUT DROP [0:0]
:A - [0:0]
-A INPUT -j A -g A
COMMIT
", none),
  ("RETURN after a goto from a user chain resumes the chain that jumped",
    "*filter
:INPUT DROP [0:0]
:A - [0:0]
:B - [0:0]
-A INPUT -j A
-A INPUT -j ACCEPT
      -A A -p tcp -g B
-A A -j DROP
-A B -j RETURN
-A B -j DROP
COMMIT
",
    some ["(.and (.proto 6#8) (.not .any)) .drop", "(.not (.proto 6#8)) .drop", ".any .accept"]),
  ("jump returns to the rest of the calling chain",
    "*filter\n:INPUT DROP [0:0]\n:X - [0:0]\n-A INPUT -s 10.0.0.0/8 -j X\n-A INPUT -j ACCEPT\n\
      -A X -p tcp -j DROP\nCOMMIT\n",
    some ["(.and (.srcPrefix (ipv4 10 0 0 0) 8) (.proto 6#8)) .drop", ".any .accept"]),
  ("option of another module is opaque", filter "-A INPUT -m state --dport 22 -j ACCEPT\n",
    some ["(.opaque 0) .accept"]),
  ("each occurrence gets its own opaque id",
    filter "-A INPUT -m limit --limit 1/s -j ACCEPT\n-A INPUT -m limit --limit 1/s -j ACCEPT\n",
    some ["(.opaque 0) .accept", "(.opaque 1) .accept"]),
  ("RETURN guards the rest of the chain",
    "*filter\n:INPUT DROP [0:0]\n:X - [0:0]\n-A INPUT -j X\n-A X ! -s 10.0.0.0/8 -j RETURN\n\
      -A X -j DROP\nCOMMIT\n", some ["(.srcPrefix (ipv4 10 0 0 0) 8) .drop"]),
  ("two DNAT targets are refused",
    "*nat\n:PREROUTING ACCEPT [0:0]\n-A PREROUTING -j DNAT --to-destination 1.2.3.4 \
      --to-destination 5.6.7.8\nCOMMIT\n", none),
  ("-i and --out-interface name interfaces",
    filter "-A INPUT -i eth0 -j ACCEPT\n-A INPUT ! --out-interface br-lan.10 -j DROP\n",
    some ["(.iif \"eth0\") .accept", "(.not (.oif \"br-lan.10\")) .drop"]),
  ("-i + is every interface", filter "-A INPUT -i + -s 10.0.0.0/8 -j ACCEPT\n",
    some ["(.srcPrefix (ipv4 10 0 0 0) 8) .accept"]),
  ("an interface prefix is opaque", filter "-A INPUT -i eth+ -j ACCEPT\n",
    some ["(.opaque 0) .accept"]),
  ("! -i + matches nothing", filter "-A INPUT ! -i + -j DROP\n", some ["(.not .any) .drop"]),
  ("! -i eth+ stays unknown", filter "-A INPUT ! -i eth+ -j DROP\n",
    some ["(.not (.opaque 0)) .drop"]),
  ("an interface name with a quote is refused", filter "-A INPUT -i \"a\\\"b\" -j ACCEPT\n", none)]

def main : IO UInt32 := do
  let mut failed := 0
  for (name, text, want) in cases do
    let got := (parse text).toOption.map fun cfg =>
      cfg.input.map fun (_, r) => s!"{showMatch r.m} {showAction r.action}"
    if got != want then
      IO.eprintln s!"FAIL {name}: expected {want}, got {got}"
      failed := failed + 1
  IO.println s!"{cases.length - failed}/{cases.length} reader checks passed"
  return if failed == 0 then 0 else 1
