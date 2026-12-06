"""Cross-check the home model against Batfish (milestone 2.5).

Needs a Batfish service on localhost:9996 and pybatfish:

    docker run -d -p 127.0.0.1:9996:9996 batfish/batfish
    pip install pybatfish
    python scripts/batfish_check.py

Run from netsec/. Exits 1 on any disagreement.

1. Batfish reads examples/home.rules itself; the script prints what it makes of it.
2. scripts/Batfish.lean writes the parsed rules as a Juniper SRX configuration and lists test
   flows with the model's answers. Batfish traces every flow twice, with and without filters:
   without, routing names the side the flow is for; with, Batfish says whether it gets there.
   The model must deliver exactly the flows Batfish delivers to that side. The model has no
   routing, so it may also deliver a flow to other sides; those are counted, not errors.
3. Batfish searches all packets for the isolation theorems, under its routing. Batfish
   constrains a packet's address before DNAT and does not say at which interface it delivers,
   so for each side a copy of the translation keeps only the security policies into that side
   (they are checked after DNAT): there, delivered means delivered at that side.
"""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from pybatfish.client.session import Session
from pybatfish.datamodel import HeaderConstraints, PathConstraints

# A copy of `plan` in scripts/Batfish.lean; `load` checks that the two agree.
JUNOS = {"wan0": "ge-0/0/0.0", "guest0": "ge-0/0/1.0", "lan0": "ge-0/0/2.0", "wg0": "ge-0/0/3.0"}
IPTABLES = {junos: name for name, junos in JUNOS.items()}
ADDRESSES = {"wan0": "198.51.100.1/24", "guest0": "192.168.50.1/24", "lan0": "192.168.1.1/24",
             "wg0": "10.8.0.1/24"}
PROTOCOLS = {1: "icmp", 6: "tcp", 17: "udp"}
DELIVERED = "DELIVERED_TO_SUBNET,NEIGHBOR_UNREACHABLE,INSUFFICIENT_INFO"
POLICY = "set security policies from-zone "
NAS = "192.168.1.10"

# what, theorem, start, where it ends (a side, or the router itself), headers, search outside
# the headers, found or not
SEARCHES = [
    ("guests deliver nothing into the main LAN", "guest_lan_isolated",
     "guest0", "lan0", {}, False, False),
    ("guests deliver nothing to VPN clients", "vpn_clients_isolated",
     "guest0", "wg0", {}, False, False),
    ("the main LAN delivers nothing to VPN clients", "vpn_clients_isolated",
     "lan0", "wg0", {}, False, False),
    ("the internet delivers nothing to VPN clients", "vpn_clients_isolated",
     "wan0", "wg0", {}, False, False),
    ("the internet delivers nothing but TCP 443 into the main LAN", "",
     "wan0", "lan0", {"ipProtocols": ["tcp"], "dstPorts": "443"}, True, False),
    ("the internet does deliver TCP 443 into the main LAN", "port_forward_reaches",
     "wan0", "lan0", {"ipProtocols": ["tcp"], "dstPorts": "443"}, False, True),
    ("the internet opens no TCP service on the router", "wan_router_isolated",
     "wan0", "self", {"ipProtocols": ["tcp"]}, False, False),
    ("the internet does reach the router's DNS", "dns_open_to_wan",
     "wan0", "self", {"ipProtocols": ["udp"], "dstPorts": "53"}, False, True),
    ("VPN clients deliver nothing to guests", "vpn_guest_isolated",
     "wg0", "guest0", {}, False, False),
    ("VPN clients deliver into the main LAN only to the NAS", "vpn_lan_least_privilege",
     "wg0", "lan0", {"dstIps": rf"0.0.0.0/0 \ {NAS}"}, False, False),
    ("VPN clients deliver no protocol but TCP to the NAS", "vpn_lan_least_privilege",
     "wg0", "lan0", {"dstIps": NAS, "ipProtocols": ["!tcp"]}, False, False),
    ("VPN clients do deliver a protocol other than UDP to the NAS (`!` negates)", "",
     "wg0", "lan0", {"dstIps": NAS, "ipProtocols": ["!udp"]}, False, True),
    ("VPN clients deliver no TCP port but 443, 445 to the NAS", "vpn_lan_least_privilege",
     "wg0", "lan0", {"dstIps": NAS, "ipProtocols": ["tcp"], "dstPorts": "0-442,444,446-65535"},
     False, False),
    ("VPN clients do deliver TCP 443, 445 to the NAS", "vpn_reaches_nas",
     "wg0", "lan0", {"dstIps": NAS, "ipProtocols": ["tcp"], "dstPorts": "443,445"}, False, True),
    ("VPN clients open no TCP service on the router", "vpn_router_isolated",
     "wg0", "self", {"ipProtocols": ["tcp"]}, False, False),
    ("VPN clients do reach the router's DNS", "vpn_reaches_dns",
     "wg0", "self", {"ipProtocols": ["udp"], "dstPorts": "53"}, False, True),
]


def main():
    netsec = Path(__file__).resolve().parent.parent
    bf = Session(host="localhost")
    bf.set_network("netsec")
    config = lean(netsec, "junos")
    with tempfile.TemporaryDirectory() as tmp:
        show_raw(bf, netsec / "examples" / "home.rules", Path(tmp) / "raw")
        for name, text in snapshots(config).items():
            load(bf, text, Path(tmp) / name, name)
    flows = [json.loads(line) for line in lean(netsec, "flows").splitlines()]
    dnat = {side for side in JUNOS if f"rule-set rs-{side} from zone" in config}
    problems = compare(bf, flows) + search(bf, dnat)
    for problem in problems:
        print("DISAGREE", problem)
    print(f"{len(problems)} disagreements")
    sys.exit(1 if problems else 0)


def lean(netsec, mode):
    """Output of scripts/Batfish.lean in `mode`."""
    result = subprocess.run(["lake", "env", "lean", "--run", "scripts/Batfish.lean", mode],
                            cwd=netsec, capture_output=True, text=True, encoding="utf-8")
    # Lean prints compile errors to stdout, and the script's refusals to stderr.
    if result.returncode != 0:
        raise RuntimeError(f"scripts/Batfish.lean {mode} failed:\n{result.stdout}{result.stderr}")
    return result.stdout


def show_raw(bf, rules, snapshot):
    """Load the rules file as a Batfish host and print what Batfish keeps of it."""
    (snapshot / "hosts").mkdir(parents=True)
    (snapshot / "iptables").mkdir()
    shutil.copy(rules, snapshot / "iptables" / "home.rules")
    host = {"hostname": "home", "iptablesFile": "iptables/home.rules",
            "hostInterfaces": {n: {"name": n, "prefix": p} for n, p in ADDRESSES.items()}}
    (snapshot / "hosts" / "home.json").write_text(json.dumps(host))
    bf.init_snapshot(str(snapshot), name="raw", overwrite=True)
    print("== Batfish reading examples/home.rules")
    for _, row in bf.q.initIssues().answer().frame().iterrows():
        print("  warning:", row["Details"])
    for _, row in bf.q.namedStructures(nodes="home").answer().frame().iterrows():
        if row["Structure_Name"].startswith("filter::"):
            lines = [line["name"] for line in row["Structure_Definition"]["lines"]]
            print(f"  {row['Structure_Name']} keeps: {lines}")
    for _, row in bf.q.interfaceProperties(nodes="home").answer().frame().iterrows():
        print(f"  {row['Interface']}: incoming filter {row['Incoming_Filter_Name']}, "
              f"outgoing filter {row['Outgoing_Filter_Name']}")


def snapshots(config):
    """The translation as `srx`, and for each side a search ends at, as `to-<side>` with only
    the security policies into that side."""
    lines = config.splitlines()
    for name, junos in JUNOS.items():
        line = (f"set interfaces {junos.removesuffix('.0')} unit 0 family inet address "
                f"{ADDRESSES[name]}")
        if line not in lines:
            raise ValueError(f"JUNOS, ADDRESSES and plan in scripts/Batfish.lean differ: {line}")
    ends = {end for _, _, _, end, *_ in SEARCHES} - {"self"}
    return {"srx": config} | {
        f"to-{side}": "\n".join(line for line in lines
                                if not line.startswith(POLICY) or f" to-zone {side} " in line)
        for side in ends}


def load(bf, config, snapshot, name):
    """Load one configuration; any warning means Batfish may model something else."""
    (snapshot / "configs").mkdir(parents=True)
    (snapshot / "configs" / "home.cfg").write_text(config)
    bf.init_snapshot(str(snapshot), name=name, overwrite=True)
    issues = bf.q.initIssues().answer(snapshot=name).frame()
    if not issues.empty:
        raise ValueError(f"Batfish does not take all of {name}:\n{issues.to_string()}")


def compare(bf, flows):
    """Disagreements between the model and Batfish's traces, one flow at a time."""
    problems = []
    wider = 0
    for flow in flows:
        aim = where(bf, flow, ignore_filters=True)
        if aim is None:
            raise ValueError(f"{flow}: Batfish routes it nowhere, so it cannot be compared")
        got = where(bf, flow, ignore_filters=False)
        model = set(flow["model"])
        if got not in (None, aim):
            problems.append(f"{flow}: Batfish delivers at {got}, routing aims at {aim}")
        elif (got is not None) != (aim in model):
            problems.append(f"{flow}: model delivers at {sorted(model)}, Batfish at {got}")
        wider += len(model - {aim})
    print(f"== {len(flows)} flows compared; the model, without routing, also delivers "
          f"{wider} times at a side routing does not aim at")
    return problems


def where(bf, flow, ignore_filters):
    """`self`, the side Batfish delivers `flow` at, or None if it drops the flow."""
    fields = {"srcIps": flow["src"], "dstIps": flow["dst"],
              "ipProtocols": [PROTOCOLS[flow["proto"]]]}
    if flow["proto"] == 1:
        fields["icmpTypes"] = [8]
    else:
        fields["dstPorts"] = str(flow["dport"])
    traces = bf.q.traceroute(startLocation=f"@enter(home[{JUNOS[flow['iface']]}])",
                             headers=HeaderConstraints(**fields), ignoreFilters=ignore_filters
                             ).answer(snapshot="srx").frame().iloc[0]["Traces"]
    if len(traces) != 1:
        raise ValueError(f"{flow}: {len(traces)} paths")
    trace = traces[0]
    if trace.disposition == "ACCEPTED":
        return "self"
    if trace.disposition in DELIVERED.split(",") + ["EXITS_NETWORK"]:
        return IPTABLES[trace.hops[-1].steps[-1].detail.outputInterface]
    return None


def search(bf, dnat):
    """Disagreements found by searching all packets, any source address, for the theorems."""
    problems = []
    print("== Batfish search over all packets")
    for name, theorem, start, end, headers, invert, expect in SEARCHES:
        if "dstIps" in headers and start in dnat:
            raise ValueError(f"{name}: names addresses before DNAT, and {start} has DNAT")
        found = bf.q.reachability(
            pathConstraints=PathConstraints(startLocation=f"@enter(home[{JUNOS[start]}])"),
            headers=HeaderConstraints(srcIps="0.0.0.0/0", **headers), invertSearch=invert,
            actions="ACCEPTED" if end == "self" else DELIVERED
        ).answer(snapshot="srx" if end == "self" else f"to-{end}").frame()
        ok = found.empty != expect
        print(f"  {'agrees' if ok else 'DISAGREES'}: {name}" + (f" ({theorem})" if theorem else ""))
        if not ok:
            problems.append(f"{name}: {[str(flow) for flow in found['Flow']] or 'nothing found'}")
    return problems


if __name__ == "__main__":
    main()
