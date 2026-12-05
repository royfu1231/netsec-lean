module

public import NetSec.PacketFilter

/-!
# Generated from `examples/home.rules` by `scripts/GenConfig.lean`; do not edit

The theorems are about these definitions, not about the source file. The reader is outside
the trusted base, so review this file against the source. Each rule is preceded by the source
line it came from; `l.a > l.b` means a jump at line `a`, then the rule at line `b`.
-/

-- Opaque conditions (`Match.opaque i`), unknown to the approximations:
--   0: -m limit --limit 5/sec (l.25)
-- Not modelled:
--   nat POSTROUTING: 1 rule(s)

@[expose] public section

namespace NetSec.HomeConfig

def inputPolicy : Action := .drop

def input : List Rule := [
  -- l.19: -A INPUT -i lo -j ACCEPT
  ⟨(.iif "lo"), .accept⟩,
  -- l.20: -A INPUT -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
  ⟨(.or (.ct .related) (.ct .established)), .accept⟩,
  -- l.21: -A INPUT -m conntrack --ctstate INVALID -j DROP
  ⟨(.ct .invalid), .drop⟩,
  -- l.22 > l.35: -A LAN_SERVICES -p tcp -m multiport --dports 22,443 -j ACCEPT
  ⟨(.and (.iif "lan0") (.and (.proto 6#8) (.or (.dportRange 22#16 22#16) (.dportRange 443#16 443#16)))), .accept⟩,
  -- l.22 > l.36: -A LAN_SERVICES -p udp -m udp --dport 67:68 -j ACCEPT
  ⟨(.and (.iif "lan0") (.and (.proto 17#8) (.dportRange 67#16 68#16))), .accept⟩,
  -- l.23: -A INPUT -p udp -m udp --dport 53 -j ACCEPT
  ⟨(.and (.proto 17#8) (.dportRange 53#16 53#16)), .accept⟩,
  -- l.24: -A INPUT -i wan0 -p udp -m udp --dport 51820 -j ACCEPT
  ⟨(.and (.and (.iif "wan0") (.proto 17#8)) (.dportRange 51820#16 51820#16)), .accept⟩,
  -- l.25: -A INPUT -p icmp -m limit --limit 5/sec -j ACCEPT
  ⟨(.and (.proto 1#8) (.opaque 0)), .accept⟩
]

def forwardPolicy : Action := .drop

def forward : List Rule := [
  -- l.27: -A FORWARD -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
  ⟨(.or (.ct .related) (.ct .established)), .accept⟩,
  -- l.28 > l.33: -A GUEST -o wan0 -m comment --comment "guests may use the internet" -j ACCEPT
  ⟨(.and (.iif "guest0") (.oif "wan0")), .accept⟩,
  -- l.28 > l.34: -A GUEST -j DROP
  ⟨(.iif "guest0"), .drop⟩,
  -- l.29: -A FORWARD -i lan0 -o wan0 -j ACCEPT
  ⟨(.and (.iif "lan0") (.oif "wan0")), .accept⟩,
  -- l.30: -A FORWARD -i wan0 -o lan0 -d 192.168.1.10/32 -p tcp -m tcp --dport 443 -m conntrack --ctstate NEW -j ACCEPT
  ⟨(.and (.and (.and (.and (.and (.iif "wan0") (.oif "lan0")) (.dstPrefix (ipv4 192 168 1 10) 32)) (.proto 6#8)) (.dportRange 443#16 443#16)) (.ct .new)), .accept⟩,
  -- l.31 > l.37: -A VPN -o lan0 -d 192.168.1.10/32 -p tcp -m multiport --dports 443,445 -m comment --comment "NAS web and file share" -j ACCEPT
  ⟨(.and (.iif "wg0") (.and (.and (.and (.oif "lan0") (.dstPrefix (ipv4 192 168 1 10) 32)) (.proto 6#8)) (.or (.dportRange 443#16 443#16) (.dportRange 445#16 445#16)))), .accept⟩,
  -- l.31 > l.38: -A VPN -o wan0 -j ACCEPT
  ⟨(.and (.iif "wg0") (.oif "wan0")), .accept⟩,
  -- l.31 > l.39: -A VPN -j DROP
  ⟨(.iif "wg0"), .drop⟩
]

def dnat : List Dnat := [
  -- l.9: -A PREROUTING -i wan0 -p tcp -m tcp --dport 443 -j DNAT --to-destination 192.168.1.10:443
  ⟨(.and (.and (.iif "wan0") (.proto 6#8)) (.dportRange 443#16 443#16)), (ipv4 192 168 1 10), some 443#16⟩
]

end NetSec.HomeConfig
