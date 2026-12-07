# NetSec 實作計畫：封包過濾語義與網路隔離證明

這個專案對應研究報告第 07 節的 MVP，建立在 CSLib 之上。目標是兩件事：

1. 證明「近似後的防火牆模型」對真實防火牆是安全的（第一項）。
2. 用這個近似模型，證明真實網路設定下的隔離性質（第二項）。

英文版在 `PLAN.md`。

## 環境

- Lean `v4.37.0-rc1`、CSLib commit `7c65eec`（2026-11-23），兩者都鎖定在 `lean-toolchain` 和 `lakefile.toml`。
- 建置：在 `netsec` 資料夾執行 `lake build`。第一次要先 `lake exe cache get` 下載 Mathlib 快取。
- 讀入防火牆設定：`lake env lean --run scripts/GenConfig.lean <規則檔> <命名空間> <輸出.lean>`，例如 `examples/home.rules` 產生 `NetSec/Examples/HomeConfig.lean`。只給規則檔時只印統計，不寫檔。
- 用真實規則集測讀取器：`lake env lean --run scripts/CheckRules.lean <規則檔>...`，一次讀很多個檔，列出讀不進來的原因和最常變成 `opaque` 的條件。
- 升級 CSLib 時，`lean-toolchain` 要一起換成 CSLib 的版本。

## 每個里程碑的驗收標準

- 檔案中沒有 `sorry`。
- `#print axioms <定理>` 只出現 `propext`、`Classical.choice`、`Quot.sound`。用到 `bv_decide` 的定理還會多一個 `Lean.ofReduceBool`（代表信任 Lean 編譯器），必須在定理的說明裡註明。
- 每個新定義至少附一個 `example ... := by decide`，確認它在具體封包上算得出預期結果。
- 隔離定理要附「不是空泛成立」的檢查：前提條件有具體封包滿足，來源和目的地之間也確實有路可走。
- `lakefile.toml` 關閉了 `autoImplicit`，定理裡拼錯的名稱會直接報錯，不會被悄悄當成任意變數。
- 重大修改後用兩個獨立檢查器重跑：`lake env leanchecker <模組>`，以及 `leanexport` 匯出後交給 `nanoda_bin`（做法見 `README.zh-TW.md`）。

## 第一項：封包過濾語義（`NetSec/PacketFilter.lean`）

目前已有：封包（含連線狀態欄位 `ct`）、每一跳的介面（`Ifaces`，給 `-i`、`-o` 用）、規則、第一條符合即生效的語義（`eval`）、三值語義（`Match.eval3`）、上下界近似（`evalApprox`）、DNAT（`Dnat`、`dnatEval`、`dnatUpper`），以及訪客網路的範例。

| 里程碑 | 內容 | 做法 | 規模 |
|---|---|---|---|
| 1.1（已完成） | `Match.eval3_infoLE`：三值語義給出確定答案時，跟任何 oracle 的結果一致 | 對 `Match` 做歸納。`not` 用 CSLib 的 `Value.InfoLE.compl` 和 `Value.ofBool_not`，`and` 用 `Value.InfoLE.inf` 和 `Value.ofBool_and` | 小 |
| 1.2（已完成） | `upper_sound`、`lower_sound`：上界涵蓋真實接受的封包，下界只接受真實一定接受的封包 | 對規則串列做歸納，依 `eval3` 的三種值分情況，套用 1.1 | 小 |
| 1.3（已完成） | 精確性：規則裡沒有 `opaque` 條件時，上界、下界和真實語義三者相同 | 先定義 `Match.isKnown`，證明它成立時 `eval3` 等於 `Value.ofBool (eval ..)`，再對規則歸納得到 `evalApprox_of_isKnown` | 小 |
| 1.4（已完成） | 遮蔽規則偵測：找出永遠不會生效的規則，並證明刪掉它不影響結果 | 把封包集合當成盒子，用三值邏輯判斷規則在盒子上的結果，一路切到每一塊都有答案（`covers`）。證明 `covers` 回答 `true` 時刪掉不影響 `eval`（`eval_erase_of_covers`），再推廣到整串規則的旗標（`eval_unflagged_shadowed`）。功能對應 Batfish 的 `filterLineReachability` | 中 |
| 1.5（已完成） | 讀入 `iptables-save` 的子集，轉成 `List Rule` | `NetSec/Iptables.lean` 讀入 `filter` 的 INPUT、FORWARD 和 `nat` 的 PREROUTING，自訂鏈直接展開（`-j` 和 `-g` 都是），`RETURN` 轉成後續規則的前提條件。`scripts/GenConfig.lean` 把結果印成 Lean 原始碼，每條規則上方附來源行號與原文，定理只依賴這份產出檔，所以解析器不在信任範圍內，但產出檔要人工對照原始規則。`-i`、`-o` 轉成介面比對（2.6）；看不懂的條件（`eth+` 這類介面前綴、`--sport`、其他模組選項）轉成 `opaque`；會改變結果又無法建模的語法（未知目標、DNAT 範圍、不連續的網路遮罩）一律報錯並附行號，不會靜默丟掉。其他內建鏈與資料表（例如 `nat POSTROUTING` 的 MASQUERADE、`mangle`）列在產出檔的「未建模」清單。真實規則集測試：Diekmann 公開的 `net-network` 裡 63 份 IPv4 規則集，乾淨的 59 份全部讀得進來，另外 4 份混了複製貼上的文字或匿名化佔位字，都在出錯的那一行報錯。過程中補上 `-g`、舊式網路遮罩、反向埠範圍（照核心讀成空範圍）和 `igmp`、`ipv6`。結果見 `README.zh-TW.md` 第 6.6 節。這只確認讀得進來，讀出來的意思要靠 2.5 比對 | 中 |

## 第二項：網路可達性與隔離（`NetSec/Topology.lean`）

目前已有：網路結構（`Net`，含每個位置的 DNAT 表和每一跳的介面）、以 CSLib `LTS` 表示的語義（`Net.lts`，由 `Semantics` 決定每一跳 `a → c` 的接受與改寫）、真實與上界兩種語義、隔離的定義（`Isolated`）、可執行的有界搜尋（`Net.reachK`）、用「位置加封包」不變量證隔離的 `isolated_of_invariant`，以及兩個範例：四個節點的玩具網路（`Topology.lean`）和從 `iptables-save` 讀入的家用路由器（`Examples/Home.lean`，13 個位置）。

模型不處理路由：封包可以走任何過濾器放行的連結。這只會多出路徑，所以隔離定理仍然成立，但搜尋找到的路徑在真實網路不一定存在。家用路由器範例把每個網段拆成「送出」和「接收」兩個位置代替路由表，代價是假設接收位置是終點：收到封包的主機不會原封不動再轉送出去。這個假設會排除一些路徑（例如經網際網路上的主機中繼、再轉埠進來），細節見 `README.zh-TW.md` 第 7 節。

| 里程碑 | 內容 | 做法 | 規模 |
|---|---|---|---|
| 2.1（已完成） | `canReach_of_tr`、`isolated_of_upper`：在上界模型證明的隔離，在真實網路 `Net.real` 也成立。`Net.real` 讓每一跳各自決定 opaque 條件的真假，涵蓋時間、流量限制這類每一跳都可能不同的條件 | 對 CSLib 的 `LTS.MTr` 做歸納得到單調性，再接上 1.2 的 `upper_sound` | 小 |
| 2.2（已完成） | `reachK_sound`、`reachK_complete`：可執行搜尋找到的路徑都是真的；在不改寫封包的前提下，`n` 步內找得到所有路徑 | 正確性對 `k` 做歸納。完整性是第二項最難的部分：先證最短路徑不會重複經過同一個位置，再用鴿籠原理（Mathlib 的 `Fintype.exists_ne_map_eq_of_card_lt`）得出步數上界 | 中到大 |
| 2.3（已完成） | 報告中的三個情境：訪客網路能否連到 NAS、外網能否進入管理介面、VPN 是否越權 | 用 `isolated_of_invariant`：圈出封包可能到達的位置（「區域」），證明封包在每一跳和每次改寫後都留在區域內，而目的地不在區域內，不需要搜尋或 `bv_decide`。區域在連結上封閉這件事用 `decide` 檢查，出口那一跳再用過濾器證明會被丟掉，或只放行允許的封包。`Examples/Home.lean` 從 `examples/home.rules` 讀入設定後證了五件事：訪客的新連線完全到不了主網段（`guest_lan_isolated`，含轉埠，也不管訪客填什麼來源位址）、外網的新 TCP 連線進不了路由器本身（`wan_router_isolated`，同樣不依賴來源位址）、轉埠確實能到 NAS（`port_forward_reaches`），以及一個發現：路由器對整個網際網路開放 DNS（`dns_open_to_wan`，用下界近似證明，對任何 opaque 條件都成立），還有 VPN 不越權：VPN 用戶的新連線到了主網段，一定是連 NAS 的 443 或 445（`vpn_lan_least_privilege`），也到不了路由器的 TCP 服務和訪客網段（`vpn_router_isolated`、`vpn_guest_isolated`）；反方向，網際網路、訪客和主網段都無法對 VPN 用戶發起新連線（`vpn_clients_isolated`）。VPN 的出口那一跳只放行特定封包，所以不變量除了區域，也記下「到了主網段的封包長什麼樣」，三個 VPN 定理共用這個不變量（`vpnInv`）。有多條路徑、各自經過不同過濾、找不到簡單不變量時，才改用 `reachK` 搭配 `bv_decide` | 中 |
| 2.4（已完成） | DNAT／轉埠 | 改寫改成「可能結果的串列」：真實語義只有一個結果，上界近似在條件未知時同時保留改寫前後兩種封包。`dnat_upper_sound` 證明上界包含真實結果，`isolated_of_upper` 因此對 DNAT 仍然成立。隔離用 `isolated_of_invariant` 證，不需要步數上界。還沒做：有改寫時 `reachK` 的完整性（`reachK_complete` 目前只涵蓋不改寫的情形） | 大 |
| 2.5（已完成，範圍縮小） | 與 Batfish 對照 | 原本要把同一份規則交給 Batfish。實測 Batfish 2026.08.27 讀不了：帶 `-m` 的規則整條丟掉，跳轉和 `RETURN` 跳過，`filter` 表沒有掛到任何介面（README 第 12.1 節）。所以改成比對語義：`scripts/Batfish.lean` 把 `HomeConfig` 翻成 Juniper SRX 設定（每個介面一個區域，FORWARD 變成區域間的安全政策，INPUT 變成介面的輸入過濾器，DNAT 變成目的位址 NAT），`scripts/batfish_check.py` 逐條比對 288 條流量，再用 Batfish 搜尋所有封包對照六個隔離定理，結果完全一致。讀取器因此仍然沒有獨立工具可以比對；兩邊用的是同一份解析結果 | 中 |
| 2.6（已完成） | 介面建模（`-i`、`-o`） | `Net.ifaces a c` 給每一跳 `a → c` 標上進出介面，`Match.iif`、`Match.oif` 逐跳比對，`Semantics` 的接受與改寫因此改成看「哪一跳」而不是「哪個位置」。解析器把 `-i x`、`-o x` 轉成介面比對，`-i +` 視為任何介面；`eth+` 這類前綴仍是 `opaque`（升級方向：Diekmann 的介面代數）。家用範例改用 `-i lo`、`-i lan0`、`! -i guest0` 寫規則，隔離定理不再需要「來源位址可信」的假設。`ifaces` 沒有預設值，DNAT 只看進入介面 | 中 |

## 順序

最快拿到第一個「真實設定下的隔離定理」的路線是 1.1 → 1.2 → 2.1 → 2.2 → 2.3。1.3、1.4、1.5、2.4、2.5 可以在這條路線完成後再做，彼此獨立。

目前進度：1.1、1.2、1.3、1.4、1.5、2.1、2.2、2.3、2.4、2.5、2.6 已完成。所有定理都沒有 `sorry`，`#print axioms` 只出現三個標準公理。還沒做的是有 DNAT 時 `reachK` 的完整性。

## 刻意不在這兩項處理的部分

- 連線追蹤（conntrack）：連線狀態是封包欄位 `ct`（Diekmann 的做法），所以定理談的是「新連線」（`ct = .new`）能否建立。連線表本身沒有建模；要精確建模，需要把連線表放進 LTS 的狀態，留待第三項之後。DNAT 對每個封包重新套用規則，回程方向與連線表記住的轉換都沒有建模，這只影響非 NEW 的封包。
- SNAT／MASQUERADE、`mangle`、`raw`：沒有建模，解析器會在產出檔列出被略過的規則數。
- 路由：沒有建模，見第二項開頭的說明。
- 資訊流這類超性質（例如訪客能否推知 NAS 是否在線）：需要比較兩次執行，不是 `CanReach` 能表達的，另開題目。

## 回饋 CSLib

完成 1.2 和 2.1 後，可以在 Lean Zulip 的 CSLib 頻道提案新增網路相關目錄。檔案已經採用 CSLib 的 module 寫法和 Apache 2.0 相容的依賴，搬移成本低。不要引入 GPL 系的套件（例如 `lean-relational-algebra`），否則無法併入 CSLib。
