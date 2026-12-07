# NetSec 實作計畫：封包過濾語義與網路隔離證明

英文版在 `PLAN.md`。

## 出處

這個專案實作一份研究報告提出的最小可行專案（MVP）：

- **報告：**《從 Lean 到資訊安全形式化驗證：數學證明、系統安全與 AI 輔助驗證的整合方向》，技術研究報告，2026-11-24。
- **章節：** 第 07 節「技術限制與研究切入點」裡的「建議研究方向：網路安全形式化驗證」。
- 這份報告沒有放在 repo 裡。

這一節建議先做防火牆與 VPN 的權限隔離，因為規則數和封包欄位都有限，問題本身可以判定。第 2.3 項證明的三個情境，和第 2.5 項的 Batfish 對照，也都出自這一節。

## 目標

專案建立在 CSLib 之上，目標是兩件事：

1. 證明「近似後的防火牆模型」對真實防火牆是安全的（第一項）。
2. 用這個近似模型，證明真實網路設定下的隔離性質（第二項）。

## 環境

- Lean `v4.37.0-rc1` 和 CSLib commit `7c65eec`（2026-11-23），兩者都鎖定在 `lean-toolchain` 和 `lakefile.toml`。
- 建置：在專案資料夾執行 `lake build`。第一次要先執行 `lake exe cache get`，下載 Mathlib 快取。
- 讀入防火牆設定：`lake env lean --run scripts/GenConfig.lean <規則檔> <命名空間> <輸出.lean>`。例如 `examples/home.rules` 會產生 `NetSec/Examples/HomeConfig.lean`。只給規則檔時，只印統計，不寫檔。
- 用真實規則集測讀取器：`lake env lean --run scripts/CheckRules.lean <規則檔>...` 一次讀很多個檔。讀不進來的檔案會列出原因，也會列出最常變成 `opaque` 的條件，以及找到的遮蔽規則。
- 升級 CSLib 時，`lean-toolchain` 也要一起換成 CSLib 用的 Lean 版本。

## 每個里程碑的驗收標準

- 檔案中沒有 `sorry`。
- `#print axioms <定理>` 只出現 `propext`、`Classical.choice`、`Quot.sound`。用到 `bv_decide` 的定理還會多一個 `Lean.ofReduceBool`，代表要信任 Lean 編譯器；這種定理必須在說明裡註明。
- 每個新定義至少附一個 `example ... := by decide`，確認它在具體封包上算得出預期結果。
- 每個隔離定理都要附「不是空泛成立」的檢查：有具體封包滿足前提條件，來源和目的地之間也確實有路可走。
- `lakefile.toml` 關閉了 `autoImplicit`。定理裡拼錯的名稱會直接報錯，不會被悄悄當成任意變數。
- 重大修改後，用兩個獨立檢查器重跑：`lake env leanchecker <模組>`，以及把 `leanexport` 匯出的結果交給 `nanoda_bin`。做法見 `README.zh-TW.md`。

## 第一項：封包過濾語義（`NetSec/PacketFilter.lean`）

目前已有：

- 封包，含連線狀態欄位 `ct`；
- 每一跳的介面（`Ifaces`，給 `-i`、`-o` 用）；
- 規則，以及第一條符合即生效的語義（`eval`）；
- 三值語義（`Match.eval3`）；
- 上下界近似（`evalApprox`）；
- DNAT（`Dnat`、`dnatEval`、`dnatUpper`）；
- 訪客網路的範例。

### 1.1 確定的答案和任何 oracle 一致（已完成，規模小）

**目標：** `Match.eval3_infoLE`。三值語義給出確定答案時，任何 oracle 算出來都一樣。

**做法：** 對 `Match` 做歸納。`not` 的情況用 CSLib 的 `Value.InfoLE.compl` 和 `Value.ofBool_not`，`and` 的情況用 `Value.InfoLE.inf` 和 `Value.ofBool_and`。

### 1.2 近似的正確性（已完成，規模小）

**目標：** `upper_sound`、`lower_sound`。真實防火牆放行的封包，上界一定放行；下界放行的封包，真實防火牆一定放行。

**做法：** 對規則串列做歸納，依 `eval3` 的三種值分情況，套用 1.1。

### 1.3 沒有 `opaque` 條件時的精確性（已完成，規模小）

**目標：** 規則裡沒有 `opaque` 條件時，上界、下界和真實語義三者的結果相同。

**做法：** 先定義 `Match.isKnown`，證明它成立時 `eval3` 等於 `Value.ofBool (eval ..)`。再對規則做歸納，得到 `evalApprox_of_isKnown`。

### 1.4 遮蔽規則偵測（已完成，規模中）

**目標：** 找出永遠不會生效的規則，並證明刪掉它不影響結果。功能對應 Batfish 的 `filterLineReachability`。

**做法：**

- 把封包集合當成盒子，用三值邏輯判斷規則在盒子上的結果，一路切到每一塊都有答案（`covers`）。
- 證明 `covers` 回答 `true` 時，刪掉這條規則不影響 `eval`（`eval_erase_of_covers`）。
- 再推廣到整串規則的旗標（`eval_unflagged_shadowed`）。

### 1.5 讀入 `iptables-save`（已完成，規模中）

**目標：** 讀入 `iptables-save` 的子集，轉成 `List Rule`。

**做法：**

- `NetSec/Iptables.lean` 讀入 `filter` 表的 INPUT、FORWARD，以及 `nat` 表的 PREROUTING。
- 自訂鏈直接展開，`-j` 和 `-g` 都是。`RETURN` 轉成後續規則的前提條件。
- `scripts/GenConfig.lean` 把結果印成 Lean 原始碼，每條規則上方附來源行號和原文。
- 定理只依賴這份產出檔，所以解析器不在信任範圍內。代價是產出檔要人工對照原始規則。
- `-i`、`-o` 轉成介面比對（2.6）。
- 讀取器不支援的條件轉成 `opaque`，例如 `eth+` 這類介面前綴、`--sport`、其他模組選項。
- 會改變結果、又無法建模的語法，一律報錯並附行號，不會默默丟掉，例如未知的目標、DNAT 範圍、不連續的網路遮罩。
- 其他內建鏈和表（例如 `nat POSTROUTING` 的 MASQUERADE、`mangle` 表）列在產出檔的「未建模」清單。

**真實規則集測試：** Diekmann 公開的 `net-network` 裡有 63 份 IPv4 規則集。乾淨的 59 份全部讀得進來；另外 4 份混了複製貼上的文字或匿名化佔位字，讀取器都在出錯的那一行報錯。過程中補上了 `-g`、舊式網路遮罩、反向埠範圍（照核心讀成空範圍），以及 `igmp`、`ipv6` 兩個協定。結果見 `README.zh-TW.md` 第 6.6 節。

這只確認讀得進來。讀出來的意思原本要靠 2.5 比對，但 2.5 最後也沒辦法檢查讀取器。

## 第二項：網路可達性與隔離（`NetSec/Topology.lean`）

目前已有：

- 網路結構（`Net`，含每個位置的 DNAT 表和每一跳的介面）；
- 用 CSLib `LTS` 表示的語義（`Net.lts`），由 `Semantics` 決定每一跳 `a → c` 收不收封包、怎麼改寫；
- 真實與上界兩種語義；
- 隔離的定義（`Isolated`）；
- 可執行的有界搜尋（`Net.reachK`）；
- `isolated_of_invariant`：用「位置加封包」的不變量證明隔離；
- 兩個範例：四個節點的玩具網路（`Topology.lean`），以及從 `iptables-save` 讀入的家用路由器（`Examples/Home.lean`，13 個位置）。

模型不處理路由：封包可以走任何過濾器放行的連結。這只會多出路徑，所以隔離定理仍然成立；但搜尋找到的路徑，在真實網路不一定存在。

家用路由器範例不用路由表，而是把每個網段拆成「送出」和「接收」兩個位置。代價是一個假設：接收位置是終點，收到封包的主機不會原封不動再轉送出去。這個假設會排除一些路徑，例如經網際網路上的主機中繼、再從轉埠進來。細節見 `README.zh-TW.md` 第 7 節。

### 2.1 隔離可以搬到真實網路（已完成，規模小）

**目標：** `canReach_of_tr`、`isolated_of_upper`。在上界模型證明的隔離，在真實網路 `Net.real` 也成立。在 `Net.real` 裡，同一個 opaque 條件在不同跳可以有不同的真假，所以涵蓋了時間、流量限制這類每一跳都可能不同的條件。

**做法：** 對 CSLib 的 `LTS.MTr` 做歸納得到單調性，再接上 1.2 的 `upper_sound`。

### 2.2 可執行搜尋（已完成，規模中到大）

**目標：** `reachK_sound`、`reachK_complete`。可執行搜尋找到的路徑都是真的；不改寫封包時，`n` 步內找得到所有路徑。

**做法：** 正確性對 `k` 做歸納。完整性是第二項最難的部分：先證明最短路徑不會重複經過同一個位置，再用鴿籠原理（Mathlib 的 `Fintype.exists_ne_map_eq_of_card_lt`）得出步數上界。

### 2.3 報告裡的三個情境（已完成，規模中）

**目標：** 報告第 07 節的三個情境：訪客網路能否連到 NAS、外網能否進入管理介面、VPN 是否越權。

**做法：** 用 `isolated_of_invariant`。

- 圈出封包可能到達的位置，稱為「區域」。
- 證明封包在每一跳、每次改寫之後都還在區域內，而目的地不在區域內。這樣不需要搜尋，也不需要 `bv_decide`。
- 區域對連結封閉這件事，用 `decide` 檢查。離開區域的那一跳，再用過濾器證明封包會被丟掉，或只放行允許的封包。
- 有多條路徑、各自經過不同過濾、又找不到簡單不變量時，才改用 `reachK` 搭配 `bv_decide`。

**結果：** `Examples/Home.lean` 從 `examples/home.rules` 讀入設定，證明了五件事：

1. 訪客的新連線完全到不了主網段（`guest_lan_isolated`）。轉埠也算在內，而且不管訪客填什麼來源位址。
2. 外網的新 TCP 連線進不了路由器本身（`wan_router_isolated`），同樣不依賴來源位址。
3. 轉埠確實能到 NAS（`port_forward_reaches`）。
4. 一個發現：路由器對整個網際網路開放 DNS（`dns_open_to_wan`）。這是用下界近似證明的，所以不管 opaque 條件的結果如何都成立。
5. VPN 不越權。VPN 用戶的新連線到了主網段，一定是連 NAS 的 443 或 445（`vpn_lan_least_privilege`）。VPN 用戶也到不了路由器的 TCP 服務和訪客網段（`vpn_router_isolated`、`vpn_guest_isolated`）。反方向，網際網路、訪客和主網段都無法對 VPN 用戶發起新連線（`vpn_clients_isolated`）。

VPN 的出口那一跳只放行特定封包，所以不變量除了區域，也記下「到了主網段的封包長什麼樣」。三個 VPN 定理共用這個不變量（`vpnInv`）。

### 2.4 DNAT 與轉埠（已完成，規模大）

**做法：**

- 改寫改成回傳「可能結果的串列」。真實語義只有一個結果；條件未知時，上界近似同時保留改寫前、改寫後兩種封包。
- `dnat_upper_sound` 證明上界包含真實結果，所以有 DNAT 時 `isolated_of_upper` 仍然成立。
- 隔離用 `isolated_of_invariant` 證明，不需要步數上界。

**還沒做：** 有改寫時 `reachK` 的完整性。`reachK_complete` 目前只涵蓋不改寫的情形。

### 2.5 與 Batfish 對照（已完成但範圍縮小，規模中）

**原本的計畫：** 把同一份規則交給 Batfish。

**實際情況：** Batfish 2026.08.27 讀不了這些規則。它把帶 `-m` 的規則整條丟掉，跳過跳轉和 `RETURN`，而且 `filter` 表沒有掛到任何介面（`README.zh-TW.md` 第 12.1 節）。

**改成比對語義：**

- `scripts/Batfish.lean` 把 `HomeConfig` 翻成 Juniper SRX 設定：
  - 每個介面一個區域；
  - FORWARD 變成區域之間的安全政策；
  - INPUT 變成介面的輸入過濾器；
  - DNAT 變成目的位址 NAT。
- `scripts/batfish_check.py` 逐條比對 288 條流量，再用 Batfish 搜尋所有封包，對照六個隔離定理。
- 結果完全一致。

**限制：** 讀取器仍然沒有獨立工具可以比對，因為兩邊用的是同一份解析結果。

### 2.6 介面建模：`-i`、`-o`（已完成，規模中）

**做法：**

- `Net.ifaces a c` 給每一跳 `a → c` 標上進出介面，`Match.iif`、`Match.oif` 逐跳比對。所以 `Semantics` 收不收封包、怎麼改寫，看的是「哪一跳」，不是「哪個位置」。
- 解析器把 `-i x`、`-o x` 轉成介面比對，`-i +` 視為任何介面。`eth+` 這類前綴仍是 `opaque`；升級方向是 Diekmann 的介面代數。
- 家用範例改用 `-i lo`、`-i lan0`、`! -i guest0` 寫規則，所以隔離定理不再需要「來源位址可信」的假設。
- `ifaces` 沒有預設值，DNAT 只看進入介面。

## 順序

最快拿到第一個「真實設定下的隔離定理」的路線是 1.1 → 1.2 → 2.1 → 2.2 → 2.3。走完這條路線後，1.3、1.4、1.5、2.4、2.5 彼此獨立，可以依任何順序做。

目前進度：1.1、1.2、1.3、1.4、1.5、2.1、2.2、2.3、2.4、2.5、2.6 已完成。所有定理都沒有 `sorry`，`#print axioms` 只出現三個標準公理。還沒做的是有 DNAT 時 `reachK` 的完整性。

## 刻意不在這兩項處理的部分

- **連線追蹤（conntrack）：** 照 Diekmann 的做法，連線狀態是封包欄位 `ct`，所以定理談的是「新連線」（`ct = .new`）能否建立。連線表本身沒有建模；要精確建模，需要把連線表放進 LTS 的狀態，留待之後的階段。DNAT 對每個封包重新套用規則，回程方向和連線表記住的轉換都沒有建模，這只影響非 NEW 的封包。
- **SNAT／MASQUERADE、`mangle`、`raw`：** 沒有建模。解析器會在產出檔列出被略過的規則數。
- **路由：** 沒有建模，見第二項開頭的說明。
- **資訊流這類超性質**（例如訪客能否推知 NAS 是否在線）：需要比較兩次執行，`CanReach` 表達不了，另開題目。

## 回饋 CSLib

1.2 和 2.1 已經完成，可以在 Lean Zulip 的 CSLib 頻道提案新增網路相關目錄。檔案已經採用 CSLib 的 module 寫法，依賴也和 Apache 2.0 相容，所以搬移成本低。不要引入 GPL 授權的套件（例如 `lean-relational-algebra`），否則無法併入 CSLib。
