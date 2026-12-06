# NetSec：用 Lean 證明防火牆設定的隔離性質

這個專案讀入一份 `iptables-save` 防火牆設定，再用 Lean 證明這份設定的安全性質，例如「訪客網路無法連進主網段」。證明由 Lean 的核心（kernel）逐步檢查，不靠測試、也不靠抽樣。

建立在 [CSLib](https://github.com/leanprover/cslib) 之上，用到它的狀態轉移系統（`LTS`）和三值邏輯（`Kleene.Value`）。後續的里程碑規劃在 `PLAN.md`。英文版說明在 `README.en.md`。

## 目錄

1. 能做到什麼、做不到什麼
2. 快速開始
3. 整體流程
4. 第一層：封包過濾語義（`PacketFilter.lean`）
5. 第二層：網路可達性與隔離（`Topology.lean`）
6. 第三層：讀入 `iptables-save`（`Iptables.lean`）
7. 範例：家用路由器（`Examples/Home.lean`）
8. 信任範圍：要相信哪些東西
9. 檢查紀錄（2026-11-24、2026-12-06）
10. 已知限制
11. 新增一個定理的步驟
12. 與 Batfish 對照（里程碑 2.5）

---

## 1. 能做到什麼、做不到什麼

**能做到：**

- **證明隔離。** 例如：訪客發起的新連線，永遠到不了主網段，不管訪客在封包裡填什麼位址。這個結論對所有封包都成立，不只是測過的那幾個。
- **證明權限範圍。** 例如：VPN 用戶發起的新連線，在主網段只連得到 NAS 的網頁介面和檔案分享，連不到其他主機，也連不到路由器的管理介面。
- **證明可用性。** 例如：外網送來的 DNS 查詢，路由器一定會收。這次就用這個方法發現範例設定把 DNS 開放給整個網際網路。
- **看懂網路介面。** `-i wan0`、`-o lan0` 這類條件會依封包實際經過的介面判斷真假，所以定理可以靠介面分辨訪客和外網，不必相信封包上的來源位址。
- **容許看不懂的條件。** 規則裡有模型不認識的條件（流量限制、ipset、`eth+` 這類介面萬用字元等）時，證明仍然成立，只是結論比較保守。
- **涵蓋轉埠（DNAT）。** 封包被改寫目的位址之後，隔離證明一樣成立。

**做不到：**

- 證明「模型」等於「真實的 iptables」。模型和真實系統之間的差距要靠人工審查，第 8 節列出所有假設。
- 處理路由、SNAT、`mangle` 表、完整的連線追蹤表，詳見第 10 節。

## 2. 快速開始

```powershell
git clone https://github.com/royfu1231/netsec-lean
cd netsec-lean
lake exe cache get      # 第一次：下載 Mathlib 編譯快取
lake build              # 編譯並檢查所有證明
```

從防火牆設定產生 Lean 模型：

```powershell
lake env lean --run scripts/GenConfig.lean examples/home.rules NetSec.HomeConfig NetSec/Examples/HomeConfig.lean
```

只給規則檔時，只印統計數字，不寫檔。改過規則檔之後一定要重新產生，否則定理講的還是舊設定。

改過讀取器之後，跑一次回歸檢查：

```powershell
lake env lean --run scripts/TestIptables.lean
```

用真實規則集測讀取器（資料要另外下載，見第 6.6 節）：

```powershell
lake env lean --run scripts/CheckRules.lean <規則檔>...
```

拿 Batfish 的答案比對模型（需要 Docker 和 pybatfish，見第 12.5 節）：

```powershell
python scripts/batfish_check.py
```

檢查定理用到哪些公理：

```powershell
lake env lean <寫了 #print axioms 的檔案>
```

用兩個獨立檢查器重跑證明（第 9.1 節）。第一個在 Lean 核心裡重新重播所有宣告，約 3 到 4 分鐘：

```powershell
lake env leanchecker NetSec.PacketFilter NetSec.Topology NetSec.Iptables NetSec.Examples.HomeConfig NetSec.Examples.Home
```

第二個把定理匯出，交給另一套實作 `nanoda`。用 `cmd /c` 轉向輸出，是因為 Windows PowerShell 5.1 的 `>` 會寫成 UTF-16，`nanoda` 讀不了：

```powershell
cmd /c "lake env leanexport NetSec -- NetSec.Home.guest_lan_isolated NetSec.Home.wan_router_isolated NetSec.Home.port_forward_reaches NetSec.Home.guest_reaches_internet NetSec.Home.dns_open_to_wan NetSec.Home.vpn_lan_least_privilege NetSec.Home.vpn_router_isolated NetSec.Home.vpn_guest_isolated NetSec.Home.vpn_clients_isolated NetSec.Home.vpn_reaches_nas NetSec.Home.vpn_reaches_dns NetSec.homeNet_guest_isolated NetSec.Net.reachK_complete NetSec.lower_sound NetSec.evalApprox_of_isKnown > netsec.export"
```

`nanoda.json` 寫成下面這樣，再執行工具鏈 `bin` 資料夾裡的 `nanoda_bin.exe nanoda.json`：

```json
{
  "export_file_path": "netsec.export",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```

`unpermitted_axiom_hard_error` 設成 `false` 的意思是：匯出檔裡有其他公理（例如 Lean 內建的 `sorryAx`）時先略過；只要有定理真的用到，檢查就會失敗。想看定理實際用到哪些公理，可以再加上 `"pp_declars": ["NetSec.Home.guest_lan_isolated"]` 和 `"pp_to_stdout": true`，`nanoda` 會把定理和它依賴的公理印出來。

## 3. 整體流程

```
iptables-save 規則檔
   │  Iptables.lean（讀取器，不在信任範圍內）
   ▼
產生的 Lean 檔（HomeConfig.lean，人工對照原始規則）
   │
   ▼
封包過濾語義 PacketFilter.lean ──► 網路語義 Topology.lean
   │                                   │
   └──────────────► 定理 Examples/Home.lean
                         │
                         ▼
                 Lean 核心檢查（另用 leanchecker、nanoda 重跑）
```

| 檔案 | 內容 |
|---|---|
| `NetSec/PacketFilter.lean` | 封包、每一跳的介面、比對條件、三值語義、上下界近似、DNAT |
| `NetSec/Topology.lean` | 網路結構、狀態轉移語義、隔離的定義與證明方法、可執行搜尋 |
| `NetSec/Iptables.lean` | `iptables-save` 讀取器與 Lean 原始碼產生器 |
| `scripts/GenConfig.lean` | 命令列入口 |
| `scripts/TestIptables.lean` | 讀取器的回歸檢查，涵蓋第 9.2 節修正過的每個問題和介面的讀法 |
| `scripts/CheckRules.lean` | 用一批真實規則集測讀取器（第 6.6 節） |
| `scripts/Batfish.lean`、`scripts/batfish_check.py` | 把模型翻成 Juniper SRX 設定，拿 Batfish 的答案比對（第 12 節） |
| `examples/home.rules` | 範例設定 |
| `NetSec/Examples/HomeConfig.lean` | 由範例設定產生的模型，不要手改 |
| `NetSec/Examples/Home.lean` | 範例網路與定理 |

## 4. 第一層：封包過濾語義（`PacketFilter.lean`）

### 4.1 封包與介面

封包只記五個欄位：來源位址、目的位址、協定、目的埠、連線狀態（`ct`）。

**為何這麼少：** 每多一個欄位，證明要處理的情況就更多。只在某個性質需要時才加欄位。

**為何連線狀態是封包欄位：** 真實的連線狀態由核心的連線表決定，不在封包裡。這裡照 Diekmann 等人的做法，把它當成封包欄位。這樣定理談的是「新連線（`ct = .new`）能不能建立」，這正是隔離最在意的問題。代價是連線表本身沒有建模。

**介面不是封包欄位。** 規則判斷時，除了封包，還會拿到這一跳的介面 `Ifaces`：從哪個介面進來（`iif`，對應 `-i`）、要從哪個介面出去（`oif`，對應 `-o`）。沒有的介面寫成 `none`，例如 INPUT 鏈沒有出口介面。**理由：** 同一個封包在不同跳會經過不同介面，介面屬於「這一跳」，不屬於封包。

### 4.2 比對條件與 `opaque`

比對條件（`Match`）分兩種：

- **模型看得懂的：** 位址前綴、協定、埠範圍、連線狀態、進出介面（`iif`、`oif`），以及它們的 `not`、`and`、`or`。
- **看不懂的：** 一律寫成 `opaque i`，例如 `-m limit`、`eth+` 這類介面前綴。

**為何需要 `opaque`：** iptables 有上百種比對模組，不可能全部建模。把看不懂的條件標成「未知」，比假裝看懂或直接丟掉安全得多（見 4.4）。

### 4.3 三種語義

| 語義 | 怎麼處理 `opaque` | 用途 |
|---|---|---|
| `Match.eval` / `eval` | 問一個 oracle（任意函數）決定真假 | 代表真實行為，oracle 就是「我們不知道的那部分世界」 |
| `Match.eval3` | 一律回答 `unknown` | 三值邏輯，用 CSLib 的 `Kleene.Value` |
| `evalApprox .upper` / `.lower` | 依方向處理 `unknown` | 上界用來證隔離，下界用來證可用性 |

上下界遇到「條件未知」的規則時這樣處理：

| | 未知的 ACCEPT 規則 | 未知的 DROP 規則 |
|---|---|---|
| 上界 `upper` | 當作放行 | 當作沒比對到，繼續往下 |
| 下界 `lower` | 當作沒比對到，繼續往下 | 當作丟棄 |

所以上界放行的封包最多，下界放行的封包最少，真實結果夾在兩者之間。寫明名稱的介面條件（例如 `-i wan0`）在三種語義裡都直接比對名稱，不會變成 `unknown`；`eth+` 這類前綴才是 `opaque`。

### 4.4 這一層的定理

- `Match.eval3_infoLE`：三值語義給出確定答案（真或假）時，任何 oracle 算出來都一樣。
- `upper_sound`：真實防火牆放行的封包，上界一定放行。所以「上界丟棄」可以推出「真實丟棄」。
- `lower_sound`：下界放行的封包，不論 oracle 是什麼，真實防火牆都放行。

這兩個定理也說明了「多一個 `opaque` 條件永遠安全」：它只會讓上界更寬、下界更窄，結論變保守，但不會變錯。

反過來，`evalApprox_of_isKnown` 說明近似只在 `opaque` 條件上失去精確度：規則裡沒有 `opaque` 條件時（用 `Match.isKnown` 檢查），上界、下界和真實防火牆的結果完全相同，不論 oracle 是什麼。

### 4.5 DNAT（轉埠）

- `dnatEval`：真實語義，用第一條符合的規則改寫目的位址和埠。
- `dnatUpper`：上界語義，回傳「可能的改寫結果」串列。條件未知時，改寫前和改寫後兩種封包都保留。
- `dnat_upper_sound`：真實的改寫結果一定在上界串列裡。
- `mem_dnatUpper_fields`：DNAT 只改目的位址和埠，來源、協定、連線狀態不變。很多證明靠這一條跳過 DNAT。

**為何回傳串列：** 條件未知時無法決定改不改。用串列把兩種可能都留下，上界就仍然涵蓋真實情況。

### 4.6 `ipv4` 的防呆

`ipv4 a b c d` 會在寫下位址時用 `decide` 檢查四個數字都小於 256。沒有這個檢查的話，`BitVec.ofNat` 會把 `1.2.3.300` 默默變成 `1.2.4.44`，定理談的就是另一個位址了。

## 5. 第二層：網路可達性與隔離（`Topology.lean`）

### 5.1 網路模型

`Net n` 有 `n` 個位置，每個位置有：

- `link`：可以直接到達哪些位置。
- `filter`、`policy`：進入這個位置時要過的規則鏈。
- `dnat`：進入這個位置時要套用的 DNAT 表。

另外，`ifaces a c` 記錄從 `a` 跳到 `c` 時經過的進出介面。這個欄位沒有預設值，忘了寫會直接編譯失敗。如果預設成「沒有介面」，每個 `-i`、`-o` 條件都會被判錯，隔離定理就會說得比事實多。

封包從 `a` 跳到 `c` 的條件是：有連結、`c` 的過濾器在介面 `ifaces a c` 下放行，然後套用 `c` 的 DNAT。DNAT 只看進入介面，因為 Linux 在 PREROUTING 還沒決定出口介面。

**DNAT 和過濾的順序：** 模型在同一個位置先過濾、再做 DNAT，和 Linux 相反（Linux 先在 PREROUTING 做 DNAT，再過 FORWARD 或 INPUT）。所以 DNAT 只能放在過濾器全部放行的位置，家用範例的 6、7、8、12 就是這樣。

**模型不處理路由。** 封包可以走任何過濾器放行的連結。這只會多出路徑，所以隔離證明仍然成立；但搜尋找到的路徑，在真實網路不一定存在。這裡的「只會多出路徑」是相對於 `link` 給定的連結；連結本身怎麼畫，是對拓撲的假設，例如第 7 節把收發位置分開。

### 5.2 用 CSLib 的 `LTS` 表示

`Net.lts` 把網路寫成 CSLib 的狀態轉移系統，狀態是「（位置，封包）」。這樣可以直接用 CSLib 的 `CanReach`（可達）和 `TrInv`／`mtrInv_of_trInv`（轉移不變量）。

`Semantics` 決定兩件事：從 `a` 跳到 `c` 時收不收某個封包，以及封包可能被改寫成什麼。判斷要看「哪一跳」而不只是「哪個位置」，因為介面取決於封包從哪裡來。同一個網路因此有三種讀法：

| 讀法 | 意義 |
|---|---|
| `net.lts (net.concrete oracle)` | 全程用同一個 oracle |
| `net.lts net.upper` | 上界近似，不需要 oracle |
| `net.real` | **每一跳可以用不同的 oracle**，主要定理都講這個 |

**為何需要 `net.real`：** 真實世界裡，同一個條件在不同跳可能真假不同。`-m limit`、`-m time`、`-m recent` 會隨時間和流量改變。全程用同一個 oracle 的語義無法表示這些情況，所以定理改成講 `net.real`。介面已經由 `ifaces` 逐跳決定，不再靠 oracle。

### 5.3 隔離的定義

```lean
def Isolated (lts) (pre post : Packet → Prop) (src dst : Fin n) : Prop :=
  ∀ p q, pre p → post q → ¬ lts.CanReach (src, p) (dst, q)
```

意思是：從 `src` 出發、滿足 `pre` 的封包，永遠不會在抵達 `dst` 時滿足 `post`。

**為何要有 `post`：** 因為模型沒有路由，封包在模型裡可能走到真實網路不會走的位置。`post` 讓定理只談你在意的封包，例如「帶著主網段位址抵達的封包」。只關心有沒有抵達時，`post` 寫成 `fun _ => True`。家用範例把收發位置分開（第 7 節），所以兩個隔離定理的 `post` 都是 `fun _ => True`。

### 5.4 證明方法

**`isolated_of_upper`：** 在上界模型證明隔離，就能推出真實網路（`net.real`）的隔離。因為上界的每一步，都涵蓋任何 oracle 的每一步。

**`isolated_of_invariant`：** 證明隔離的主要工具。要提供一個「位置加封包」的不變量 `inv c p`，意思是「封包 `p` 可能出現在位置 `c`」，並證明三件事：

1. 起點成立：滿足 `pre` 的封包，在 `src` 滿足 `inv`。
2. 每一跳之後仍然成立：`inv a p`、有連結、`a → c` 放行、`q` 是可能的改寫結果，就有 `inv c q`。
3. 在 `dst` 滿足 `inv` 的封包，不會滿足 `post`。

實際使用時，`inv` 通常是「位置在某個區域內，而且封包有某些不會被改動的性質」。區域對連結封閉這件事用 `decide` 檢查；只有離開區域的那一跳，需要用過濾規則證明會被丟掉。

**為何不變量要看位置：** 加上介面之後，同一個封包在不同位置會被不同規則處理。只看封包的不變量無法表達「封包還在訪客這一側」這種事。

**為何用不變量，不用窮舉搜尋：** 窮舉所有封包要靠 `bv_decide`，它會多信任 Lean 的編譯器（公理 `Lean.ofReduceBool`）。不變量證明只用三個標準公理，信任範圍比較小。

`isolated_of_guard` 是不變量方法的特例：沒有改寫，而且每一條進入 `dst` 的跳都丟掉 `pre` 的封包。

### 5.5 可執行搜尋 `reachK`

`reachK` 用來在具體封包上算「`k` 步內能不能到」，可以交給 `decide`。

- `reachK_sound`：找到的路徑都是真的。
- `reachK_complete`：沒有改寫時，`n` 步內一定找得到所有路徑。證明用集合大小的論證：往回可達的位置集合每多走一步就變大，否則從此不再變；集合最多 `n` 個元素，所以 `n` 步就夠。
- 有 DNAT 時還沒證完整性，所以有 DNAT 的隔離一律用不變量證。

## 6. 第三層：讀入 `iptables-save`（`Iptables.lean`）

### 6.1 為何把讀取器放在信任範圍外

讀取器本身沒有證明。它的輸出是一份可讀的 Lean 原始碼，定理只依賴這份輸出。所以要信任的不是讀取器，而是「這份輸出檔和原始規則一致」，這可以人工對照。產生的每條規則上方都附有來源行號和原文，`l.25 > l.30` 表示「第 25 行跳到自訂鏈，再由第 30 行決定」。

### 6.2 唯一的安全守則

> 永遠不能讓一條規則比 iptables 更「確定地」符合。

依這條守則分成兩類處理：

- **轉成 `opaque`（安全）：** 看不懂的條件，例如 `eth+` 這類介面前綴、`-f`、`--sport`、其他模組選項，以及用錯模組的選項（例如 `-m state --dport`）。理由見 4.4。
- **直接報錯並附行號（不能猜）：** 未知的目標、未知的單橫線選項、舊式的 `--dport ! 22` 否定寫法、DNAT 範圍、不連續的網路遮罩（例如 `/255.0.255.0`）、引號不成對、同一個表出現兩次、規則寫在表的區塊外面、含有特殊字元的介面名稱。

### 6.3 支援的範圍

- 讀 `filter` 表的 INPUT、FORWARD 和 `nat` 表的 PREROUTING。
- 自訂鏈直接展開。`RETURN` 轉成後續規則的前提條件 `¬m`；`nat` 表裡的 ACCEPT 也一樣，因為它代表「不再做 DNAT」。
- `-j` 和 `-g`（goto）都會展開。兩者的差別在跳過去的鏈結束或遇到 `RETURN` 之後：`-j` 回到原本那條鏈的下一條規則；`-g` 回到更上一層，所以原本那條鏈剩下的規則看不到這些封包，模型用前提條件 `¬m` 表示。
- 條件：`-s`、`-d`（`/24` 和舊版的 `/255.255.255.0` 寫法都可以）、`-p`（`-p 0` 和 `-p all` 都是所有協定）、`-i`、`-o`（`-i +` 代表任何介面）、`--dport`、`multiport --dports`、`conntrack --ctstate`、`state --state`。
- 反向的埠範圍（例如 `60000:29`）讀成空範圍，和 Linux 核心一樣一律不符合。
- 目標：ACCEPT、DROP、REJECT（當作丟棄）、RETURN、自訂鏈、DNAT。LOG、MARK 這類記錄或標記用的目標會略過。
- 其他內建鏈和表（例如 `nat POSTROUTING` 的 MASQUERADE）不建模，產出檔會列出被略過的規則數。

### 6.4 每次出現都給新的 `opaque` 編號

同一段文字出現兩次（例如兩條規則都有 `-m statistic --probability 0.5`），會拿到兩個不同編號。**理由：** 這類條件在不同規則上會各自決定真假。共用編號等於假設兩者一定同真同假，這個假設在真實系統不成立。

### 6.5 不會被注入程式碼

規則原文和 `opaque` 文字只會出現在 `--` 單行註解裡。程式碼部分只由數字、固定的建構子和介面名稱組成。介面名稱只允許英數字和 `._-`，再用 `String.quote` 包成字串字面值，所以惡意的規則檔無法在產出檔裡插入 Lean 程式碼。

### 6.6 用真實規則集測試（里程碑 1.5）

資料來自 Diekmann 公開的 [`net-network`](https://github.com/diekmann/net-network)（commit `0fb55c5`），取其中 63 個 IPv4 的 `iptables-save` 檔。其中 55 個來自家用路由器、伺服器和公司防火牆；另外 8 個是慕尼黑工業大學（TUM）一個系所在不同日期的規則集，每份約 4,400 到 5,200 條規則。這些檔案用 CC BY-NC-SA 3.0 或 GPL 授權，和本專案的 Apache 2.0 不相容，所以沒有放進 repo，要自己下載。

| 項目 | 結果 |
|---|---|
| 讀得進來 | 59 / 63 |
| 讀不進來 | 4 個，都不是乾淨的 `iptables-save` 輸出。三個混著複製貼上留下的東西：說明文字、shell 提示字元、被終端機折斷的行、接在後面的 `ip addr` 輸出。一個把位址換成了匿名化用的 `<private_ip>`。讀取器都在出問題的那一行報錯 |
| 展開自訂鏈後的規則數 | INPUT 1,745 條、FORWARD 40,520 條、DNAT 28 條 |
| 最大的檔案 | 445 KB，FORWARD 5,230 條，0.41 秒讀完 |

修正前只讀得進 55 個。測試找出四個讀取器的缺口，都已修正，也加進 `scripts/TestIptables.lean`：

- **`-g`（goto）：** 原本一律報錯，有 2 個檔案用到。現在照 iptables 的語義展開（第 6.3 節）。
- **舊版的網路遮罩 `/255.255.255.0`：** 原本報錯，現在換成 `/24`。不連續的遮罩仍然報錯。
- **反向的埠範圍 `60000:29`：** 原本報錯。Linux 核心比對埠時檢查 `min ≤ port ≤ max`（`net/netfilter/xt_tcpudp.c` 的 `port_match`，`xt_multiport.c` 也一樣），反向範圍一律不符合，所以現在讀成空範圍。TUM 2015-05-13 那份就有一條這樣的規則，兩天後的版本已經改掉，看起來是打錯字。
- **協定名稱 `igmp`、`ipv6`：** 原本不認得，變成 `opaque`；現在讀成協定 2 和 41。

變成 `opaque` 的條件共 31,461 個，最常見的是：

| 條件 | 次數 | 要精確建模需要什麼 |
|---|---|---|
| `-m tcp --tcp-flags` | 15,430 | 封包加上 TCP 旗標 |
| `-m mac --mac-source` | 13,372 | 封包加上來源 MAC 位址 |
| `-m limit --limit` | 892 | 不用建模：限流本來就每一跳不同，留在 `opaque` 才正確 |
| `-m addrtype` | 527 | 每個位置的本機位址表 |
| `--sport`（tcp、udp） | 246 | 封包加上來源埠 |
| `-m icmp --icmp-type` | 213 | 封包加上 ICMP 類型 |
| 介面前綴 `-i eth+`、`-o eth+` | 95 | Diekmann 的介面代數 |

這次測試確認讀取器讀得進真實設定，而且看不懂的地方會報錯或變成 `opaque`。它沒有檢查讀出來的意思對不對。原本打算拿 Batfish 讀同一份檔案來比（`PLAN.md` 的 2.5），但 Batfish 讀不了這類規則（第 12.1 節），所以這一點仍然沒有獨立工具可以比對。

重跑的方法：把那 63 個檔案下載到任一資料夾，再把路徑交給 `scripts/CheckRules.lean`。

## 7. 範例：家用路由器（`Examples/Home.lean`）

每個網段拆成「送出」和「接收」兩個位置；路由器每個介面一個位置，再加上路由器本身：

```
 0 網際網路（送出）──► 6 路由器，從 wan0 進來   ──┬──► 1 網際網路（接收）
 2 訪客網段（送出）──► 7 路由器，從 guest0 進來 ──┼──► 3 訪客網段（接收）
 4 主網段（送出）  ──► 8 路由器，從 lan0 進來   ──┼──► 5 主網段（接收）
10 VPN 用戶（送出）──► 12 路由器，從 wg0 進來   ──┼──► 11 VPN 用戶（接收）
                                                  └──► 9 路由器本身的服務
```

6、7、8、12 每一個都連到 1、3、5、9、11。各跳經過的規則鏈：

- 0 → 6、2 → 7、4 → 8、10 → 12：`nat PREROUTING`（DNAT），看得到進入介面。
- 6、7、8、12 → 1、3、5、11：FORWARD 鏈，看得到進出兩個介面。
- 6、7、8、12 → 9：INPUT 鏈，只有進入介面。

設定原文在 `examples/home.rules`。訪客網段的規則寫成 `! -i guest0 -j RETURN`、`-o wan0 -j ACCEPT`、`-j DROP`，也就是「從 guest0 進來的封包只能往 wan0 出去」。

VPN 的規則在 `VPN` 鏈（第 37 到 39 行）：從 wg0 進來的封包，可以連 NAS 的 TCP 443（網頁介面）和 445（檔案分享），也可以往 wan0 出去上網，其他一律丟掉。WireGuard 本身走 UDP 51820，從 wan0 進到路由器（第 24 行）。模型只有 IPv4；通道若也承載 IPv6，`ip6tables` 要有同樣的政策。

| 定理 | 意義 |
|---|---|
| `guest_lan_isolated` | 訪客發起的新連線（`ct = .new`）永遠到不了主網段（位置 5）。不管訪客在封包裡填什麼位址都一樣，包括偽造主網段的來源位址，或先連路由器的公開位址、再被 DNAT 轉到 NAS。訪客如果透過網際網路上的中繼主機連轉埠，就和任何外網主機一樣連得到 NAS:443，這屬於下面「接收位置是終點」的假設。 |
| `wan_router_isolated` | 外網的新 TCP 連線到不了路由器本身的服務（SSH、管理介面），不管它宣稱的來源位址是什麼。 |
| `port_forward_reaches` | 轉埠確實有效：外網連路由器公開位址的 HTTPS，會到達 NAS 所在的主網段。 |
| `guest_reaches_internet` | 訪客可以上網。 |
| `dns_open_to_wan` | **發現：** 路由器接受外網的 DNS 查詢。定理證明：外網主機送來的查詢，不論 opaque 條件如何，INPUT 都會接受；而這條規則沒有限制來源或介面。這就是開放式 DNS 解析器，可能被拿去做放大攻擊。修法：第 23 行加上 `-i lan0`；訪客也需要 DNS 時，再加一條 `-i guest0` 的規則。 |
| `vpn_lan_least_privilege` | **VPN 不越權：** VPN 用戶發起的新連線，到了主網段一定是連 NAS 的 TCP 443 或 445。主網段的其他主機和 NAS 的其他埠都連不到。不管 VPN 用戶在封包裡填什麼位址都一樣。 |
| `vpn_router_isolated` | VPN 用戶的新 TCP 連線到不了路由器本身的服務（SSH、管理介面）。DNS 查詢走 UDP，仍然可以用（`vpn_reaches_dns`）。 |
| `vpn_guest_isolated` | VPN 用戶的新連線到不了訪客網段。 |
| `vpn_clients_isolated` | 反方向：網際網路、訪客和主網段都無法對 VPN 用戶發起新連線。 |
| `vpn_reaches_nas` | VPN 確實有效：VPN 用戶連得到 NAS 的檔案分享。 |

`guest_region`、`wan_region` 用 `decide` 檢查區域對連結封閉：訪客封包離開區域 `[2, 7, 1, 3, 9, 11]` 只能走 7 → 5 這一跳，外網封包離開區域 `[0, 6, 1, 3, 5, 11]` 只能走 6 → 9 這一跳。兩個隔離定理只需要證明這一跳會被丟掉。

VPN 的三個定理共用一個不變量 `vpnInv`。VPN 封包的區域是 `[10, 12, 1, 11]`，出口有三個（`vpn_region`）：

- 12 → 3：一定被丟掉。
- 12 → 5：只放行 NAS 的 443 和 445，所以不變量記下「到了 5 的封包一定符合 `nasFiles`」。
- 12 → 9：只放行不是 TCP 的封包，所以不變量記下「到了 9 的封包不是 TCP」。

三個定理都直接從這個不變量得出，每一跳的證明只寫一次（`vpn_step`）。反方向的 `vpn_clients_isolated` 用另一個區域 `[0, 2, 4, 6, 7, 8, 1, 3, 5, 9]`，出口是 6、7、8 → 11 這三跳，三跳都會被丟掉（`to_vpn_region`）。

**確認定理不是空泛成立：**

- 一個 `example` 確認 2 → 7 → 5 和 0 → 6 → 9 的連結都存在，所以擋住封包的是過濾規則，不是拓撲。
- `guest_reaches_internet` 和 `port_forward_reaches` 確認起點真的送得出封包。
- `leakyNet` 是加了一條常見錯誤規則 `-I FORWARD -o lan0 -j ACCEPT` 的路由器。在這個網路裡，訪客封包確實到得了 NAS，表示模型分得出兩種設定。
- 另一個 `example` 確認 10 → 12 → 3、5、9 和 6、7、8 → 11 的連結都存在。
- `vpn_reaches_nas` 確認 VPN 用戶真的連得到 NAS，所以 `vpn_lan_least_privilege` 不是因為 VPN 什麼都連不到才成立；`vpn_reaches_dns` 確認 VPN 用戶連得到路由器的 DNS。
- `leakyVpnNet` 是在 FORWARD 最前面插入 `-I FORWARD -i wg0 -j ACCEPT` 的路由器，很多 WireGuard 教學把這行放在 `PostUp`。在這個網路裡，VPN 用戶連得到主網段另一台主機的 SSH，表示模型分得出兩種設定。
- `guideNet` 是照多數教學在最後面加上 `-A FORWARD -i wg0 -j ACCEPT` 和 `-A FORWARD -o wg0 -j ACCEPT` 的路由器。第一行永遠不會生效，因為 `VPN` 鏈最後的 `-j DROP` 已經擋下所有從 wg0 進來的封包。第二行卻讓主網段連得到 VPN 用戶，違反 `vpn_clients_isolated`。所以照教學加這兩行並不是無害的。

**範例的假設：接收位置是終點。** 收到封包的主機或網路，不會把它原封不動再轉送出去。主機之後送出的封包（回覆、轉送的副本）都算新封包，要從 0、2、4、10 重新出發，用另一個定理處理。

這個假設會少掉一些路徑。把網際網路的收發合成一個位置，訪客封包就能走 2 → 7 → 1 → 6，經 DNAT 到 5；把主網段的收發合成一個位置，外網封包就能走 0 → 6 → 5 → 8 → 9，被 LAN_SERVICES 放行，VPN 用戶的封包也能經過 NAS 走 10 → 12 → 5 → 8 → 9（所以 `vpn_router_isolated` 也依賴這個假設）。真實網路裡，這些路徑都需要中間有主機主動轉送。

## 8. 信任範圍：要相信哪些東西

定理成立，代表下面這些都可靠時，結論就可靠：

1. **Lean 的核心。** 另外用兩個獨立實作重新檢查（第 9 節）。
2. **三個標準公理：** `propext`、`Classical.choice`、`Quot.sound`。`#print axioms` 確認沒有其他公理，也沒有 `Lean.ofReduceBool`。
3. **定理敘述說的是你要的事。** 要特別看 `pre`、`post` 和起訖位置。
4. **產出的模型檔和原始規則一致。** 需要人工對照（第 6.1 節）。
5. **拓撲符合真實接線。** `net` 的 `link` 和 `ifaces` 是手寫的，要確認每個位置接在對的介面上，也要接受「接收位置是終點」的假設（第 7 節）。
6. **模型與真實 iptables 的差距在可接受範圍。** 已知差距列在第 10 節。

## 9. 檢查紀錄（2026-11-24、2026-12-06）

第一次逐項檢查了 Lean 本身的漏洞、定理敘述和讀取器。完成介面建模（`PLAN.md` 的 2.6）後，又請一個沒看過開發過程的審查者獨立審查，依它的回報修正了四個問題（9.2 表格從 `ifaces` 預設值那一列開始的四列），再把下面的檢查全部重跑一次。最後用 63 份真實規則集測試讀取器（第 6.6 節），之後又做了一次獨立審查，修正結果是表格最後四列。完成 Batfish 對照（第 12 節）後再審查一次，修正寫在 12.2 到 12.4 節。

### 9.1 Lean 層面：檢查過、沒有問題

- 全專案沒有 `sorry`、`admit`、自訂 `axiom`、`native_decide`、`implemented_by`、`extern`、`unsafe`、`partial`、`set_option`、自訂 `macro`／`notation`／`instance`。
- 所有定理的 `#print axioms` 只有三個標準公理，`canReach_of_tr` 連公理都沒用。
- `lake env leanchecker` 在 Lean 核心裡重新重播所有 NetSec 宣告。
- 用 `leanexport` 匯出主要定理和所有依賴，交給獨立實作的型別檢查器 `nanoda`（Rust 寫的，不共用 Lean 核心的程式碼），4829 個宣告全部通過。
- 比對用的 `==` 都是合法的相等判斷（`LawfulBEq`）；介面名稱的比較用 `decide`，核心可以直接算出結果。
- 故意改壞七個地方，確認每一處都會被抓到，改回後再確認全部通過：`-o` 誤讀成進入介面、訪客規則改成可以往 `lan0` 出去、讀取器把 `-i` 和 `-o` 對調、上界近似忽略介面、DNAT 看得到出口介面、VPN 規則拿掉 NAS 位址 `-d 192.168.1.10/32`、FORWARD 加上 `-o wg0 -j ACCEPT`。第一、二、六、七個讓 `Home.lean` 編譯失敗，第三個讓讀取器檢查失敗，第四、五個讓 `isolated_of_upper` 的證明失敗。
- Batfish 對照（第 12 節）也故意改壞四處，每次只改一處，都被抓到，改回後又回到 0 個不一致：
  - 翻譯的輸入過濾器不放行 DNAT 的封包：從 `wan0` 連路由器四個位址的 TCP 443 都對不上（4 個）。
  - 模型把 `-m limit` 當成超過上限：四個方向連路由器四個位址的 ICMP 都對不上（16 個）。
  - 翻譯讓外網連得到 VPN 用戶：7 條流量對不上，搜尋「外網送不到 VPN 用戶」也不一致（共 8 個）。
  - 把 opaque 條件對到錯的規則：`Batfish.lean` 編譯失敗，腳本印出 Lean 的錯誤訊息後停下。

### 9.2 發現並修正的問題

| 類別 | 問題 | 影響 | 修正 |
|---|---|---|---|
| Lean | `lakefile` 預設開啟 `autoImplicit`，定理裡拼錯的名稱會被悄悄當成任意變數 | 定理可能在說另一件事 | 關閉 `autoImplicit` 和 `relaxedAutoImplicit` |
| Lean | `BitVec.ofNat` 會默默取餘數，`ipv4 1 2 3 300` 變成 `1.2.4.44` | 手寫位址打錯時不會發現 | `ipv4` 加上用 `decide` 自動檢查的參數 |
| Lean | `String.toNat?` 接受底線，`"1_0"` 變成 10 | 讀取器會接受畸形位址 | 改用只接受純數字的 `nat?` |
| 語義 | 原本全程只用一個 oracle | 無法表示時間、流量限制這類每一跳不同的條件，定理比宣稱的弱 | 新增 `Net.real`，每一跳可用不同 oracle |
| 語義 | 同一段 `opaque` 文字共用編號 | 強迫兩條規則上的隨機或限流條件同真同假 | 每次出現給新編號 |
| 語義 | 隔離定義沒有 `post`，訪客定理只涵蓋一開始就寫私有位址的封包 | 漏掉「連公開位址、再被 DNAT 轉進來」的路徑 | `Isolated` 加上 `post`，訪客定理改成涵蓋所有目的位址 |
| 語義 | 介面條件是 `opaque`，`-i lo -j ACCEPT` 會讓 INPUT 的上界放行所有封包 | 規則只能改用位址判斷，定理因此要假設來源位址沒被偽造 | 介面建模（2.6）：每一跳標上介面，`-i`、`-o` 逐跳判斷 |
| 讀取器 | 舊式否定 `--dport ! 22` 被讀成 `--dport 22` | 規則意思完全相反 | 報錯，要求把 `!` 寫在選項前面 |
| 讀取器 | 註解裡的跳脫引號 `\"` 會打亂斷詞，把 `-j ACCEPT` 吞進註解 | 整條規則消失 | 斷詞器處理跳脫字元，引號不成對時報錯 |
| 讀取器 | `-p 0` 被讀成「協定 0」 | 實際是「所有協定」，規則範圍變窄 | 當作所有協定 |
| 讀取器 | 反向的埠範圍 `2000:1000` 被當成空範圍 | 規則永遠不符合 | 報錯（後來發現前提有誤，已改回，見本表倒數第四列） |
| 讀取器 | 同一個表出現兩次時合併規則 | `iptables-restore` 會用後面的蓋掉前面的，模型卻兩份都用 | 報錯 |
| 讀取器 | `--dport`、`--state`、`--comment` 不看所屬模組 | 別的模組的同名選項會被誤讀 | 只在正確的模組裡解讀，其他情況轉成 `opaque` |
| 讀取器 | 多個 `--to-destination`、`! -j`、表外的規則都被默默接受 | 規則被部分忽略 | 全部報錯 |
| 腳本 | `GenConfig` 參數個數錯誤時不會提醒 | 以為有寫檔，其實沒有 | 參數個數不對時印出用法並回傳錯誤碼 |
| 語義 | `ifaces` 預設成「沒有介面」 | 忘了設定的網路會把 `-i x -j ACCEPT` 判成一定不符合，隔離定理說得比事實多 | 拿掉預設值，必須明寫 |
| 語義 | DNAT 看得到出口介面 | PREROUTING 裡的 `-o` 條件可能被判成符合，模型會漏掉真實的改寫結果 | DNAT 只看進入介面 |
| 文件 | 收發位置分開只被說成「送出去不會繞回來」，`guest_lan_isolated` 說涵蓋轉埠卻沒提中繼主機 | 讀者會低估這個假設 | 改寫成「接收位置是終點」，並列出被排除的路徑 |
| 文件 | 說介面條件「不會變成 unknown」 | 和 `eth+` 是 `opaque` 矛盾 | 改成「寫明名稱的介面條件」 |
| 讀取器 | 反向埠範圍改成報錯，但核心對反向範圍本來就一律不符合 | 有這種規則的真實檔案整份讀不進來 | 改回空範圍，和核心一致（第 6.6 節） |
| 讀取器 | `-g` 和舊版網路遮罩一律報錯，`igmp`、`ipv6` 不認得 | 真實檔案讀不進來，或條件變成 `opaque` | 照 iptables 的語義支援（第 6.6 節） |
| 讀取器 | 同一條規則寫了兩個目標（`-j A -g B`）時，後一個被默默忽略 | 規則被部分忽略 | 報錯 |
| 文件 | 快速開始寫的是本機路徑 | 別人照著做會失敗 | 改成 `git clone` 後進入 `netsec-lean` |

上面每個讀取器問題都先用小檔案重現，修正後再跑一次，確認現在要嘛翻譯正確、要嘛報錯。這些案例、介面的六種讀法（一般名稱、`-i +`、`eth+`、`! -i +`、`! -i eth+`、含引號的名稱），以及真實規則集找出的缺口，都收進 `scripts/TestIptables.lean`，目前 27 項全部通過。故意拿掉 `-g` 的前提條件 `¬m`，對應的案例會失敗。

## 10. 已知限制

- **路由：** 沒有建模，相對於給定的連結只會多出路徑（第 5.1 節）。家用範例用收發分開的位置代替路由表，代價是假設接收位置是終點（第 7 節）。
- **DNAT 在過濾之後：** 同一個位置的過濾和 DNAT，順序和 Linux 相反，所以 DNAT 只能放在過濾器全部放行的位置（第 5.1 節）。
- **介面前綴 `eth+`：** 仍是 `opaque`。要精確處理，可以照 Diekmann 的介面代數做。
- **SNAT、MASQUERADE、`mangle`、`raw`：** 沒有建模。`mangle` 表裡的 DROP 會讓下界（可用性）結論過於樂觀。
- **連線追蹤：** 連線表本身沒有建模。DNAT 對每個封包重新套用規則，回程方向沒有建模，這只影響非 NEW 的封包。
- **偽造來源位址：** 家用範例的定理靠介面分辨來源，不依賴來源位址。但若規則本身用 `-s` 判斷來源，定理仍然只在來源沒被偽造時才有意義。
- **`reachK` 的完整性：** 有 DNAT 時還沒證明。
- **VPN 的加密與金鑰：** 沒有建模。定理假設只有持有金鑰的用戶能從 wg0 送出封包，這部分由 WireGuard 負責。
- **只支援 IPv4。** WireGuard 通道若也承載 IPv6，`ip6tables` 要有同樣的政策，VPN 的定理才有意義。
- **`443#16` 這類字面值超出範圍時會默默取餘數。** 讀取器產生的檔案不會有這個問題，手寫時要注意。
- **讀取器只確認過讀得進來：** 63 份真實規則集有 59 份讀得進來（第 6.6 節），但讀出來的意思還沒有和獨立工具比對過。Batfish 讀不了這類規則，只能比對模型的語義（第 12 節）。
- **常見但沒建模的條件：** TCP 旗標、來源 MAC、來源埠、ICMP 類型都是 `opaque`，在真實規則集裡占了大多數（第 6.6 節）。

## 11. 新增一個定理的步驟

1. 寫下 `pre`（起點封包的條件）和 `post`（抵達時你不希望看到的封包）。
2. 圈出封包可能到達的區域，並找出 DNAT 不會改動的封包性質（來源、協定、連線狀態）。`inv c p` 就是「`c` 在區域內，而且 `p` 有這些性質」。
3. 寫一個區域引理，例如 `guest_region`：從區域內出發、沿著連結走一步，要嘛還在區域內，要嘛是那一跳出口。用 `revert a c; decide` 證明。
4. 用 `net.isolated_of_upper (net.isolated_of_invariant _ inv ...)` 套起來，剩下的子目標：
   - 封包性質不變：通常用 `mem_dnatUpper_fields`。
   - 出口那一跳被擋下：通常用 `simp [Net.upper, net, router, side, <規則鏈>, evalApprox, Match.eval3, <假設>]`。
   - 出口那一跳只放行某些封包時（例如 VPN 的 12 → 5），把「到了終點的封包符合什麼」也寫進 `inv`，`post` 寫成它的否定，做法見 `vpnInv`。
5. 確認不是空泛成立：補一個 `example` 確認起點到終點的連結存在，再用 `reachK_sound` 證明起點真的送得出封包。
6. 跑 `#print axioms`，確認只有三個標準公理。

## 12. 與 Batfish 對照（里程碑 2.5）

[Batfish](https://github.com/batfish/batfish) 是常用的網路設定分析工具，可以追蹤單一封包，也可以搜尋所有封包。拿它的答案和模型比：兩邊答案不同，至少有一邊錯了。這次用的是 Batfish 2026.08.27 和 pybatfish 2026.09.17。

### 12.1 Batfish 讀不了 `home.rules`

Batfish 把 iptables 當成主機的設定來讀。把 `examples/home.rules` 直接交給它，結果是：

- **帶 `-m` 的規則整條丟掉**，只留一句「還不支援複雜的 iptables 規則」。conntrack、multiport、comment、limit 都算，連 `iptables-save` 自動加上的 `-m tcp`、`-m udp` 也算。
- **跳到自訂鏈的規則和 `-j RETURN` 被跳過**，各留一個警告。
- **剩下的規則不看介面。** `-i`、`-o` 沒有放進比對條件，所以單獨看 INPUT 鏈，`-i lo -j ACCEPT` 會放行所有封包。
- **規則沒有掛到任何介面上。** 實測四個介面的進出過濾器都是空的。從 Batfish 原始碼看（`IptablesVendorConfiguration.applyAsOverlay`），它只會把 `mangle` 表的 PREROUTING 和 POSTROUTING 掛到介面上。

所以在 Batfish 看來，外網連得進路由器的 SSH，也連得進主網段的每一台主機。它不能直接拿來檢查這份規則。

### 12.2 改用翻譯後的設定比對

`scripts/Batfish.lean` 把 `HomeConfig`（定理用的那份定義）翻成 Juniper SRX 設定。SRX 是 Batfish 支援得最完整的防火牆格式之一：

- 每個介面是一個安全區域（zone）。
- FORWARD 鏈變成每一對區域之間的安全政策，包括從同一個介面進出的情形。
- INPUT 鏈變成每個介面的輸入過濾器：目的位址是路由器自己的封包，照 INPUT 的規則處理，其他封包放行，交給 NAT 和安全政策。符合 DNAT 條件的封包先放行，因為 Linux 先做 DNAT，才決定封包走 INPUT 還是 FORWARD。
- DNAT 變成目的位址 NAT 規則。

翻譯時，每一跳的介面條件和連線狀態都已經確定（只看新連線），剩下的條件展開成多條 Junos 規則。翻譯不了的寫法遇到就報錯，不會猜：
- 下面那一個以外的 opaque 條件
- 對封包欄位取否定
- 同一個欄位比對兩次
- 只有埠沒有協定
- DNAT 到路由器自己的位址：輸入過濾器會讓 DNAT 的封包先過，這種封包就跳過了 INPUT
- 目的位址不含路由器任何一個位址的 INPUT 規則，例如廣播位址

檔案裡唯一的 opaque 條件是 ICMP 那條的 `-m limit`，兩邊都當成「沒超過限制」。腳本會確認它仍然是 INPUT 的最後一條。

規則檔裡沒有介面位址，所以寫在腳本的 `plan` 裡：wan0 是 198.51.100.1/24，預設路由指向 198.51.100.254；guest0 是 192.168.50.1/24；lan0 是 192.168.1.1/24；wg0 是 10.8.0.1/24。腳本用 `decide` 確認 `plan` 和 `Home.net` 的介面對得上。

`scripts/batfish_check.py` 做兩種比對：

1. **逐條比對 288 條流量。** 起點是 4 個介面，目的地有 9 個位址，服務有 8 種（TCP 22、80、443、445，UDP 53、67、51820，ICMP），全部是新連線。模型用 `reachK` 算出每條流量到得了哪些位置。Batfish 每條追蹤兩次：關掉過濾時，看路由把封包送往哪一側；開著過濾時，看封包到不到得了。在路由指向的那一側，兩邊要一致：Batfish 送到那裡的，模型也要送到那裡；Batfish 擋下的，模型也不能送到那裡。路由不送往任何一側的流量，腳本會直接停下。
2. **搜尋所有封包。** 用 Batfish 的 `reachability` 搜尋任何來源位址、任何封包，對照六個隔離定理。
   - Batfish 比對的是 DNAT 之前的位址，而且只回答「送到了」，不說送到哪一側。所以腳本替每一側複製一份翻譯，只留下進入那一側的安全政策。Batfish 在 DNAT 之後才套用安全政策，所以在這份複本裡，「送到了」就是送到那一側。
   - 有幾個搜尋一定要找得到東西（轉埠、DNS、VPN 連 NAS），確認搜尋條件沒寫錯。
   - 指名 NAS 位址的搜尋都從 wg0 出發，wg0 沒有 DNAT；之後如果加了，腳本會停下。

### 12.3 結果

- **288 條流量，0 個不一致。**
- **16 個搜尋，全部和定理一致。** 例如 Batfish 找不到任何從訪客網段送進主網段的封包，和 `guest_lan_isolated` 一致；它也找得到被路由器接受的外網 DNS 查詢，和 `dns_open_to_wan` 一致。
- 模型沒有路由，所以同一條流量常常也「送得到」路由不會送去的那一側，這次共 252 次。這就是第 10 節說的「只會多出路徑」，不影響隔離定理。

第一版搜尋找的是送到任何一側的封包，並且用位址排除外網那側的網段（198.51.100.0/24），因為送到那裡的封包 Batfish 也算「送到了」。獨立審查指出兩個問題。第一，Batfish 比對的是 DNAT 之前的位址，所以這樣排除也把路由器的公開位址排除了，而 DNAT 轉進來的正是送到這個位址的封包。第二，有一個從 wan0 出發的搜尋完全沒查 TCP 443。現在改用上面說的每側複本。

### 12.4 比對確認了什麼

- **確認了：** 在路由選的那一側，模型和 Batfish 對同一份規則的判斷一致。具體來說：
  - 先比先贏
  - NAT 先於轉送政策
  - INPUT 和 FORWARD 的分工
- **沒有獨立確認：** 介面條件和連線狀態在交給 Batfish 之前，就已經在 Lean 裡判斷好了。「DNAT 的封包先通過輸入過濾器」是翻譯時直接寫進去的。這兩點 Batfish 只確認了結果。
- **沒有確認讀取器。** 翻譯從讀取器的輸出開始，兩邊用的是同一份解析結果；Batfish 自己又讀不了這個檔（12.1）。讀取器有沒有讀對，仍然靠人工對照和 `scripts/TestIptables.lean`。
- **翻譯本身可能出錯。** 但翻譯錯了會讓兩邊答案不同。故意改壞翻譯和模型共四處，比對都抓得到（第 9.1 節）。
- 288 條流量是抽樣，服務固定是那 8 種；這 8 種以外的埠只有搜尋會檢查。窮舉的只有 16 個搜尋，而且是在 Batfish 的路由下。

### 12.5 重跑

需要 Docker（Windows 可以用 WSL 裡的 Docker）和 Python 3.10 以上：

```powershell
docker run -d -p 127.0.0.1:9996:9996 batfish/batfish
pip install pybatfish
python scripts/batfish_check.py
```

Batfish 沒有登入機制，`127.0.0.1` 讓它只在本機開放，區域網路連不到。

約 2 分鐘。有不一致時，腳本會逐條印出並回傳錯誤碼 1。
