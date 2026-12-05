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

---

## 1. 能做到什麼、做不到什麼

**能做到：**

- **證明隔離。** 例如：訪客發起的新連線，永遠到不了主網段，不管訪客在封包裡填什麼位址。這個結論對所有封包都成立，不只是測過的那幾個。
- **證明可用性。** 例如：外網送來的 DNS 查詢，路由器一定會收。這次就用這個方法發現範例設定把 DNS 開放給整個網際網路。
- **看懂網路介面。** `-i wan0`、`-o lan0` 這類條件會依封包實際經過的介面判斷真假，所以定理可以靠介面分辨訪客和外網，不必相信封包上的來源位址。
- **容許看不懂的條件。** 規則裡有模型不認識的條件（流量限制、ipset、`eth+` 這類介面萬用字元等）時，證明仍然成立，只是結論比較保守。
- **涵蓋轉埠（DNAT）。** 封包被改寫目的位址之後，隔離證明一樣成立。

**做不到：**

- 證明「模型」等於「真實的 iptables」。模型和真實系統之間的差距要靠人工審查，第 8 節列出所有假設。
- 處理路由、SNAT、`mangle` 表、完整的連線追蹤表，詳見第 10 節。

## 2. 快速開始

```powershell
cd "E:\Claude Code\~CS_Lean\netsec"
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
cmd /c "lake env leanexport NetSec -- NetSec.Home.guest_lan_isolated NetSec.Home.wan_router_isolated NetSec.Home.port_forward_reaches NetSec.Home.guest_reaches_internet NetSec.Home.dns_open_to_wan NetSec.homeNet_guest_isolated NetSec.Net.reachK_complete NetSec.lower_sound > netsec.export"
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

**DNAT 和過濾的順序：** 模型在同一個位置先過濾、再做 DNAT，和 Linux 相反（Linux 先在 PREROUTING 做 DNAT，再過 FORWARD 或 INPUT）。所以 DNAT 只能放在過濾器全部放行的位置，家用範例的 6、7、8 就是這樣。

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
- **直接報錯並附行號（不能猜）：** `-g`、未知的目標、未知的單橫線選項、舊式的 `--dport ! 22` 否定寫法、DNAT 範圍、引號不成對、同一個表出現兩次、規則寫在表的區塊外面、含有特殊字元的介面名稱。

### 6.3 支援的範圍

- 讀 `filter` 表的 INPUT、FORWARD 和 `nat` 表的 PREROUTING。
- 自訂鏈直接展開。`RETURN` 轉成後續規則的前提條件 `¬m`；`nat` 表裡的 ACCEPT 也一樣，因為它代表「不再做 DNAT」。
- 條件：`-s`、`-d`、`-p`（`-p 0` 和 `-p all` 都是所有協定）、`-i`、`-o`（`-i +` 代表任何介面）、`--dport`、`multiport --dports`、`conntrack --ctstate`、`state --state`。
- 目標：ACCEPT、DROP、REJECT（當作丟棄）、RETURN、自訂鏈、DNAT。LOG、MARK 這類記錄或標記用的目標會略過。
- 其他內建鏈和表（例如 `nat POSTROUTING` 的 MASQUERADE）不建模，產出檔會列出被略過的規則數。

### 6.4 每次出現都給新的 `opaque` 編號

同一段文字出現兩次（例如兩條規則都有 `-m statistic --probability 0.5`），會拿到兩個不同編號。**理由：** 這類條件在不同規則上會各自決定真假。共用編號等於假設兩者一定同真同假，這個假設在真實系統不成立。

### 6.5 不會被注入程式碼

規則原文和 `opaque` 文字只會出現在 `--` 單行註解裡。程式碼部分只由數字、固定的建構子和介面名稱組成。介面名稱只允許英數字和 `._-`，再用 `String.quote` 包成字串字面值，所以惡意的規則檔無法在產出檔裡插入 Lean 程式碼。

## 7. 範例：家用路由器（`Examples/Home.lean`）

每個網段拆成「送出」和「接收」兩個位置；路由器每個介面一個位置，再加上路由器本身：

```
 0 網際網路（送出）──► 6 路由器，從 wan0 進來   ──┬──► 1 網際網路（接收）
 2 訪客網段（送出）──► 7 路由器，從 guest0 進來 ──┼──► 3 訪客網段（接收）
 4 主網段（送出）  ──► 8 路由器，從 lan0 進來   ──┼──► 5 主網段（接收）
                                                  └──► 9 路由器本身的服務
```

6、7、8 每一個都連到 1、3、5、9。各跳經過的規則鏈：

- 0 → 6、2 → 7、4 → 8：`nat PREROUTING`（DNAT），看得到進入介面。
- 6、7、8 → 1、3、5：FORWARD 鏈，看得到進出兩個介面。
- 6、7、8 → 9：INPUT 鏈，只有進入介面。

設定原文在 `examples/home.rules`。訪客網段的規則寫成 `! -i guest0 -j RETURN`、`-o wan0 -j ACCEPT`、`-j DROP`，也就是「從 guest0 進來的封包只能往 wan0 出去」。

| 定理 | 意義 |
|---|---|
| `guest_lan_isolated` | 訪客發起的新連線（`ct = .new`）永遠到不了主網段（位置 5）。不管訪客在封包裡填什麼位址都一樣，包括偽造主網段的來源位址，或先連路由器的公開位址、再被 DNAT 轉到 NAS。訪客如果透過網際網路上的中繼主機連轉埠，就和任何外網主機一樣連得到 NAS:443，這屬於下面「接收位置是終點」的假設。 |
| `wan_router_isolated` | 外網的新 TCP 連線到不了路由器本身的服務（SSH、管理介面），不管它宣稱的來源位址是什麼。 |
| `port_forward_reaches` | 轉埠確實有效：外網連路由器公開位址的 HTTPS，會到達 NAS 所在的主網段。 |
| `guest_reaches_internet` | 訪客可以上網。 |
| `dns_open_to_wan` | **發現：** 外網的 DNS 查詢一定會被路由器接受，也就是開放式 DNS 解析器，可能被拿去做放大攻擊。修法：第 21 行加上 `-i lan0`；訪客也需要 DNS 時，再加一條 `-i guest0` 的規則。 |

`guest_region`、`wan_region` 用 `decide` 檢查區域對連結封閉：訪客封包離開區域 `[2, 7, 1, 3, 9]` 只能走 7 → 5 這一跳，外網封包離開區域 `[0, 6, 1, 3, 5]` 只能走 6 → 9 這一跳。兩個隔離定理只需要證明這一跳會被丟掉。

**確認定理不是空泛成立：**

- 一個 `example` 確認 2 → 7 → 5 和 0 → 6 → 9 的連結都存在，所以擋住封包的是過濾規則，不是拓撲。
- `guest_reaches_internet` 和 `port_forward_reaches` 確認起點真的送得出封包。
- `leakyNet` 是加了一條常見錯誤規則 `-I FORWARD -o lan0 -j ACCEPT` 的路由器。在這個網路裡，訪客封包確實到得了 NAS，表示模型分得出兩種設定。

**範例的假設：接收位置是終點。** 收到封包的主機或網路，不會把它原封不動再轉送出去。主機之後送出的封包（回覆、轉送的副本）都算新封包，要從 0、2、4 重新出發，用另一個定理處理。

這個假設會少掉一些路徑。把網際網路的收發合成一個位置，訪客封包就能走 2 → 7 → 1 → 6，經 DNAT 到 5；把主網段的收發合成一個位置，外網封包就能走 0 → 6 → 5 → 8 → 9，被 LAN_SERVICES 放行。真實網路裡，這兩條路徑都需要中間有主機主動轉送。

## 8. 信任範圍：要相信哪些東西

定理成立，代表下面這些都可靠時，結論就可靠：

1. **Lean 的核心。** 另外用兩個獨立實作重新檢查（第 9 節）。
2. **三個標準公理：** `propext`、`Classical.choice`、`Quot.sound`。`#print axioms` 確認沒有其他公理，也沒有 `Lean.ofReduceBool`。
3. **定理敘述說的是你要的事。** 要特別看 `pre`、`post` 和起訖位置。
4. **產出的模型檔和原始規則一致。** 需要人工對照（第 6.1 節）。
5. **拓撲符合真實接線。** `net` 的 `link` 和 `ifaces` 是手寫的，要確認每個位置接在對的介面上，也要接受「接收位置是終點」的假設（第 7 節）。
6. **模型與真實 iptables 的差距在可接受範圍。** 已知差距列在第 10 節。

## 9. 檢查紀錄（2026-11-24、2026-12-06）

第一次逐項檢查了 Lean 本身的漏洞、定理敘述和讀取器。完成介面建模（`PLAN.md` 的 2.6）後，又請一個沒看過開發過程的審查者獨立審查，依它的回報修正（9.2 表格最後四列），再把下面的檢查全部重跑一次。

### 9.1 Lean 層面：檢查過、沒有問題

- 全專案沒有 `sorry`、`admit`、自訂 `axiom`、`native_decide`、`implemented_by`、`extern`、`unsafe`、`partial`、`set_option`、自訂 `macro`／`notation`／`instance`。
- 所有定理的 `#print axioms` 只有三個標準公理，`canReach_of_tr` 連公理都沒用。
- `lake env leanchecker` 在 Lean 核心裡重新重播所有 NetSec 宣告。
- 用 `leanexport` 匯出主要定理和所有依賴，交給獨立實作的型別檢查器 `nanoda`（Rust 寫的，不共用 Lean 核心的程式碼），4708 個宣告全部通過。
- 比對用的 `==` 都是合法的相等判斷（`LawfulBEq`）；介面名稱的比較用 `decide`，核心可以直接算出結果。
- 故意改壞五個地方，確認每一處都會被抓到，改回後再確認全部通過：`-o` 誤讀成進入介面、訪客規則改成可以往 `lan0` 出去、讀取器把 `-i` 和 `-o` 對調、上界近似忽略介面、DNAT 看得到出口介面。前兩個讓 `Home.lean` 編譯失敗，第三個讓讀取器檢查失敗，後兩個讓 `isolated_of_upper` 的證明失敗。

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
| 讀取器 | 反向的埠範圍 `2000:1000` 被當成空範圍 | 規則永遠不符合 | 報錯 |
| 讀取器 | 同一個表出現兩次時合併規則 | `iptables-restore` 會用後面的蓋掉前面的，模型卻兩份都用 | 報錯 |
| 讀取器 | `--dport`、`--state`、`--comment` 不看所屬模組 | 別的模組的同名選項會被誤讀 | 只在正確的模組裡解讀，其他情況轉成 `opaque` |
| 讀取器 | 多個 `--to-destination`、`! -j`、表外的規則都被默默接受 | 規則被部分忽略 | 全部報錯 |
| 腳本 | `GenConfig` 參數個數錯誤時不會提醒 | 以為有寫檔，其實沒有 | 參數個數不對時印出用法並回傳錯誤碼 |
| 語義 | `ifaces` 預設成「沒有介面」 | 忘了設定的網路會把 `-i x -j ACCEPT` 判成一定不符合，隔離定理說得比事實多 | 拿掉預設值，必須明寫 |
| 語義 | DNAT 看得到出口介面 | PREROUTING 裡的 `-o` 條件可能被判成符合，模型會漏掉真實的改寫結果 | DNAT 只看進入介面 |
| 文件 | 收發位置分開只被說成「送出去不會繞回來」，`guest_lan_isolated` 說涵蓋轉埠卻沒提中繼主機 | 讀者會低估這個假設 | 改寫成「接收位置是終點」，並列出被排除的路徑 |
| 文件 | 說介面條件「不會變成 unknown」 | 和 `eth+` 是 `opaque` 矛盾 | 改成「寫明名稱的介面條件」 |

上面每個讀取器問題都先用小檔案重現，修正後再跑一次，確認現在要嘛翻譯正確、要嘛報錯。這些案例和介面的六種讀法（一般名稱、`-i +`、`eth+`、`! -i +`、`! -i eth+`、含引號的名稱）都收進 `scripts/TestIptables.lean`，目前 20 項全部通過。

## 10. 已知限制

- **路由：** 沒有建模，相對於給定的連結只會多出路徑（第 5.1 節）。家用範例用收發分開的位置代替路由表，代價是假設接收位置是終點（第 7 節）。
- **DNAT 在過濾之後：** 同一個位置的過濾和 DNAT，順序和 Linux 相反，所以 DNAT 只能放在過濾器全部放行的位置（第 5.1 節）。
- **介面前綴 `eth+`：** 仍是 `opaque`。要精確處理，可以照 Diekmann 的介面代數做。
- **SNAT、MASQUERADE、`mangle`、`raw`：** 沒有建模。`mangle` 表裡的 DROP 會讓下界（可用性）結論過於樂觀。
- **連線追蹤：** 連線表本身沒有建模。DNAT 對每個封包重新套用規則，回程方向沒有建模，這只影響非 NEW 的封包。
- **偽造來源位址：** 家用範例的定理靠介面分辨來源，不依賴來源位址。但若規則本身用 `-s` 判斷來源，定理仍然只在來源沒被偽造時才有意義。
- **`reachK` 的完整性：** 有 DNAT 時還沒證明。
- **只支援 IPv4。**
- **`443#16` 這類字面值超出範圍時會默默取餘數。** 讀取器產生的檔案不會有這個問題，手寫時要注意。
- **讀取器還沒用真實規則集測過**，例如 Diekmann 公開的 `net-network`。

## 11. 新增一個定理的步驟

1. 寫下 `pre`（起點封包的條件）和 `post`（抵達時你不希望看到的封包）。
2. 圈出封包可能到達的區域，並找出 DNAT 不會改動的封包性質（來源、協定、連線狀態）。`inv c p` 就是「`c` 在區域內，而且 `p` 有這些性質」。
3. 寫一個區域引理，例如 `guest_region`：從區域內出發、沿著連結走一步，要嘛還在區域內，要嘛是那一跳出口。用 `revert a c; decide` 證明。
4. 用 `net.isolated_of_upper (net.isolated_of_invariant _ inv ...)` 套起來，剩下的子目標：
   - 封包性質不變：通常用 `mem_dnatUpper_fields`。
   - 出口那一跳被擋下：通常用 `simp [Net.upper, net, router, side, <規則鏈>, evalApprox, Match.eval3, <假設>]`。
5. 確認不是空泛成立：補一個 `example` 確認起點到終點的連結存在，再用 `reachK_sound` 證明起點真的送得出封包。
6. 跑 `#print axioms`，確認只有三個標準公理。
