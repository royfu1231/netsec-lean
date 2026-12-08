# NetSec 程式碼邏輯解說

這份文件照程式碼的階層，一個模組接一個模組，說明每個定義做什麼、每個定理說了什麼，以及證明為什麼成立。英文版在 `WALKTHROUGH.md`。

- 想知道怎麼安裝和執行，看 `README.zh-TW.md`。
- 想知道每個里程碑的目標和做法，看 `PLAN.zh-TW.md`。
- 這份文件寫於 2026-12-08，內容對應 commit `38353be` 的 Lean 程式碼。

## 目錄

0. 先看全貌
1. 第一章：單一防火牆
   - 1.1 `PacketFilter.lean`：封包、比對條件、三種語義（里程碑 1.1–1.3）
   - 1.2 `PacketFilter.lean` 後半：DNAT（里程碑 2.4 的底層）
   - 1.3 `Shadowing.lean`：遮蔽規則（里程碑 1.4）
   - 1.4 `Iptables.lean` 和相關腳本：讀 `iptables-save`（里程碑 1.5）
   - 1.5 `Examples/HomeConfig.lean`：產生出來的規則
2. 第二章：網路
   - 2.1 `Topology.lean`：網路、可達性、隔離（里程碑 2.1–2.4、2.6）
   - 2.2 `Examples/Home.lean`：家用路由器的完整例子
   - 2.3 `scripts/Batfish.lean`：和 Batfish 交叉比對（里程碑 2.5）
3. 主要定理的依賴關係
4. 要信任什麼

---

## 0. 先看全貌

### 0.1 模組階層

箭頭的意思是「被誰 import」：

```
CSLib
├─ Cslib.Logics.Kleene.Basic              三值邏輯 Value
└─ Cslib.Foundations.Semantics.LTS.Basic  標記轉移系統 LTS

Kleene.Basic → NetSec/PacketFilter.lean   第一章的核心
                ├→ NetSec/Shadowing.lean          遮蔽規則
                ├→ NetSec/Iptables.lean           讀 iptables-save（不在信任基礎內）
                ├→ NetSec/Examples/HomeConfig.lean 從 examples/home.rules 產生
                └→ NetSec/Topology.lean           第二章的核心（也 import LTS.Basic）
                     └→ NetSec/Examples/Home.lean （也 import HomeConfig）

scripts/（不屬於函式庫，用 lake env lean --run 執行）
├─ GenConfig.lean     用 Iptables 產生 HomeConfig.lean
├─ TestIptables.lean  讀取器的回歸測試
├─ CheckRules.lean    在真實規則集上跑讀取器和 shadowed
└─ Batfish.lean       和 batfish_check.py 一起，與 Batfish 交叉比對
```

`NetSec.lean` 只是把六個模組 import 進來，讓 `lake build` 全部編譯。

### 0.2 三個貫穿全篇的想法

1. **看不懂的條件當作「不知道」。** iptables 有很多模型不解讀的條件，例如 `-m limit`。模型把這些條件寫成 `Match.opaque`，三值語義把它們算成 `unknown`。接著往兩個方向近似：
   - 上界近似：真實防火牆「可能」放行的封包，它都放行。用來證明隔離。
   - 下界近似：它放行的封包，真實防火牆「一定」放行。用來證明服務可用。
2. **網路是一個轉移系統。** 狀態是「封包在哪個位置、長什麼樣子」，每一步是一跳。隔離就是「到不了」。
3. **先在近似上證明，再把結論搬回真實網路。** 第二章的隔離定理都先在上界近似上證明，再用 `Net.isolated_of_upper` 搬到真實網路。

### 0.3 閱讀 Lean 需要的幾個記號

- `BitVec 32`：32 位元的數，用來表示 IPv4 位址。`0xC0A8010A#32` 就是 192.168.1.10。
- `Fin n`：0 到 n−1 的數，用來替網路裡的位置編號。
- `Option α`：可能沒有值。`none` 是沒有，`some x` 是有。
- `Value`：CSLib 的三值，有 `true`、`false`、`unknown`。
- `⊓`、`⊔`、`ᶜ`：三值的「且」、「或」、「非」。例如 `false ⊓ 任何值 = false`、`true ⊔ 任何值 = true`，而 `unknown` 的非還是 `unknown`。
- `a ⊑ b`（資訊序）：`a` 是 `unknown`，或者 `a = b`。可以讀成「`a` 沒有說錯」：`a` 只要給了確定答案，那個答案就是 `b`。
- `decide`：讓 Lean 直接把命題算出真假。只能用在有限、可計算的情況。
- `example`：沒有名字的定理。每次 `lake build` 都會重新檢查，所以檔案裡的 `example` 也是測試。

---

## 1. 第一章：單一防火牆

### 1.1 `PacketFilter.lean`：封包、比對條件、三種語義

#### 資料型別

| 名稱 | 內容 |
|---|---|
| `CtState` | 連線追蹤狀態，共五種：`new`、`established`、`related`、`invalid`、`untracked`。模型把它當成封包的一個欄位，所以「關於 `ct = .new` 的定理」就是「關於新連線的定理」。 |
| `Packet` | 模型追蹤的五個欄位：來源位址 `src`、目的位址 `dst`（各 32 位元）、協定 `proto`（8 位元）、目的埠 `dport`（16 位元）、連線狀態 `ct`。 |
| `Ifaces` | 這一跳的介面：進入介面 `iif`（對應 `-i`）和離開介面 `oif`（對應 `-o`），沒有就是 `none`。介面不放在封包裡，因為同一個封包在不同跳會經過不同介面。 |
| `Action` | `accept` 或 `drop`。 |
| `Match` | 比對條件，見下一段。 |
| `Rule` | 一條規則：條件 `m` 加上動作 `action`。 |

`CtState.beq_eq` 是給 `simp` 用的引理：連線狀態確定時，`simp` 能直接算出 `ct` 測試的結果。

`Match` 有十二種寫法：

- 基本條件：
  - `any`：一律符合。
  - `srcPrefix`、`dstPrefix`：位址在某個前綴裡。
  - `proto`：協定編號相等。
  - `dportRange lo hi`：目的埠在 `lo` 到 `hi` 之間，兩端都算。
  - `ct`：連線狀態相等。
  - `iif`、`oif`：進入或離開介面的名稱相等。
- 組合：`not`、`and`、`or`。
- `opaque i`：模型不解讀的第 `i` 個條件。

兩個輔助函式：

- `ipv4 a b c d`：把 `a.b.c.d` 換成 32 位元的數。它多帶一個參數，要求每一段都小於 256，而且預設用 `decide` 自動檢查。所以寫錯成 `ipv4 1 2 3 300` 會編譯失敗，不會悄悄變成另一個位址。
- `inPrefix addr len ip`：把兩個位址都右移 `32 − len` 位，再比較剩下的高位。`len` 超過 32 時，`32 − len` 在自然數裡等於 0，效果和 `/32` 相同。

#### 三種語義

同一份規則有三種讀法。

**具體語義：真實的防火牆**

- `Match.eval m oracle io p` 回傳 `Bool`。基本條件直接算；`opaque i` 交給 `oracle i p` 決定。`oracle` 代表模型不知道的一切，例如時間、速率限制的計數器。
- `eval oracle default rs io p` 是第一條符合（first-match）的規則語義：從第一條規則往下找，第一條條件成立的規則決定動作。全部都不成立時，用 `default`，也就是這條鏈的預設政策。

**三值語義**

- `Match.eval3 m io p` 回傳 `Value`，不需要 oracle：
  - 基本條件用 `Value.ofBool` 包成 `true` 或 `false`。
  - `opaque` 一律是 `unknown`。
  - `not`、`and`、`or` 分別用三值的 `ᶜ`、`⊓`、`⊔`。

**近似語義**

- `evalApprox dir default rs io p` 也是第一條符合，但遇到條件是 `unknown` 的規則時，照方向 `dir` 處理：

  | 規則條件的值 | 上界 `upper` | 下界 `lower` |
  |---|---|---|
  | `true` | 照規則的動作 | 照規則的動作 |
  | `unknown`，規則是 accept | 放行 | 跳過，看下一條 |
  | `unknown`，規則是 drop | 跳過，看下一條 | 丟棄 |
  | `false` | 跳過 | 跳過 |

  上界在每個不確定的地方都往「放行」那邊猜，所以它放行的封包最多。下界都往「丟棄」那邊猜，所以它放行的封包最少。

#### 定理

**`Match.eval3_infoLE`（里程碑 1.1）**

- 內容：`m.eval3 io p ⊑ Value.ofBool (m.eval oracle io p)`，對任何 oracle 都成立。白話說：三值語義只要給出確定答案，就和真實答案一樣。
- 證明：對 `m` 的結構做歸納。
  - 基本條件：兩邊算的是同一個 `Bool`，所以相等。
  - `opaque`：左邊是 `unknown`，而 `unknown ⊑` 任何值。
  - `not`、`and`、`or`：CSLib 已經證明 `ᶜ`、`⊓`、`⊔` 在資訊序上是單調的（`InfoLE.compl`、`InfoLE.inf`、`InfoLE.sup`），也證明了 `ofBool` 把 `!`、`&&`、`||` 對應到它們（`ofBool_not`、`ofBool_and`、`ofBool_or`）。兩件事合起來，歸納假設就能往上一層推。

**`Match.isKnown` 和 `Match.eval3_of_isKnown`**

- `isKnown` 檢查條件裡有沒有 `opaque`。
- `eval3_of_isKnown`：沒有 `opaque` 的條件，`eval3` 一定是確定值，而且等於 `ofBool (eval …)`。證明一樣是結構歸納；遇到 `opaque` 時，`isKnown` 是 `false`，前提不成立。

**`upper_sound` 和 `lower_sound`（里程碑 1.2）**

- `upper_sound`：真實防火牆放行，上界近似就放行。
- `lower_sound`：下界近似放行，真實防火牆就放行，不論 oracle 是什麼。
- 證明：對規則清單歸納。看第一條規則時，`eval3_infoLE` 把「三值答案」和「真實答案」的關係限制成兩種：三值是 `unknown`，或者兩者相同。接著把「三值答案 × 真實答案 × 規則動作」的組合全部列出來（`cases … <;> simp_all`）。每個組合要嘛直接成立，要嘛交給歸納假設。

**`evalApprox_of_isKnown`（里程碑 1.3）**

- 內容：所有規則都 `isKnown` 時，兩個近似都等於真實防火牆，不論 oracle 是什麼。
- 意義：近似只在 `opaque` 條件上放寬。規則裡沒有看不懂的條件時，模型的答案是精確的。
- 證明：每條規則用 `eval3_of_isKnown` 把三值換成真實的 `Bool`，於是 `unknown` 的分支不會出現，再對清單歸納。

### 1.2 `PacketFilter.lean` 後半：DNAT

DNAT 定義在這個檔案，因為它和過濾規則用同一套 `Match`。`Topology.lean` 再把它接進網路。

- `Dnat`：條件 `m`、新的目的位址 `toAddr`、新的目的埠 `toPort`。`toPort` 是 `none` 時不改埠。
- `Dnat.apply`：只改 `dst` 和 `dport`。
- `dnatEval`：具體語義。第一條條件成立的規則改寫封包；全部不成立時，封包原樣不動。
- `dnatUpper`：上界近似，回傳「可能的改寫結果」清單：
  - 條件是 `true`：只有一個結果，就是套用這條規則。
  - 條件是 `false`：看下一條。
  - 條件是 `unknown`：兩種都有可能，所以「套用這條」和「看下一條」的結果都放進清單。

定理：

- `dnat_upper_sound`：真實的改寫結果一定在 `dnatUpper` 的清單裡，不論 oracle 是什麼。證明和 `upper_sound` 是同一個模式。
- `mem_dnatUpper`：清單裡的每個封包，要嘛是原本的封包，要嘛是某條 DNAT 規則套用的結果。
- `mem_dnatUpper_fields`：所以 DNAT 不會改 `src`、`proto`、`ct`。第二章的不變量證明靠這一條：`ct = .new` 的封包經過 DNAT 之後，還是 `ct = .new`。

程式裡的 `ponytail:` 註解寫明了一個簡化：回應方向，以及 conntrack 記住的轉譯，都沒有建模。這只影響不是 NEW 的封包。

#### 檔案末的例子

`guestRules` 有兩條規則：先丟棄訪客網段送到 NAS 的封包，再放行一個 `opaque 0` 條件（例如 `-m recent`）允許的封包。

- `guestToNas` 是訪客連 NAS 的 SMB。第一條規則確定符合，所以兩個近似都丟棄。
- `lanToNas` 是主網段連 NAS。只有 `opaque` 那條規則能決定，所以上界放行、下界丟棄。兩個方向的差別就在這裡。
- 其他 `example` 檢查邊界：
  - 前綴的第一個和最後一個位址都在裡面，緊鄰的位址不在。
  - 埠範圍的兩端都算。
  - 沒有離開介面的地方，`-o` 永遠不符合。
  - `ipv4 192 168 1 10` 等於 `0xC0A8010A#32`。

### 1.3 `Shadowing.lean`：遮蔽規則（里程碑 1.4）

規則 `r` 被遮蔽，是指它前面的規則加起來，已經符合 `r` 符合的每個封包，而且在每一跳、不論 `opaque` 條件怎麼決定都一樣。第一條符合的語義永遠輪不到 `r`，所以刪掉它不會改變任何結果。一條什麼都不符合的規則是特例：它前面不需要任何規則。

難處在於封包太多（光是位址就有 2³² × 2³² 種組合），不能一個一個試。做法是把封包切成一塊一塊的「盒子」。

#### 盒子

- `InItv (lo, hi) x`：`lo ≤ x ≤ hi`。
- `Dom α`：一個欄位可能的值，有兩種形狀：`only v`（只有 `v`）或 `except vs`（除了 `vs` 以外全部）。`except []` 就是全部。
- `Box`：七個欄位。
  - `src`、`dst`、`dport` 是數字區間。
  - `proto`、`ct`、`iif`、`oif` 是 `Dom`。
  - 預設值（寫成 `{}`）包含所有封包和所有介面。
- `Box.Mem B io p`：封包 `p` 在介面 `io` 下落在盒子 `B` 裡。
- `Box.mem_univ`：每個封包都落在 `{}` 裡。

為什麼用這兩種形狀：位址前綴和埠範圍都是連續的數字區間。協定、連線狀態、介面名稱是零散的值，切出來的部分用「某一個」或「除了這些以外」就能描述。

#### 在盒子上求值

- `prefixItv addr len` 把前綴寫成數字區間。`inPrefix_eq` 證明「在前綴裡」等於「在這個區間裡」。
- `itvTest b c` 判斷區間 `b` 和區間 `c` 的關係：
  - `b` 全部在 `c` 裡：`true`。
  - 兩者完全不重疊：`false`。
  - 部分重疊：`unknown`。
- `Dom.test d v`：
  - `only a`：直接比較 `a` 和 `v`。
  - `except vs`：`v` 在被排除的清單裡就是 `false`；否則盒子裡同時有等於和不等於 `v` 的值，所以是 `unknown`。
- `Match.evalBox m B` 和 `eval3` 一樣回傳三值，但對象是整個盒子：
  - `true`：盒子裡每個封包都符合。
  - `false`：每個封包都不符合。
  - `unknown`：有的符合、有的不符合，或者碰到 `opaque`。
- `and` 和 `or` 透過 `infLazy`、`supLazy` 先算右邊。右邊已經是 `false`（遇到 `and`）或 `true`（遇到 `or`）時，就不算左邊。原因是讀取器產生的規則長成 `and 前提條件 規則本身`，而前提條件可能因為很多 `RETURN` 變得很長。先看規則本身，常常就能跳過前提條件。`infLazy_eq`、`supLazy_eq` 證明結果和一般的 `⊓`、`⊔` 相同。
- `Box.noCt`：`ct` 的五種狀態都被排除時，盒子是空的。`Box.not_mem_of_noCt` 證明這種盒子裡沒有封包。其他欄位不檢查是否為空；漏掉空盒子只會讓 `covers` 回答 `false`，不會出錯。

**`Match.evalBox_infoLE`** 是這一節的基礎：盒子上的確定答案，對盒子裡每個封包、每個 oracle 都成立。證明和 `eval3_infoLE` 一樣是結構歸納。基本條件用 `itvTest_infoLE`、`Dom.test_infoLE` 和 `infoLE_ofBool` 處理。

#### 切盒子

- `Cut` 說明在哪裡切。區間欄位在某個數字切，那個數字是上半部的第一個數；`Dom` 欄位在某個值切。
- `itvCut` 把區間切成 `[lo, c−1]` 和 `[c, hi]`。`c` 不在區間內部時不切。
- `Dom.cut` 把 `except vs` 切成 `only v` 和 `except (v :: vs)`。
- `Box.split B c` 照 `c` 把盒子切成兩個。
- `itvCut_mem`、`Dom.cut_mem`：區間或 `Dom` 切開後，原本的每個值都落在其中一半。
- `Box.split_mem`：由上面兩條得出，切出來的兩半合起來，包含原本盒子裡的每個封包。所以切盒子不會漏掉封包。
- `Match.cutsVal` 走過條件一次，同時算出 `evalBox` 的值，以及還沒決定的條件邊緣在哪裡，規則本身的條件排在前面。它只負責建議切的位置，正確性不靠它，所以沒有證明。輔助函式 `ifUnknown` 只在值是 `unknown` 時才交出切點，因為已經確定的條件不必再切。
- `Match.split?` 取第一個真的能切開盒子的位置。`Match.split?_mem` 一樣保證不漏封包。
- `Match.atoms` 計算條件裡有幾個基本條件。每個基本條件最多產生兩個切點。

#### 涵蓋

`coversBox r fuel pre B` 檢查：在盒子 `B` 裡，`r` 符合的每個封包，`pre` 裡都有規則也符合。步驟如下：

1. `fuel` 用完了：回答 `false`。
2. `r` 在 `B` 上確定是 `false`，或者盒子是空的：回答 `true`。
3. `r` 自己的條件還能切開盒子：切成兩半，兩半都要涵蓋。
4. `r` 的條件切不動了：先拿掉 `pre` 裡在 `B` 上確定是 `false` 的規則。剩下的規則裡有一條在 `B` 上確定是 `true`，就回答 `true`。
5. 否則用剩下的 `pre` 的條件來切，兩半都要涵蓋。連這樣都切不開，就回答 `false`。

先用 `r` 自己的條件切，是為了只在 `r` 符合的範圍裡看 `pre`。`pre` 可能很長，這樣比較快。`fuel` 限制的是切的深度，不是盒子的數量。

**`coversBox_sound`**：`coversBox` 回答 `true`，而且 `r` 符合盒子裡的封包 `p`，那 `pre` 裡一定有規則也符合 `p`。證明對 `fuel` 歸納，上面的步驟各對應一種情況：

- 步驟 2 的第一種：`evalBox_infoLE` 說 `r` 對 `p` 是 `false`，和「`r` 符合 `p`」矛盾。
- 步驟 2 的第二種：`not_mem_of_noCt` 說盒子裡沒有封包，也矛盾。
- 步驟 3 和 5：`split_mem` 說 `p` 落在其中一半，交給歸納假設。
- 步驟 4：那條規則在 `B` 上是 `true`，`evalBox_infoLE` 說它對 `p` 也是 `true`。

**`covers` 和 `covers_sound`**：`covers` 從包含一切的盒子 `{}` 開始跑 `coversBox`。`covers_sound` 說：回答 `true` 時，任何被 `r` 符合的封包，`pre` 裡都有規則也符合它。

只有 `true` 有證明。`false` 不代表規則一定會生效，原因有兩個：

- `opaque` 條件永遠是 `unknown`。
- 三值邏輯看不出「`c` 或非 `c`」永遠成立。

**`eval_erase_of_covers`（里程碑 1.4）**：`covers fuel pre r = true` 時，不論 oracle、預設政策和後面的規則 `post` 是什麼，都有

```
eval … (pre ++ r :: post) = eval … (pre ++ post)
```

證明對 `pre` 歸納：

- `pre` 是空的：`covers_sound` 說 `r` 什麼都不符合，因為空的 `pre` 裡沒有規則能符合任何封包。所以 `r` 一定被跳過。
- `pre = q :: pre'`：`q` 符合就由 `q` 決定，兩邊相同。`q` 不符合時，「`r` 被涵蓋」這件事可以縮小到 `pre'`，再交給歸納假設。

#### 一次找出所有遮蔽規則

- `shadowed rs` 從前往後看每條規則：
  - 被「前面留下的規則」涵蓋：標成 `true`，而且不留下它。
  - 沒被涵蓋：標成 `false`，加進留下的清單。
- `shadowed.go` 的參數 `edges` 記錄留下的規則最多能產生幾個切點，每個基本條件算兩個。檢查 `r` 時，`fuel` 是「留下的規則加上 `r` 自己」的切點數再加一。程式裡的 `ponytail:` 註解寫明：這個量應該夠，但沒有證明。不夠時只會回答 `false`，也就是少找到幾條，不會錯報。
- `unflagged rs flags` 留下標記是 `false` 的規則。`unflagged_cons_true` 和 `unflagged_cons_false` 是給 `simp` 用的展開引理。
- **`eval_unflagged_shadowed`（里程碑 1.4）**：刪掉所有被標記的規則後，每個封包的結果都不變，不論 oracle 是什麼。證明對規則清單歸納，並把命題加強成「前面接任何留下的規則 `kept` 都成立」：
  - 被標記的規則用 `eval_erase_of_covers` 刪掉。
  - 沒被標記的規則移進 `kept`。

為什麼要一條一條處理，而不是每條規則各自檢查：兩條規則可能互相涵蓋，例如兩條一模一樣的規則。各自檢查會把兩條都標記，兩條都刪掉就錯了。`shadowed` 只拿留下的規則當 `pre`，所以刪掉的規則不會被拿來當作刪別人的理由。

模組開頭還提醒一件事：模型把 `opaque` 條件當成封包在那一跳的性質。有副作用的模組（`-m recent --set`、`quota`、`statistic --mode nth`、`hashlimit`）在封包經過卻沒符合時，也會更新內部狀態。被標記的規則如果用到這種模組，刪掉前要人工確認。

#### 檔案末的例子

- `halves`：前兩條規則分別放行 `192.168.1.0/24` 的前半和後半，第三條丟棄整個 `/24`。前兩條單獨都不涵蓋第三條，合起來才涵蓋。結果是 `[false, false, true]`。
- `mixed`：七條規則，涵蓋四種情況：
  - 什麼都不符合的規則。
  - 依埠把 TCP 切成兩半。
  - 刪掉一條之後，下一條仍然被涵蓋。
  - 需要 oracle 的規則不會被標記。
- 其他欄位各有一個例子：目的位址、`ct` 的五種狀態、介面。少了 `untracked` 那條規則，最後一條就不被涵蓋。
- `never`：`10.0.0.0/8` 且非 `10.0.0.0/8`。它什麼都不符合，但要在 `/8` 的邊緣切開才看得出來。最後一個例子確認：右半邊已經有確定值時，不會蓋掉左半邊需要的切點。

### 1.4 `Iptables.lean` 和相關腳本：讀 `iptables-save`（里程碑 1.5）

**這個檔案不在信任基礎內**，裡面沒有任何定理。它把 `iptables-save` 的輸出讀成 `Rule` 清單，再印成一個 Lean 檔，也就是 `HomeConfig.lean`。定理是關於印出來的檔案，所以要拿那個檔案和原始規則對照檢查。

讀取器只有一條必須守住的規則：**不能讓一條規則比 iptables 更「確定」地符合。**

- 多加一個 `opaque` 條件永遠安全。近似把它當成 `unknown`，真實語義也可以把它決定成 `true`。所以看不懂的條件都變成新的 `opaque`。
- 少一個條件、少一條規則，或讀錯一條規則，都不安全。所以其他看不懂的東西一律報錯，並附上行號。

#### 處理流程

```
文字 ── parse ──┬─ 逐行 tokenize，分出 *table、:chain 宣告和 -A 規則（Raw）
                ├─ flatten：從 INPUT、FORWARD、PREROUTING 出發，展開自訂鏈
                │    └─ 每條規則交給 parseRule → groups → cond（條件）、target（目標）
                ├─ toRules：filter 表的結果變成 Rule
                ├─ toDnat：nat 表的結果變成 Dnat
                └─ 得到 Config
Config ── render ── Lean 原始碼
```

#### 主要函式

- `tokenize`：用空白切字，但雙引號裡的內容保持完整，也處理 `\"`。引號沒有關好就報錯。
- `groups`：把字切成一組一組的 `[!] -選項 參數…`。`!` 只能放在選項前面；舊式的 `--opt ! x` 會報錯。
- `cond line mod o args`：把一個條件變成 `Match`。`mod` 是目前的 `-m` 模組。
  - `-s`、`-d`：位址前綴，由 `parsePrefix` 和 `parseIPv4` 讀取。數字由 `nat?` 讀取，只接受純十進位數字；Lean 內建的 `String.toNat?` 還會接受 `1_000`，所以另外寫了 `nat?`。支援舊版的點分隔遮罩，例如 `/255.255.255.0`；不連續的遮罩報錯。
  - `-p`：協定名稱或編號，名稱和編號的對照表是 `protoNumbers`。`all` 和 `0` 代表全部協定。
  - `--dport`：只在 `portModules` 列出的模組裡解讀，也就是 `tcp`、`udp` 這類有目的埠的模組。其他模組的同名選項變成 `opaque`。
  - 埠範圍由 `parsePorts` 讀取，每個埠由 `parsePort` 讀取，只接受數字，服務名稱（例如 `ssh`）會報錯。範圍寫反時（例如 `2000:1000`）不報錯，而是讀成不符合任何埠，和 Linux 核心的行為相同。
  - `--dports`：只在 `multiport` 裡解讀，變成多個埠範圍的 `or`。
  - `--ctstate`、`--state`：由 `ctOf` 讀成五種狀態，好幾個狀態用 `mkOr` 串成 `or`。其他狀態名稱變成 `opaque`。
  - `--comment`：不限制封包，直接略過。
  - `-i`、`-o`：`+` 代表任何介面；`eth+` 這種前綴變成 `opaque`；名稱只能用英文字母、數字和 `._-`，否則報錯。
  - 其他以 `--` 開頭的選項，以及 `-f`：變成 `opaque`。其他單一 `-` 的選項：報錯。
- `opaqueOf`：產生一個新的 `opaque` 編號，並記下原文和行號。**同樣的文字每出現一次，就給一個新編號**，因為它在不同規則可能有不同結果。例如兩條 `-m limit` 各有自己的計數器。
- `target` 把目標名稱讀成 `Target`：
  - `ACCEPT` 是放行；`DROP` 和 `REJECT` 都是丟棄；`RETURN` 另外處理。
  - 自訂鏈的名稱是跳過去。
  - 只記錄或標記、不做決定的目標（`nonTerminating` 列出的 `LOG`、`MARK` 等）直接略過。
  - `DNAT` 必須剛好有一個 `--to-destination`，由 `parseDnat` 讀成位址和埠。
  - 其他目標報錯。
- `parseRule`：依序處理每一組，用 `mkAnd` 把條件串起來，遇到 `!` 用 `mkNot`。`-g`（goto）只接受沒有其他選項的自訂鏈。
- `flatten`：把自訂鏈展開到呼叫它的地方。
  - `-j CHAIN`：被呼叫的鏈裡每條規則，都加上「呼叫那條規則的條件」當前提條件。
  - `RETURN`：之後的規則都加上「非（`RETURN` 的條件）」當前提條件。
  - `-g CHAIN`：和 `-j` 一樣展開。但 goto 結束後不會回到原本的鏈，所以原本那條鏈之後的規則，也要加上「非（這條 goto 的條件）」。
  - `fuel` 是宣告的鏈數加一。用完表示鏈之間有迴圈，報錯。
  - 每條產生的規則都記住來源路徑。例如 `l.22 > l.35` 表示第 22 行跳過去，再到第 35 行的規則。
- `toDnat`：在 `nat` 表裡，`ACCEPT` 代表不再做 DNAT，所以它變成之後 DNAT 規則的前提條件。
- `parse`：讀整個檔案。
  - 同一個表出現兩次就報錯，因為 `iptables-restore` 會用第二個蓋掉第一個。
  - 只讀 `modelled` 列出的三條鏈：`filter` 表的 `INPUT`、`FORWARD`，以及 `nat` 表的 `PREROUTING`。
  - 其他表和其他內建鏈（內建鏈的名稱列在 `builtins`）的規則數量記在 `ignored`，產生的檔案會列出來。
- `render`、`showMatch`、`showAddr`、`showCt`、`showAction`：印成 Lean 原始碼。規則原文和 `opaque` 原文只會出現在 `--` 註解裡。註解外的內容只由數字、固定的建構子和受限的介面名稱組成，所以就算有人故意寫一份惡意的規則檔，也沒辦法插入 Lean 程式碼。

#### 相關腳本

- `scripts/GenConfig.lean`：呼叫 `parse` 和 `render`，產生 `HomeConfig.lean`。
- `scripts/TestIptables.lean`：讀取器的回歸測試。每個案例是一段規則，加上預期的 `INPUT` 規則，或者預期要報錯。
- `scripts/CheckRules.lean`：在很多真實規則集上跑 `parse` 和 `shadowed`。它統計哪些條件變成 `opaque`，並列出遮蔽規則的路徑。同一條自訂鏈被好幾個地方呼叫時，每份展開的副本會各自檢查。所以要刪掉第 `b` 行，必須它的每一條路徑都被列出來。

### 1.5 `Examples/HomeConfig.lean`：產生出來的規則

這個檔案由 `GenConfig.lean` 從 `examples/home.rules` 產生，不要手動修改。內容如下：

- `inputPolicy` 和 `input`：`INPUT` 鏈，8 條規則，預設丟棄。
- `forwardPolicy` 和 `forward`：`FORWARD` 鏈，8 條規則，預設丟棄。
- `dnat`：1 條規則，把從 `wan0` 進來的 TCP 443 轉給 NAS `192.168.1.10:443`。
- 一個 `opaque` 條件：第 25 行的 `-m limit --limit 5/sec`。
- 每條規則前面都有註解，寫出它來自哪一行。

第二章的定理是關於這些定義，不是關於原本的 `home.rules`。

---

## 2. 第二章：網路

### 2.1 `Topology.lean`：網路、可達性、隔離

#### 網路和語義

`Net n` 是一個有 `n` 個位置的網路：

- `link a b`：`a` 到 `b` 有沒有連線。
- `filter c`、`policy c`：封包進入 `c` 時要過的規則，以及預設政策。
- `dnat c`：封包到達 `c` 時套用的 DNAT 規則，對應 `nat PREROUTING`，預設是沒有。它只看得到進入介面，因為 PREROUTING 的時候還沒決定離開介面。
- `ifaces a c`：`a → c` 這一跳經過的介面。這個欄位**沒有預設值**。如果預設成「沒有介面」，忘了填的網路會把每個 `-i`、`-o` 條件都判錯，所以要求每個網路明確寫出來。

順序要注意：模型在 `c` 先過濾，再做 DNAT，和 Linux 的順序相反。所以 DNAT 只能放在過濾規則全部放行的位置。`Home.lean` 就是這樣安排的。

`Semantics n` 描述一跳怎麼處理封包：

- `accepts a c p`：`a → c` 這一跳放不放行 `p`。
- `rewrite a c p`：`p` 可能被改寫成哪些封包。

三種網路語義：

- `Net.concrete net oracle`：真實網路，使用同一個 oracle。放行用 `eval` 判斷，改寫用 `dnatEval`，清單裡只有一個結果。
- `Net.upper net`：上界近似，不需要 oracle。放行用 `evalApprox .upper` 判斷，改寫用 `dnatUpper`。
- `Net.real net`：每一跳都可以用**不同的** oracle。時間、速率限制這類模型沒追蹤的狀態，在不同跳可能有不同結果，`real` 把這一點也算進去。主要定理都是關於 `real`。

`Net.lts net sem` 把網路寫成 CSLib 的標記轉移系統 `LTS`：

- 狀態是 `(位置, 封包)`。
- 標記是這一跳 `(a, c)`。
- 一步 `(a, p) → (c, q)` 成立的條件：`a` 到 `c` 有連線、這一跳放行 `p`、`q` 是 `p` 可能的改寫結果之一。

用 `LTS` 的好處是 CSLib 已經定義好多步轉移 `MTr`、可達 `CanReach` 和不變量 `TrInv`，也證明了「每一步都保持的不變量，多步也保持」（`mtrInv_of_trInv`）。

#### 隔離

`Isolated lts pre post src dst` 的意思是：符合 `pre` 的封包從 `src` 出發，永遠不會以符合 `post` 的樣子到達 `dst`。

需要 `post` 是因為模型沒有路由，封包可以走任何過濾規則允許的連線。所以「訪客到不了主網段」要寫成「訪客的封包不會以發給主網段主機的樣子到達」，而不是「沒有任何封包到達」。

程式裡的 `ponytail:` 註解寫明：沒有建模路由只會多出路徑，所以隔離證明仍然成立；但找到的路徑在真實網路裡不一定存在。

#### 從近似搬到真實網路

- `canReach_of_tr`：如果一個 LTS 的每一步也是另一個 LTS 的一步，那前者到得了的地方，後者也到得了。證明對多步轉移歸納。
- **`Net.isolated_of_upper`（里程碑 2.1、2.4）**：在上界近似上證明的隔離，在 `real` 上也成立。證明的想法是：`real` 的每一步，都是某個 oracle 的具體語義走的一步。這一步也是上界近似的一步，因為：
  - 放行的部分由 `upper_sound` 保證；
  - 改寫的部分由 `dnat_upper_sound` 保證。

  所以 `real` 到得了的地方，上界近似也到得了（`canReach_of_tr`）。反過來說，上界近似到不了，`real` 就到不了。
- `Net.real_of_concrete`：只用一個 oracle 走出的路徑，也是 `real` 的路徑。用來證明「某個封包到得了」。

#### 可執行的搜尋 `reachK`（里程碑 2.2）

`reachK sem k a p b` 回答：從 `(a, p)` 出發，`k` 跳以內能不能到 `b`。它是回傳 `Bool` 的函式，所以可以用 `decide` 讓 Lean 直接算出答案。

- `reachK_succ`、`reachK_self`、`reachK_mono`：展開一層的寫法、起點就是終點時一定到得了、多走一跳不會少掉目的地。
- **`Net.reachK_sound`**：`reachK` 回答 `true`，就真的有一條路徑（`CanReach`）。證明對 `k` 歸納。這個定理用來證明「某個封包到得了」，例如 `guest_reaches_internet`。
- **`Net.reachK_complete`**：在不改寫封包的語義下（每一跳的 `rewrite` 都是 `[p]`），只要真的有路徑，`reachK` 走 `n` 跳就找得到。

完整性的證明在 `Completeness` 區塊，思路是：

1. 封包不變時，「`k` 跳內能到 `b` 的位置」可以看成一個集合。這個集合隨 `k` 只增不減（`reachK_mono`）。不改寫時，`reachK_succ_of_id` 把展開一層的寫法簡化成只看位置。
2. 只要有一次多走一跳沒有增加任何位置，之後就永遠不會再增加（`reachK_stable_succ`、`reachK_stable_add`）。
3. 如果一直增加，走了 `k` 跳之後集合至少有 `k + 1` 個位置（`reachK_card`）。但總共只有 `n` 個位置。
4. 所以到第 `n` 跳時，集合一定已經停止增加（`reachK_stable`）。
5. 對任何一條路徑，從終點往回推，每一步的位置都在「`n` 跳內」的集合裡（`reachK_complete`）。

有 DNAT 時封包會變，第 1 步的集合就不再固定，這個論證不成立。所以完整性只對不改寫的語義證明。

#### 用不變量證明隔離

- **`Net.isolated_of_invariant`（里程碑 2.3、2.4、2.6）**：要證明隔離，先找一個不變量 `inv c p`，意思是「封包 `p` 可能出現在位置 `c`」。然後證明三件事：
  1. 起點：符合 `pre` 的封包在 `src` 時，`inv` 成立。
  2. 每一步：`inv a p` 成立、`a` 到 `c` 有連線、這一跳放行 `p`、`q` 是改寫結果，那麼 `inv c q` 成立。
  3. 終點：`inv dst q` 成立時，`q` 不符合 `post`。

  證明直接套用 CSLib 的 `mtrInv_of_trInv`。這個方法不用搜尋，也不用 `bv_decide`，所以封包空間再大也沒有影響。
- **`Net.isolated_of_guard`（里程碑 2.3）**：不改寫封包時的簡單版本。只要每一跳進入 `dst` 時都丟棄符合 `pre` 的封包，而且 `src ≠ dst`，就證明了隔離。它的做法是拿「`pre p` 成立，而且 `c ≠ dst`」當不變量，套用 `isolated_of_invariant`。

#### 檔案末的例子

- `homeNet`：四個位置，外網（0）、路由器（1）、訪客網段（2）、NAS（3）。只有進入 NAS 時要過 `guestRules`。
- 一個 `reachK` 的例子：即使用上界近似，訪客的封包也到不了 NAS。
- `dnatOifNet`：一條 DNAT 規則測試 `-o eth0`。PREROUTING 時沒有離開介面，所以它不會符合。這個例子確認 `concrete` 和 `upper` 在做 DNAT 時把 `oif` 設成 `none`。
- **`homeNet_guest_isolated`**：不論 `opaque` 條件怎麼決定，訪客發給 NAS 的封包都不會到達 NAS。「訪客發給 NAS 的封包」由 `guestNasTraffic` 定義，正好是 `guestRules` 第一條規則針對的封包。證明分三層：
  1. `isolated_of_upper` 把結論搬到真實網路。
  2. `isolated_of_guard` 把問題縮小成「進入 NAS 的那一跳會丟棄」。
  3. `simp` 算出 `guestRules` 的第一條規則確定符合。

### 2.2 `Examples/Home.lean`：家用路由器的完整例子

這個檔案把 `HomeConfig` 放進一個有 13 個位置的網路，證明真實設定檔的性質。

#### 位置

| 位置 | 是什麼 | 介面 |
|---|---|---|
| 0、1 | 外網：發送、接收 | `wan0` |
| 2、3 | 訪客網段：發送、接收 | `guest0` |
| 4、5 | 主網段：發送、接收 | `lan0` |
| 6、7、8 | 路由器，封包分別從 `wan0`、`guest0`、`lan0` 進來 | |
| 9 | 路由器本身的服務 | |
| 10、11 | VPN 使用者：發送、接收 | `wg0` |
| 12 | 路由器，封包從 `wg0` 進來 | |

- `router c`：位置 6、7、8、12。
- `side c`：位置在哪個介面後面。路由器本身的服務（9）沒有介面。
- `net` 的設定：
  - 連線：每個發送位置連到對應的路由器位置；每個路由器位置連到所有接收位置和 9。
  - 進入 9 要過 `INPUT`；進入路由器位置一律放行；進入接收位置要過 `FORWARD`。
  - DNAT 放在路由器位置。那裡的過濾規則一律放行，所以「先過濾、後 DNAT」的順序不影響結果。
  - 介面：從路由器出發時是 `(side a, side c)`；進入路由器時是 `(side c, none)`。

為什麼把發送和接收拆開：接收位置是終點，沒有連出去的線。這個假設會刪掉一些路徑。例如外網收到訪客的封包後，再轉發回路由器，經過 DNAT 進到主網段。收到之後再送出去的東西，算是一個新的封包，要從發送位置出發，需要另一個定理來處理。程式裡的 `ponytail:` 註解寫明：這個拆法代替了路由表，也代替了這個假設；要建模會轉發封包的主機，就得把位置合併。

#### 證明模式

每個隔離定理都用同一個模式：

1. **區域引理**（`guest_region`、`wan_region`、`vpn_region`、`to_vpn_region`）：從某一組位置出發的連線，只會到同一組位置，除了少數幾條「出口」。這是有限的檢查，用 `decide` 跑過 13 × 13 種組合。
2. **不變量**：「位置在這一組裡，而且封包還是新連線（以及其他需要的性質）」。
3. **每一步**：一般的連線由區域引理處理。每條出口用 `simp` 展開 `HomeConfig` 的規則，算出上界近似一定丟棄。
4. **改寫**：`mem_dnatUpper_fields` 保證 DNAT 不改 `ct` 和 `proto`。
5. **搬回真實網路**：用 `isolated_of_upper`。

介面是確定的條件，不是 `opaque`，所以這些定理不靠來源位址。封包裡寫什麼來源位址，結論都一樣。

#### 隔離定理

| 定理 | 內容 | 不變量的區域 | 出口 |
|---|---|---|---|
| `guest_lan_isolated` | 訪客不能開新連線到主網段。偽造主網段的位址不行，連路由器的公開位址再被 DNAT 轉送也不行。 | `[2, 7, 1, 3, 9, 11]` | 7 → 5 |
| `wan_router_isolated` | 外網不能開新的 TCP 連線到路由器本身的服務。 | `[0, 6, 1, 3, 5, 11]` | 6 → 9 |
| `vpn_lan_least_privilege` | VPN 使用者到達主網段的新連線，只會是 NAS 的網頁介面或檔案分享（TCP 443、445）。 | `vpnInv` | 12 → 3、5、9 |
| `vpn_router_isolated` | VPN 使用者不能開 TCP 連線到路由器本身。 | `vpnInv` | 同上 |
| `vpn_guest_isolated` | VPN 使用者不能開連線到訪客網段。 | `vpnInv` | 同上 |
| `vpn_clients_isolated` | 外網、訪客和主網段都不能開連線到 VPN 使用者。 | `[0, 2, 4, 6, 7, 8, 1, 3, 5, 9]` | 6、7、8 → 11 |

三個 VPN 定理共用同一個不變量和同一個步驟引理：

- `nasFiles q`：`q` 發給 NAS，而且是 TCP 443 或 445。
- `vpnInv c p`：`p` 是新連線，而且符合下列其中一種：
  - 位置在 `[10, 12, 1, 11]`；
  - 位置是 5，而且 `nasFiles p`；
  - 位置是 9，而且 `p` 不是 TCP。
- `dead_ends`：5 和 9 沒有連出去的線，所以封包到了那裡，不必再考慮下一步。
- `vpn_step`：每一步都保持 `vpnInv`。三條出口各自處理：
  - 12 → 3（訪客網段）：`FORWARD` 一定丟棄。
  - 12 → 5（主網段）：要證明的不只是「會丟棄」，而是「放行的話一定是 `nasFiles`」。`simp` 會把規則裡三值的 `⊓`、`⊔` 變成 `min`、`max`，證明先用兩個小引理把它們折回一個 `ofBool`，再從「這個 `ofBool` 是 `true`」讀出哪些測試通過了。
  - 12 → 9（路由器本身）：`INPUT` 丟棄所有 TCP。
- 三個定理的差別只在終點那一步：`vpnInv` 在 5 時是 `nasFiles`、在 9 時不是 TCP、在 3 時根本不可能。

#### 定理不是空話

隔離定理也可能因為「根本沒有連線」而成立，那樣就沒有意義。所以這個檔案也證明了下面幾件事。

連線確實存在（用 `decide` 檢查）：

- 2 → 7 → 5、0 → 6 → 9。
- 10 → 12 → 3、5、9，以及 6、7、8 → 11。

該通的確實會通（用 `reachK_sound` 找到路徑，再用 `real_of_concrete` 搬到 `real`）：

- `guest_reaches_internet`：訪客的 HTTPS 封包 `guestToWeb` 可以上網。
- `port_forward_reaches`：外網的 HTTPS 連線 `wanHttps` 經過 DNAT 到達 NAS。
- `vpn_reaches_nas`：VPN 使用者可以用 NAS 的檔案分享（`vpnToSmb`）。
- `vpn_reaches_dns`：VPN 使用者可以用路由器的 DNS（`vpnDns`），所以 `vpn_router_isolated` 只擋 TCP。

改壞的設定確實會被抓到：

- `leakyNet`：多加一條常見的錯誤規則 `-I FORWARD -o lan0 -j ACCEPT`，訪客就能連到 NAS。
- `leakyVpnNet`：很多 WireGuard 教學把 `-I FORWARD -i wg0 -j ACCEPT` 放在 `PostUp`。加了這行，VPN 使用者就能連主網段的任何主機，例如用 `vpnToSsh` 連另一台主機的 SSH。
- `guideNet`：教學裡常見的另一種寫法，在最後附加兩行 `-A`：
  - 第一行 `-i wg0 -j ACCEPT` 不會生效，因為 `VPN` 鏈已經以 `DROP` 結尾。
  - 第二行 `-o wg0 -j ACCEPT` 讓主網段可以連到 VPN 使用者（例子是 `lanToVpn`），違反 `vpn_clients_isolated`。

#### 一個發現：DNS 對整個外網開放

`dns_open_to_wan`：不論 `opaque` 條件怎麼決定，路由器都會接受從 `wan0` 進來的 DNS 查詢（UDP 53，例子是 `wanDns`）。證明用 `lower_sound`：下界近似已經放行，所以真實防火牆一定放行。原因是第 23 行沒有限制進入介面。修法是在第 23 行加上 `-i lan0`，再替 `-i guest0` 另外加一條。

### 2.3 `scripts/Batfish.lean`：和 Batfish 交叉比對（里程碑 2.5）

Batfish 讀不懂 `home.rules` 的大部分內容，所以改成比對一份翻譯。這一層不是證明，是交叉檢查，結果記錄在 README 第 12 節。

- `Batfish.lean junos`：從 `HomeConfig`（也就是定理用的同一份定義）產生 Juniper SRX 的設定。
  - `plan` 記錄 `iptables-save` 裡沒有的資訊：每個介面的 Junos 名稱、路由器在每一側的位址，以及對應的模型位置。一個 `example` 用 `decide` 確認 `plan` 和 `Home.side` 一致。
  - `terms` 在「介面已知、新連線、`opaque` 條件成立」的前提下，把條件展開成「好幾個項的或，每一項是好幾個測試的且」。介面和連線狀態的測試在這裡就決定掉。遇到不能翻譯的東西，例如否定的封包測試，或另一個 `opaque` 條件，就報錯，不用猜的。
  - `fields` 把一個項整理成每個欄位最多一個測試。同一個欄位測兩次、有埠卻沒有協定，都會報錯。
  - `INPUT` 變成每個介面的輸入過濾器；`FORWARD` 變成每一對區域的安全政策；DNAT 變成目的 NAT 規則。
- `Batfish.lean flows`：列出測試流量，也就是每一側 × 每個目標 × 每種服務，並附上模型用 `reachK` 算出的答案。
- `batfish_check.py`：讓 Batfish 追蹤每個流量，和模型的答案比對；也讓 Batfish 針對隔離定理搜尋所有封包。

---

## 3. 主要定理的依賴關係

```
guest_lan_isolated、wan_router_isolated、vpn_lan_least_privilege、
vpn_router_isolated、vpn_guest_isolated、vpn_clients_isolated
├─ Net.isolated_of_upper
│   ├─ upper_sound       ← Match.eval3_infoLE ← CSLib 的 InfoLE.compl、inf、sup
│   ├─ dnat_upper_sound  ← Match.eval3_infoLE
│   └─ canReach_of_tr
├─ Net.isolated_of_invariant ← CSLib 的 LTS.mtrInv_of_trInv
├─ 區域引理與 dead_ends（decide）
└─ mem_dnatUpper_fields ← mem_dnatUpper

homeNet_guest_isolated ← Net.isolated_of_upper、Net.isolated_of_guard ← Net.isolated_of_invariant

dns_open_to_wan ← lower_sound ← Match.eval3_infoLE

guest_reaches_internet、port_forward_reaches、vpn_reaches_nas、vpn_reaches_dns
└─ Net.reachK_sound、Net.real_of_concrete

eval_unflagged_shadowed ← eval_erase_of_covers ← covers_sound ← coversBox_sound
└─ Match.evalBox_infoLE、Box.split_mem、Match.split?_mem、Box.not_mem_of_noCt

evalApprox_of_isKnown ← Match.eval3_of_isKnown

Net.reachK_complete ← Net.reachK_stable ← Net.reachK_card、Net.reachK_stable_add
```

## 4. 要信任什麼

一個定理證完之後，結論是否可靠取決於下面幾件事。README 第 8 節有完整說明，第 10 節列出已知限制。

- Lean 的核心，以及 CSLib 裡被用到的定理。
- 定理的敘述說的是你想說的事，尤其是 `pre`、`post`、起點和終點。
- `HomeConfig.lean` 和原始規則一致。讀取器不在信任基礎內，要人工對照。
- `Home.lean` 的拓樸和真實接線一致，並接受「接收位置是終點」的假設。
- 模型的簡化可以接受：沒有路由、先過濾後 DNAT、只有 IPv4、連線追蹤表本身沒有建模。
