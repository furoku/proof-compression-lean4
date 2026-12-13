# Zolotarev の補題 形式化のための Mathlib API 事前調査

- 調査日: 2026-11-23
- 対象: Mathlib v4.35.0（Lean `leanprover/lean4:v4.35.0`）
- 実物確認先: `~/workspace/crispr9/lean-feeltest-2026-11-10/lean_feeltest/.lake/packages/mathlib/Mathlib/`（以下 `MATHLIB/` と略記）
- 目的: 「奇素数 p、p と互いに素な a に対し、ZMod p 上の乗算 x ↦ a*x が誘導する置換の符号 = legendreSym p a」の形式化に必要な部品の有無を、定理名・ファイルパス・行番号付きで確定する。形式化そのものは行わない。
- 前提確認: `zolotarev` を `MATHLIB/NumberTheory/` と `MATHLIB/GroupTheory/` で検索した結果、出現は **0 件**。Zolotarev の補題自体は Mathlib に存在しない（前回の調査と一致）。

表記: `Equiv.Perm.sign` の値域は `ℤˣ`（整数の単数群 {±1}）である。legendreSym の値域は `ℤ` であるため、両者を結ぶには `ℤˣ → ℤ` の橋渡しが1箇所必要になる（§5 参照）。

---

## 1. 置換の符号 `Equiv.Perm.sign`

所在: `MATHLIB/GroupTheory/Perm/Sign.lean`（全629行）。

### (iv) 定義と準同型としての形 — あり

| 項目 | 名前・場所 | 内容 |
|---|---|---|
| 符号の定義 | `Equiv.Perm.sign`、Sign.lean:358 | `def sign [Fintype α] : Perm α →* ℤˣ`。定義自体が MonoidHom であり、別名の `signHom` は存在しない |
| 内部構成 | `Equiv.Perm.signAux`、Sign.lean:176 | `Perm (Fin n) → ℤˣ`。転倒数のパリティによる定義 |
| 内部構成2 | `Equiv.Perm.signAux3`、Sign.lean:321 | 任意の有限型への拡張に使う再帰的計算 |
| 一意性 | `Equiv.Perm.eq_sign_of_surjective_hom`、Sign.lean:430 | `Perm α →* ℤˣ` の全射準同型は `sign` に一意。この特徴付けで符号を同定する別経路が取れる |

### (ii) 準同型性 — あり

| 名前 | 場所 | 内容 |
|---|---|---|
| `Equiv.Perm.sign_mul` | Sign.lean:366（`@[simp]`） | `sign (f * g) = sign f * sign g`（= `map_mul sign`） |
| `Equiv.Perm.sign_trans` | Sign.lean:370 | `sign (f.trans g) = sign g * sign f` |
| `Equiv.Perm.sign_one`, `sign_refl` | Sign.lean:374, 378 | 恒等置換の符号は 1 |
| `Equiv.Perm.sign_inv`, `sign_symm` | Sign.lean:382, 386 | 逆置換の符号は不変 |
| Finset 積に対する符号 | （専用補題なし） | `sign` が MonoidHom なので `map_prod sign` で代替可能 |

### (iii) 共役不変性 — あり

| 名前 | 場所 | 内容 |
|---|---|---|
| `Equiv.Perm.sign_permCongr` | Sign.lean:552（`@[simp]`） | `sign (e.permCongr p) = sign p`。`permCongr` は同型 e による共役作用そのもの |
| `Equiv.Perm.sign_eq_sign_of_equiv` | Sign.lean:468 | 同型で移した先で符号が一致する一般形 |
| `Equiv.Perm.sign_bij` | Sign.lean:473 | 不動点の外への写像による符号の比較（`sign_prodExtendRight` 等の証明に使用） |

### 互換の符号 — あり

| 名前 | 場所 | 内容 |
|---|---|---|
| `Equiv.Perm.sign_swap` | Sign.lean:389 | `x ≠ y` のとき `sign (swap x y) = -1` |
| `Equiv.Perm.sign_swap'` | Sign.lean:393 | 条件なし版（if 形式） |
| `Equiv.Perm.IsSwap.sign_eq` | Sign.lean:396 | 互換である置換の符号は -1 |

---

## 2. 乗算作用の置換としての構成

### 主経路: `MulAction.toPermHom` — あり

| 名前 | 場所 | 内容 |
|---|---|---|
| `MulAction.toPermHom` | `MATHLIB/Algebra/Group/Action/End.lean`:183付近（`@[simps]`） | 群 G が α に作用するとき `G →* Equiv.Perm α` を与える。内部で `MulAction.toPerm` を使用 |
| 単数の作用のインスタンス | `MATHLIB/Algebra/Group/Action/Units.lean`:52 | `instance instMulAction [Monoid M] [MulAction M α] : MulAction Mˣ α`。M = ZMod p、α = ZMod p（`Monoid.toMulAction` による自身への乗算作用）と組み合わせると `MulAction (ZMod p)ˣ (ZMod p)` が得られる |

したがって、u : (ZMod p)ˣ に対して置換は次で得られる（設計上の想定形）:
`mulPerm u := MulAction.toPermHom (ZMod p)ˣ (ZMod p) u : Perm (ZMod p)`、
かつ `sign ∘ mulPerm` は自動的に `(ZMod p)ˣ →* ℤˣ` の準同型になる。

### 代替・補助の構成

| 名前 | 場所 | 備考 |
|---|---|---|
| 手書きの Equiv | （自作、数行） | `⟨fun x => a * x, fun x => a⁻¹ * x, ...⟩`（a は単数）。インスタンス探索で詰まった場合の確実な代替 |
| `Equiv.mulLeft` | この名前の定義は `Algebra/Group/Equiv/` と `Logic/Equiv/Defs.lean` では確認できなかった | 群自身への左乗算置換が必要な場面では `MulAction.toPermHom G G`（正則作用）で代替する |
| `ZMod.unitsEquiv` 等の ZMod 固有の構成 | 該当なし（検索で確認できず） | 不要。上の汎用構成で足りる |
| `MulAut.toPerm` | `MATHLIB/Algebra/Group/End.lean`:711 | `MulAut M →* Perm M`。今回の用途には過剰 |

---

## 3. 原始根・巡回性

| 項目 | 名前・場所 | 内容・有無 |
|---|---|---|
| (ZMod p)ˣ の巡回性（専用定理） | `ZMod.isCyclic_units_prime`、`MATHLIB/RingTheory/ZMod/UnitsCyclic.lean`:77 | `theorem isCyclic_units_prime {p : ℕ} (hp : p.Prime) : IsCyclic (ZMod p)ˣ`。**あり** |
| (ZMod p)ˣ の巡回性（インスタンス） | `MATHLIB/RingTheory/IntegralDomain.lean`:142 | `instance [Finite Rˣ] : IsCyclic Rˣ`（整域の単数群は巡回的）。ZMod p は体なのでこちらでも到達可能 |
| 生成元の存在 | `IsCyclic.exists_generator`、`MATHLIB/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean`:37 | `∃ g : α, ∀ x, x ∈ zpowers g`。**あり** |
| 生成元の冪で全単数が尽くされる | 同上（`zpowers g` の帰属として）／`Submonoid.powers` 版は `mem_powers_iff_mem_zpowers` 経由 | FiniteField の既存証明（例: `MATHLIB/FieldTheory/Finite/Basic.lean`:279, 809）がこの型を実際に使っている |
| `FiniteField.exists_primitiveRoot` | **なし**（その名前の定理は存在しない） | 近いものは `exists_isPrimitiveRoot`（`MATHLIB/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean`:33、`HasEnoughRootsOfUnity` を仮定する版）と、その deprecated alias `exists_primitiveRoot`（同ファイル:37）。今回の経路では不要（巡回性＋生成元で足りる） |

---

## 4. 符号とサイクルの長さの関係

| 名前 | 場所 | 内容 |
|---|---|---|
| `Equiv.Perm.IsCycle.sign` | `MATHLIB/GroupTheory/Perm/Cycle/Basic.lean`:432 | `hf : IsCycle f` のとき `sign f = -(-1) ^ #f.support`。長さ n のサイクル（support の濃度 n）では `sign = -(-1)^n = (-1)^(n-1)` と等しい。**求める補題はこれで足りる** |
| `Equiv.Perm.sign_of_cycleType` | `MATHLIB/GroupTheory/Perm/Cycle/Type.lean`:164 | `sign f = (-1) ^ (f.cycleType.sum + Multiset.card f.cycleType)` |
| `Equiv.Perm.sign_of_cycleType'` | 同ファイル:157 | `sign σ = (σ.cycleType.map fun n => -(-1 : ℤˣ) ^ n).prod`（サイクルごとの符号の積の形） |
| `Equiv.Perm.sign_of_cycleType_eq_replicate` | 同ファイル:337 | cycleType が単一の長さの replicate の場合の特殊化 |

注意: `IsCycle.sign` の右辺は `ℤˣ` での `-(-1)^n` である。n = p-1（p は奇素数、p-1 は偶数）の場合、`(-1)^(p-1) = 1` より `sign = -1` が得られる。

---

## 5. legendreSym 側の部品と「生成元で決まる」議論

所在: `MATHLIB/NumberTheory/LegendreSymbol/Basic.lean`（`namespace legendreSym`）。

| 名前 | 場所 | 内容 |
|---|---|---|
| `legendreSym.eq_pow` | Basic.lean:116 | オイラーの規準 `(legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2)` |
| `legendreSym.eq_one_or_neg_one` | Basic.lean:135 | a ≠ 0 (in ZMod p) なら値は 1 か -1 |
| `legendreSym.mul` | Basic.lean:154 | 乗法性 `legendreSym p (a*b) = legendreSym p a * legendreSym p b` |
| `legendreSym.sq_one` | Basic.lean:166 | 値の2乗は 1 |
| `legendreSym.eq_one_iff` | Basic.lean:180 | `legendreSym p a = 1 ↔ IsSquare (a : ZMod p)`（a ≠ 0 のとき） |
| `legendreSym.eq_neg_one_iff` | Basic.lean:190 | `legendreSym p a = -1 ↔ ¬IsSquare (a : ZMod p)` |
| `ZMod.pow_div_two_eq_neg_one_or_one` | Basic.lean（Values 節） | `a ^ (p/2) = 1 ∨ a ^ (p/2) = -1`。生成元での値の決定に使用可能 |

「生成元で決まる」議論について:
- MulChar の ext は `MulChar.ext'`（`MATHLIB/NumberTheory/MulChar/Basic.lean`:123、全ての元で一致すれば等しい）があるが、「生成元1点で一致すれば指標が一致する」という専用補題は **確認できなかった（なし）**。
- 代替は一般論で足りる: 両辺とも `(ZMod p)ˣ →* ℤˣ`（または ℤ）の準同型であり、`IsCyclic.exists_generator` で生成元 g を取り、任意の u を `u = g^n`（zpowers の帰属）と書けば、準同型性から両辺とも n 乗に帰着する。この手法は Mathlib 内の既存証明（`FiniteField.forall_pow_eq_one_iff`、Finite/Basic.lean:279 付近）が実際に採用している形である。
- 生成元 g での legendreSym の値が -1 であることの証明には2経路ある: (i) `eq_neg_one_iff` ＋「g が平方なら位数 p-1 と矛盾する」位数の議論、(ii) `eq_pow` ＋ `g^(p/2) ≠ 1`（位数より）＋ `pow_div_two_eq_neg_one_or_one`。どちらも部品は揃っている。
- 値域の橋渡し: `sign` は `ℤˣ` 値、legendreSym は `ℤ` 値。`Int.units_ne_iff_eq_neg` 等の `ℤˣ` の元が ±1 であることの API（`GroupTheory/SpecificGroups/Alternating/Centralizer.lean`:53 で使用例あり）と `Units.val` の単射性で処理する設計になる。専用の橋渡し補題は無いため、この変換は自作部分に含まれる（数行規模）。

---

## 6. CRT 側（後段用）

| 項目 | 名前・場所 | 有無 |
|---|---|---|
| CRT 同型 | `ZMod.chineseRemainder`、`MATHLIB/Data/ZMod/Basic.lean`:889 | `def chineseRemainder {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n`。環同型として **あり** |
| Nat 版 | `Nat.chineseRemainder`、`MATHLIB/Data/Nat/ChineseRemainder.lean` | 剰余を与える関数として あり（ZMod 版の内部でも使用） |
| 直積上の置換の符号（族版） | `Equiv.Perm.sign_prodCongrRight`、Sign.lean:536／`sign_prodCongrLeft`、Sign.lean:546 | `sign (prodCongrRight σ) = ∏ k, sign (σ k)`。直積 `α × β` 上で第2成分に族 σ : α → Perm β を作用させる置換の符号が、符号の積に分解する。**あり** |
| 直積上の置換の符号（対版） | `Equiv.Perm.sign_prodCongr` という名前の補題は **なし** | `Equiv.prodCongr`（`MATHLIB/Logic/Equiv/Prod.lean`:74、Equiv の直積）自体はある。対版の符号公式は prodCongrRight/Left の定数族の場合として導出するか、`sign_permCongr` で共役に帰着させる自作が要る |
| 同型による移送 | `Equiv.Perm.sign_permCongr`、Sign.lean:552 | CRT 同型を Equiv として適用し、ZMod (p*q) 上の置換と直積上の置換の符号を一致させるのに使う。**あり** |
| 合併型の符号 | `Equiv.Perm.sign_sumCongr`、Sign.lean:564 | 直和版。后段では直積を使うため直接は使わない |

後段の注意: CRT 分解後の符号計算に必要な部品（chineseRemainder、permCongr、prodCongrRight の符号公式）は揃っている。ただし「どの置換とどの置換を比較するか」という古典的証明の配置そのもの（Zolotarev 経由で相互法則を導く部分の設計）は部品調査の範囲外であり、形式化段階で確定する事項として残る。また、合成数法に対する一般化 Zolotarev（符号 = Jacobi 記号）は Mathlib に無いため、後段は一般化を経由せず、p, q 素数の場合に直接構成する設計が現実的である。

---

## 7. 形式化の主経路の設計案（前段: Zolotarev の補題）

対象命題の形（設計案）: u : (ZMod p)ˣ に対し
`((Equiv.Perm.sign (mulPerm u) : ℤˣ) : ℤ) = legendreSym p (u : ZMod p)`
（p は奇素数、`mulPerm u := MulAction.toPermHom (ZMod p)ˣ (ZMod p) u`）。

1. **置換の構成**: `MulAction.toPermHom (ZMod p)ˣ (ZMod p)` で `mulPerm : (ZMod p)ˣ →* Perm (ZMod p)` を得る。左辺 `Φ := Equiv.Perm.sign.comp mulPerm : (ZMod p)ˣ →* ℤˣ` は準同型（既存部品のみ）。
2. **生成元の取得**: `ZMod.isCyclic_units_prime hp` で `IsCyclic (ZMod p)ˣ` を有効化し、`IsCyclic.exists_generator` で生成元 g を取る。
3. **生成元の置換は長さ p-1 のサイクル**: `mulPerm g` は 0 を固定し、0 でない元全体の上で推移的に作用する（1 の軌道が生成元の冪 = 全単数）。したがって `IsCycle (mulPerm g)` かつ `#(mulPerm g).support = p - 1`。この2点の証明が前段の主たる自作部分である。
4. **生成元での符号**: `Equiv.Perm.IsCycle.sign` に手順3を代入し、p-1 が偶数であることから `sign (mulPerm g) = -1`（in ℤˣ）。
5. **生成元での legendreSym**: `legendreSym.eq_pow` と位数（`orderOf g = p - 1`）から `(g : ZMod p)^(p/2) ≠ 1`、かつ2乗は 1 なので `= -1`。よって `legendreSym p g = -1`（`eq_neg_one_iff` 経由の別証明も可能）。
6. **一般の u への拡張**: u = g^n と書き、Φ の準同型性と `legendreSym.mul`（冪への展開）で両辺とも `(-1)^n` に帰着する。ℤˣ と ℤ の橋渡しはここで1回だけ行う。
7. **a の形への変換**: 補題の古典的陳述（a : ℤ、(a : ZMod p) ≠ 0）への変換は、a に対応する単数を取る標準的な処理で接続する。

後段（相互法則の導出）は §6 の部品で構成する: `ZMod.chineseRemainder` を Equiv として `sign_permCongr` で移送し、`sign_prodCongrRight` で符号を成分ごとの積に分解する。比較する置換の配置は形式化段階で確定する。

## 8. 不足部品リスト（自作が必要なもの）

| # | 不足部品 | 規模の見込み | 備考 |
|---|---|---|---|
| 1 | `mulPerm g`（g は生成元）が IsCycle であること、および support の濃度 = p-1 | 前段最大の作業。数十行規模 | IsCycle の定義（sameCycle による）への帰着と、軌道が全非零元を尽くすことの証明を含む |
| 2 | ℤˣ 値の符号と ℤ 値の legendreSym の橋渡し（`Units.val` 経由の等式の形の整備） | 数行 | 専用補題なし。`Int.units_ne_iff_eq_neg` 等の既存 API で処理可能 |
| 3 | 生成元 g に対する `legendreSym p g = -1` | 十行規模 | 部品は揃っている（§5）。位数の議論の組み立てのみ自作 |
| 4 | 対版の直積置換の符号公式 `sign (prodCongr σ τ) = ...` | 十行規模（後段） | prodCongrRight の定数族として導出、または permCongr 経由 |
| 5 | 後段の証明配置そのもの（CRT 分解後に比較する置換の組と、その符号の両辺計算） | 後段の主作業 | 部品は揃っているが、古典的証明の Lean 上の配置設計が必要。一般化 Zolotarev（Jacobi 記号版）は Mathlib に無いため経由しない |
| 6 | 「指標が生成元で決まる」専用補題 | 不要（代替あり） | 手順6の zpowers 展開で代替する（Mathlib 内の既存証明と同じ手法） |

## 9. まとめ

- 符号側の API は完備している: 定義（MonoidHom 形）、準同型性、共役不変性、互換の符号、サイクルの符号（`IsCycle.sign`）、直積の符号分解（prodCongrRight/Left）がすべて存在する。
- 巡回性側も完備している: `ZMod.isCyclic_units_prime` と `IsCyclic.exists_generator` が直接使える。`FiniteField.exists_primitiveRoot` という名前の定理は無いが、この経路では不要である。
- 置換の構成は `MulAction.toPermHom` と単数の作用のインスタンスで到達可能である。
- 自作が必要なのは、生成元の置換が長さ p-1 のサイクルであることの証明（前段の中心）、値域の橋渡し、生成元での legendreSym の値の決定、および後段の証明配置である。部品の欠落による行き詰まりは確認されなかった。
