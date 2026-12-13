# Veklych の minimalist proof の Lean 4 形式化可能性見積もり

- 作成日: 2026-11-23
- 対象論文: Bogdan Veklych, "A Minimalist Proof of the Law of Quadratic Reciprocity", Amer. Math. Monthly 126 (10), p. 928 (2019). arXiv:2106.08121 [math.HO], v1, 2021-06-08 投稿。
- 見積もり対象: 上記証明を Lean 4 / Mathlib v4.35.0 で、対象定理 `legendreSym.quadratic_reciprocity` を呼び出さずに形式化する場合の工数。実際に形式化はしていない。本書は見積もりのみである。
- 前提環境: 本プロジェクトの Eisenstein 経路の検証で使用したものと同じ Mathlib v4.35.0 の実物ソース（`~/workspace/crispr9/lean-feeltest-2026-11-10/lean_feeltest/.lake/packages/mathlib/Mathlib/`、以下 `Mathlib/` と略記）に対して grep で部品の有無を確認した。
- 行数の単位: Lean ソースの行数（命題文と証明を含む、コメントを除く概数）。

## 1. 論文の証明のステップ分解

論文は全1ページ（Monthly p. 928、arXiv 版も1ページ）で、補足法則（-1 と 2 の場合）抜きの相互法則の証明である。著者自身の位置づけは「Eisenstein の証明の一つに似ているが、より短い」（arXiv:2106.08121, p. 1 冒頭）。以下、段落単位でステップに分解する。記号: p, q は異なる奇素数、(a/p) はルジャンドル記号、χ は Z_p 上の二次指標とする。

| ID | ステップ | 論文での場所 |
|---|---|---|
| S0 | 定義: S_n(t) = Σ_{x_1+…+x_n = t} (x_1…x_n / p)。x_i, t ∈ Z_p 上の、条件付き有限和 | p. 1, 第1段落 |
| S1 | スケーリング: n が奇数、a ≠ 0 のとき S_n(t) = (a/p) S_n(t/a)。変数変換 x_i ↦ x_i/a による和の付け替えと、(a/p)^n = (a/p)（n 奇数）による | p. 1, 第1段落 |
| S2 | S1 の系: 非剰余 a を取ると S_n(0) = 0（n 奇数）。また S_n(a) = (a/p) S_n(1)、偶数側では S_2(a) = (a/p)^2 S_2(1) = S_2(1) | p. 1, 第1段落 |
| S3 | S_2(0) の計算: S_2(0) = Σ_{x≠0} (-x^2/p) = (-1/p)(p-1) | p. 1, 第1段落 |
| S4 | S_2(1) の計算: x(1-x) = x^2 · x^{-1}(1-x) と書き換え、y = x^{-1} で付け替え、Σ_{t} (t/p) = 0 を使って S_2(1) = -(-1/p) | p. 1, 第1段落 |
| S5 | 漸化式と帰納法: S_1(1) = 1 と S6 の漸化式から、奇数 n に対して S_n(1) = ((-1/p)·p)^{(n-1)/2}（整数としての等式） | p. 1, 第2段落 |
| S6 | 畳み込みと評価: S_{n+2}(1) = Σ_t S_n(t) S_2(1-t)（最初の n 座標と残り2座標への分割）と、その右辺を S1〜S4 で評価して S_{n+2}(1) = S_n(1)·(-1/p)·p を得る | p. 1, 第2段落 |
| S7 | 法 q への帰着: n = q とし、オイラーの規準を法 q で使うと S_q(1) ≡ (p/q)·(-1)^{(p-1)(q-1)/4} (mod q) | p. 1, 第2段落末〜第3段落冒頭 |
| S8 | 巡回シフトによる合同式: q 個の巡回シフトは、すべて等しいタプルを除き相異なる。相異なる軌道の寄与は q の倍数になるため、法 q では定数タプルの寄与のみが残り、S_q(1) ≡ (q^{-1}/p)^q = (q/p) (mod q) | p. 1, 第3段落 |
| S9 | 結論: S7 と S8 の両辺はともに ±1 の形の数で、法 q で合同。q ≥ 3 なので等しく、相互法則が従う | p. 1, 第3段落末 |

注意: 論文の S7 相当の文は圧縮されて書かれており、符号因子の処理は S5 の閉形式と S8 を組み合わせて初めて閉じる。形式化では、この符号の帳尻合わせを明示的な補題として切り出す必要がある（§3 の不確実性に記載）。

## 2. ステップごとの見積もり

分類は3段階: 「既存部品あり」= Mathlib の定理をほぼそのまま使える／「小さい補題で足りる」= 部品は揃っているが接続のための補題（数行〜数十行）が要る／「自作が必要」= 対応する部品が Mathlib になく、実質的な新規形式化が要る。

### S0. S_n(t) の定義 — 自作が必要（ただし定型作業）

- 内容: `Fin n → ZMod p` 上の条件付き和として定義する。被加数は積に対する二次指標で、`legendreSym` は ℤ からの引き戻しで定義されている（`Mathlib/NumberTheory/LegendreSymbol/Basic.lean:109`）ため、ZMod p の元の積には `quadraticChar (ZMod p)` を直接使う形が自然で、最終段で legendreSym への変換を行う設計になる。
- 部品: `Finset.filter` と `Finset.sum`、`MulChar` の `map_prod`（乗法性）は既存。
- 予想行数: 15〜30 行（定義＋自明な API 数個）。

### S1. スケーリング補題 — 小さい補題で足りる

- 内容: 座標ごとの a による除算は pi 型上の全単射であり、和の付け替えは `Finset.sum_bij` 系で処理できる。指標の積への作用は `quadraticChar` が `MulChar` であることから従う。(a/p)^n = (a/p)（n 奇数）は、値が ±1 であること（`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:144` の `quadraticChar_sq_one`、同 :150 の ±1 への帰着）から従う。
- 難所: 和の条件（座標の合計 = t）が付け替えで t/a に移ることの帳簿処理。等式の形をどう定義するか（t/a を ZMod p の除算で書くか、a·s = t となる s の存在で書くか）で手間が変わる。
- 予想行数: 40〜70 行。

### S2. S_n(0) = 0 などの系 — 既存部品あり＋小さい補題

- 部品: 非剰余の存在は `FiniteField.exists_nonsquare`（`Mathlib/FieldTheory/Finite/Basic.lean:775`）。「χ(a) = -1 ↔ a が平方でない」は `quadraticChar_neg_one_iff_not_isSquare`（`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:158`）。
- 予想行数: 20〜35 行。

### S3. S_2(0) の計算 — 小さい補題で足りる

- 部品: `quadraticChar_sq_one'`（`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:139`、a ≠ 0 で χ(a^2) = 1）。残りは、条件 x_1 + x_2 = 0 の下の和を x ≠ 0 に対する単一和に直す付け替えと、項数 p-1 の計数。
- 難所: S6 の分割ほどではないが、「Fin 2 上の条件付き和を通常の和に直す」操作がここで先行して必要になる。S6 と部品を共有できる可能性がある。
- 予想行数: 30〜50 行。

### S4. S_2(1) の計算 — 自作が必要（小規模）

- 部品: Σ_t χ(t) = 0 はそのものずばりの定理がある: `quadraticChar_sum_zero`（`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean`、§Special values の前、`sum_eq_zero_of_ne_one (quadraticChar_ne_one hF)` で証明）。χ(x^2) = 1 の処理も S3 と同じ部品で足りる。
- 不足: y = x^{-1} による付け替え、すなわち「0 でない元の集合上の逆数写像による和の付け替え」の既製補題は確認できなかった。単数群経由か、ZMod p の部分型上の Equiv を自作する必要がある。ずらし（y-1 が -1 以外の全体を走る）の処理も同様。
- 予想行数: 50〜80 行。

### S5. 帰納法による閉形式 — 小さい補題で足りる

- 内容: S_1(1) = χ(1) = 1（`MulChar` の `map_one`）と S6 の漸化式から、奇数 n への帰納法。2ずつ増える帰納法（`Nat.rec` の変形か、n = 2k+1 と置く形）が必要だが定型的である。因子 p は整数としての p で、Fintype.card (ZMod p) = p の変換を伴う。
- 予想行数: 25〜40 行。

### S6. 畳み込み分割と評価 — 自作が必要（難所1）

- 内容の前半（分割）: (Fin (n+2) → ZMod p) を (Fin n → ZMod p) × (Fin 2 → ZMod p) に分ける。材料はある: `Fin.append`（`Mathlib/Data/Fin/Tuple/Basic.lean:308`）、添字の同型 `finSumFinEquiv`（同ファイル :426 付近）、直積上の和 `Fintype.sum_prod_type`（`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`）。ただし「pi 型上の条件付き和の畳み込み」という形の既製補題は grep で確認できなかった。添字の和（合計 = 1）が t + (1-t) に分かれること、積が2つの積に分かれることを、filter 付きの和の上で同時に処理する必要があり、本証明で最も定型から外れた作業になる。
- 内容の後半（評価）: t ∈ {0, 1} と残りへの和の分割（`Finset.sum_eq_add_sum_diff_singleton` 系）、S1・S2 の系と `quadraticChar_sum_zero` による Σ_{t∉{0,1}} χ(t) = -1 の導出。部品は揃っている。
- 予想行数: 分割 80〜130 行、評価 40〜60 行。

### S7. オイラーの規準による法 q 帰着 — 既存部品あり＋小さい補題

- 部品: オイラーの規準は `legendreSym.eq_pow`（`Mathlib/NumberTheory/LegendreSymbol/Basic.lean:116`、(legendreSym q a : ZMod q) = (a : ZMod q)^(q/2)）。(-1/p) の値は `quadraticChar_neg_one`（`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:257`）または `legendreSym.at_neg_one`（`Mathlib/NumberTheory/LegendreSymbol/Basic.lean:274`）で処理できる。フェルマーの小定理自体は `FiniteField.pow_card_sub_one_eq_one`（`Mathlib/FieldTheory/Finite/Basic.lean:219`）として存在するが、本証明で要るのはこの形ではなくオイラー規準の形である。ウィルソンの定理（`Mathlib/NumberTheory/Wilson.lean:62` の `ZMod.wilsons_lemma`）は本証明では使用しない。
- 難所: ℤ での等式（S5）と ZMod q での合同の往復、および指数 q/2 と (q-1)/2 の同一視（q が奇数であることから従うが、自然数除算の処理が各所に入る）。
- 予想行数: 30〜50 行。

### S8. 巡回シフトの軌道計数 — 自作が必要（最大の難所）

- 論文では3行で済む部分だが、形式化では以下がすべて必要になる。
  1. 巡回シフトの定義: 座標の回転は `finRotate`（`Mathlib/Logic/Equiv/Fin/Rotate.lean:27`）が存在する。これによるタプルへの作用（合成による引き戻し）を、合計 = 1 という条件と積の値を保存する作用として立てる。
  2. 軌道の大きさが 1 か q であること: 軌道・安定化群の理論は存在する（`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`、`Mathlib/GroupTheory/GroupAction/Quotient.lean:184`）。ただし作用する群（位数 q の巡回群）をどう立てるか（ZMod q の加法作用か、`finRotate` の生成する部分群か）で、位数 = q の証明の手間が変わる。
  3. 軌道への和の分割と法 q での消去: 「軌道ごとに和を取り、大きさ q の軌道の寄与が q の倍数になる」という形の既製補題は、grep の範囲（`Mathlib/GroupTheory/GroupAction/FixedPoints.lean` 等）では確認できなかった。`Finset.sum_fiberwise` 系からの組み立てが要る。
  4. 固定点 = 定数タプルの同定と、その寄与の計算: 定数 c は qc = 1、すなわち c = q^{-1}（法 p）。(q : ZMod p) ≠ 0 は異なる素数であることから従う（本プロジェクトの Eisenstein 証明でも使用した `ZMod.prime_ne_zero`）。χ(c^q) = χ(q) の処理は、χ の値が ±1 であることと q が奇数であることによる（`legendreSym.sq_one`、`Mathlib/NumberTheory/LegendreSymbol/Basic.lean:166`、同 :135 の `eq_one_or_neg_one`）。
- 予想行数: 120〜200 行。幅が最も大きいのはこの項目である。

### S9. 最終組み立て — 小さい補題で足りる

- 内容: 「±1 の形の2つの整数が法 q（q ≥ 3）で合同なら等しい」という小補題（`Int.ModEq` の場合分け、q ∤ 2 の利用）と、quadraticChar で書かれた結論を legendreSym の文へ戻す変換。対象定理そのものは呼ばない。
- 予想行数: 20〜35 行。

## 3. 合計見積もり

| 項目 | 予想行数 |
|---|---:|
| S0 定義 | 15〜30 |
| S1 スケーリング | 40〜70 |
| S2 系（S_n(0)=0 等） | 20〜35 |
| S3 S_2(0) | 30〜50 |
| S4 S_2(1) | 50〜80 |
| S5 帰納法 | 25〜40 |
| S6 畳み込み（分割＋評価） | 120〜190 |
| S7 法 q 帰着 | 30〜50 |
| S8 軌道計数 | 120〜200 |
| S9 組み立て | 20〜35 |
| **合計** | **470〜780** |

比較の基準（本プロジェクトの実測値、FINAL-REPORT.md §A・§E）: Eisenstein 経路の最終組み立てはファイル全体で43行（証明本体21行）で済んだが、それは使う補題3個がすべて Mathlib に既存だったためである。Veklych 経路では部品の不足が S4・S6・S8 に集中し、合計は Eisenstein 経路の組み立ての約10〜18倍になる見込みである。なお、Mathlib 自身が Gauss の補題・Eisenstein の補題・格子点計数を形式化したファイル `GaussEisensteinLemmas.lean` が216行であることは、「この水準の初等的補題群の形式化は数百行規模になる」という見積もりの裏付けになる。

工数の目安（AI エージェントの作業として）:
- コンパイル・修正の反復: 25〜45 サイクル。根拠: 本プロジェクトでは、全
...[truncated 2700 chars]