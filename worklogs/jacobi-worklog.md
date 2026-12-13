# Jacobi 拡張 作業ログ

課題: Jacobi 記号の相互法則を、Mathlib の QuadraticReciprocity.lean / JacobiSymbol.lean を
import せずに、小さい依存（Basic / GaussEisensteinLemmas / ZModChar / Data.Nat.Factors）で構成する。

## 設計（2026-11-23 開始時点）

- 参照として Mathlib JacobiSymbol.lean の構造を読む: 定義 (86行)、mul_left/mul_right、
  value_at (301行、素数への帰着原理)、at_neg_one (311行)、at_two (321行)、
  qrSign (359行)、quadratic_reciprocity' (404行)、quadratic_reciprocity (423行)。
- 自前版の構成方針は同型: jacobiSymE を primeFactorsList の pmap の積で定義し、
  value_atE で素数に帰着し、素数同士の場合は QR_Eisenstein.lean の qr_eisenstein から
  導いた ratio 形 (legendreSymE_reciprocity') を使う。
- legendreSym.at_neg_one は Basic.lean の部品なので Jacobi 版 at_neg_one は value_atE で得られる。
- legendreSym.at_two は QuadraticReciprocity.lean 側なので使えない。
  ZMod.gauss_lemma で (2/p) を数え上げに帰着させ、指数が p/2 - p/4 になることを示し、
  p % 8 の4場合で χ₈ p と一致させる経路を取る。

## 反復記録

- 反復0: ソース調査（JacobiSymbol.lean / Basic.lean / ZModChar.lean / Data.Nat.Factors.lean の
  定理名確認）。primeFactorsList の API は Data.Nat.Factors.lean に集約されていることを確認。
- 反復1: 第1部（qr_eisenstein の取り込み、legendreSymE_reciprocity'、jacobiSymE 定義、
  mul_left / mul_right / one_left / to_jacobiSymE、value_at、at_neg_one、qrSignE 一式、
  jacobiSymE.quadratic_reciprocity' / quadratic_reciprocity / one_mod_four /
  three_mod_four）を作成。コンパイルエラー3件:
  (i) legendreSym.sq_one は p が明示引数 → `legendreSym.sq_one p hne` に修正。
  (ii) qrSignE.sq_eq_one の pow_mul の書き換え順序 → `← pow_mul, mul_comm _ 2, pow_mul` に変更。
  (iii) quadratic_reciprocity' 内の to_jacobiSymE は Fact インスタンスを合成できない
  → `@legendreSym.to_jacobiSymE p ⟨pp⟩` と明示。
- 反復2: 第1部コンパイル成功（エラー0）。
- 反復3: gauss_lemma の述語の形をプローブで確認。`(x : ℤ)` と型注釈すると binder の型が
  ℤ に寄って失敗する。元ファイルの `((2:ℤ) * x.cast : ZMod p)` の形で一致することを確認。
  cast の計算 `((2:ℤ) * x.cast : ZMod p) = ((2 * x : ℕ) : ZMod p)` は push_cast + ring で通過。
- 反復4: 第2部（legendreSym_at_twoE、jacobiSymE.at_two / at_neg_two）を追加。
  エラー: (i) Even/Odd ゴールを omega が処理できない（この版の omega は Even/Odd 目標が不可）
  → p = 8k + r の場合分けをやめ、指数を `2 * (p / 8)` / `2 * (p / 8) + 1` /
  `2 * (p / 8 + 1)` と直接計算する形に変更。(ii) obtain の型注釈つきパターンが不正
  → p / 8 をそのまま使う形に変更。(iii) at_neg_two で Fact インスタンス不足 → haveI を追加。
  この時点で legendreSym_at_twoE と jacobiSymE.at_two は標準3公理のみに。
- 反復5: at_neg_two の最後の書き換えが失敗。原因は右辺が `ZMod.χ₈'.toMonoidHom ↑p` の形で、
  χ₈' ↑p のパターンが現れないため。`rw [h1, h2]` の後に `exact h3.symm`（defeq で一致）で解決。
- 反復6（最終）: フルコンパイル成功。終了コード 0、エラー 0、sorry/admit の出現 0 件。
  #print axioms は対象8定理すべて標準3公理 [propext, Classical.choice, Quot.sound] のみ。
  ログは jacobi-verify.log に保存。
- 数値チェック（#eval、参考）: jacobiSymE 3 7 = -1、jacobiSymE 2 15 = 1、
  jacobiSymE 5 21 = 1、jacobiSymE (-1) 7 = -1。すべて手計算と一致。

## 最終結果

- ファイル: JacobiViaEisenstein.lean、**355 行 / 16,122 文字**。
- import は次の3本のみ（禁止モジュールは import していない）:
  Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas、
  Mathlib.NumberTheory.LegendreSymbol.ZModChar、Mathlib.Data.Nat.Factors。
- 未達部分: なし。目標（Jacobi 版相互法則＋乗法性＋素数での一致＋(-1) と 2 と -2 の
  補助法則の Jacobi 版）はすべて証明できた。
- 2 の補助法則の経路（設計通り自前で構成）: ZMod.gauss_lemma で (2/p) を
  #{x ∈ Ico 1 (p/2).succ | p/2 < (2x mod p)} に帰着。x ≤ p/2 では 2x < p（p が奇数）
  なので (2x mod p) = 2x、条件は x > p/4 と同値、よって指数は p/2 - p/4。
  p % 8 ∈ {1,3,5,7} の4場合で指数のパリティと ZMod.χ₈_nat_eq_if_mod_eight を照合。
- 残存する警告: if_neg / if_pos の非推奨警告と haveI の linter 警告のみ（証明には無関係）。
