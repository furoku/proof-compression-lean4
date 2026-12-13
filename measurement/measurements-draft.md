# §6 圧縮率測定（確定版。§5 検証完了後に ④ を追加して確定）

## ④ 形式的証明サイズ（実測、TermSizeCheck.lean / termsize.log）

elaborated な証明項の Expr ノード数（共有なしで計数）:
- Mathlib `legendreSym.quadratic_reciprocity`: 65,135
- 本プロジェクト `qr_eisenstein`（同一スクリプトのコピーで計数）: 10,495
- 圧縮率 = 1 − 10,495/65,135 = **83.9%**

注：この指標は「組み立て部分の証明項」の大きさであり、参照される補題の証明項は定数ノードとして数える。両証明とも同形式（大補題への帰着）であるため比較は公平である。依存側の大きさは ③ で別に測る。

## 確定した圧縮率の要約

- ① 記述（文字数）: 1 − 938/1,149 = **18.4%**（行数では 17 → 21 で増加）
- ② 論理: 主要補題 5 → 3、帰着の深さ 4段 → 2段、場合分け 0 → 0
- ③ 依存（経路固有ファイル合計の近似）: 行数 1 − 216/515 = **58.1%**、文字数 1 − 11,452/23,039 = **50.3%**
- ④ 証明項: **83.9%**

実測日: 2026-11-23（wc による実測。証明本体が修正された場合は再測する）

## ① 記述圧縮率の素材

| 対象 | 行数 | 文字数 |
|---|---:|---:|
| Mathlib `legendreSym.quadratic_reciprocity`（docstring＋命題＋証明、QuadraticReciprocity.lean 105–121行） | 17 | 1,149 |
| 本プロジェクト `qr_eisenstein`（命題＋証明、#print 行を含む範囲） | 21 | 938 |
| 本プロジェクトのファイル全体 QR_Eisenstein.lean | 43 | 1,922 |

注：行数では Mathlib が短い（長い rw を1行に詰める記法のため）。文字数では本証明が約18%短い。①は記法依存性が高い指標であり、結論は②③を主とする。

## ③ 依存関係込みの素材（経路固有ファイル、共通基盤 Basic.lean 305行/11,014文字 は両経路に共通のため除外）

| 経路 | 固有ファイル | 行数 | 文字数 |
|---|---|---:|---:|
| Mathlib（ガウス和） | NumberTheory/GaussSum.lean | 403 | 18,340 |
| | LegendreSymbol/QuadraticChar/GaussSum.lean | 112 | 4,699 |
| | 小計 | 515 | 23,039 |
| 本プロジェクト（Eisenstein） | LegendreSymbol/GaussEisensteinLemmas.lean | 216 | 11,452 |
| | 小計 | 216 | 11,452 |

この範囲では行数で約58%、文字数で約50%の削減。ただしこれは「経路固有ファイルの単純合計」という近似であり、推移的 import 全体の総量ではない。限界として最終報告に明記する。推移的閉包の実測（import グラフまたは olean 数）が可能なら差し替える。

## ② 論理圧縮率の素材（主経路の補題段数）

- Mathlib 経路：quadratic_reciprocity → quadraticChar_odd_prime → quadraticChar_card_card → Char.card_pow_card → (gaussSum_sq, gaussSum_frob) の4段の帰着＋基盤理論（MulChar/AddChar/原始指標）。
- Eisenstein 経路：qr_eisenstein → (eisenstein_lemma ×2, sum_mul_div_add_sum_mul_div_eq_mul) の1段の帰着。eisenstein_lemma の内部は gauss_lemma 1段。
- 場合分け：Mathlib 経路は実質0（一般化で吸収）、Eisenstein 経路も0（格子点計数の対角処理1箇所が内部に存在）。第1証明（原典）は8場合。
