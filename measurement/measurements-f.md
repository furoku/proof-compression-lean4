# F 拡張の実測（2026-11-23、One が再コンパイルと再測定で検証）

測定規約は第1期と同じ：行数・文字数はファイル実物（wc -l -m）、証明項サイズは elaborated Expr ノード数（共有なし、定数は展開しない＝ライブラリを前提とした最上位の項サイズ）。

## 検証済みファイル

| ファイル | 行数 | 文字数 | 内容 |
|---|---|---|---|
| lean_qr/QR_Eisenstein.lean（第1期） | 43 | 938（証明本体部分の測定値。ファイル全体は第1期 §6 参照） | qr_eisenstein |
| f-expansion/Zolotarev.lean | 187 | 7,925 | zolotarev（補題本体）＋ zolotarev_int |
| f-expansion/ZolotarevQR.lean | 792 | 35,199 | 上記187行相当（連結184行）＋ qr_zolotarev 導出（増分 608行） |
| f-expansion/JacobiViaEisenstein.lean | 355 | 16,122 | jacobiSymE 定義＋相互法則一式 |

## 証明項サイズ（Expr ノード数、共有なし）

| 定理 | ノード数 | 備考 |
|---|---|---|
| legendreSym.quadratic_reciprocity（Mathlib、ガウス和経路） | 65,135 | 第1期測定 |
| qr_eisenstein | 10,495 | 第1期測定 |
| zolotarev（補題本体） | 135,225 | サイクル性と support の証明が項を大きくする |
| qr_zolotarev | 20,847 | zolotarev を定数として参照する分、項自体は小さい |
| jacobiSymE.quadratic_reciprocity | 1,359 | 素数への帰着＋ ratio 形の参照で構成 |
| legendreSym_at_twoE | 88,607 | gauss_lemma の数え上げ証明が項を大きくする |

読み方：証明項サイズは「その定理単体の項の大きさ」であり、依存する補題の項は定数参照で数えない。経路全体の重さは行数・文字数と併せて読むこと。zolotarev 本体は項が最大（135,225）で、Eisenstein 接続（10,495）との差は顕著。

## 検証状態

- 全ファイル：lake env lean 終了コード 0（One が再実行して確認）。
- #print axioms：zolotarev、zolotarev_int、qr_zolotarev、qr_eisenstein、legendreSymE_reciprocity'、jacobiSymE.quadratic_reciprocity、legendreSym_at_twoE、jacobiSymE.at_two、at_neg_one、at_neg_two の全てが [propext, Classical.choice, Quot.sound] のみ。
- sorry / admit：全ファイル grep 0 件。
- import：Zolotarev 系は GaussEisensteinLemmas、Perm.Cycle.Basic、ZMod.UnitsCyclic の3本（qr_zolotarev は eisenstein_lemma / gauss_lemma を使用していない）。Jacobi 系は GaussEisensteinLemmas、ZModChar、Nat.Factors の3本。QuadraticReciprocity、JacobiSymbol、GaussSum 経由モジュールはいずれも import していない。

## 反復回数（作業ログより）

- Zolotarev 本体：探査3回＋本体4回
- Zolotarev 導出：反復 0–7（8ラウンド記録）
- Jacobi：6回
- コンパイル時間（最終ラン）：Zolotarev 約8秒、ZolotarevQR 約13秒、Jacobi 約8秒

## Veklych（未形式化、見積のみ）

- 予想 470〜780 行（veklych-estimate.md）。最大の難所は軌道計数 S8（120〜200行）。見積であり実測ではないことを明記する。
