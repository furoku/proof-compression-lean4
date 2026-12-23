# Veklych 形式化の実測（2026-11-24、One が再コンパイルと再測定で検証）

## 検証状態

- ファイル: f-expansion/Veklych.lean、1,036 行・43,178 文字。
- `lake env lean` 終了コード 0（再実行で確認、最終コンパイル約12秒）。
- `#print axioms qr_veklych` = [propext, Classical.choice, Quot.sound] のみ。
- sorry / admit: grep 0 件。
- import は2本のみ: LegendreSymbol.Basic、LegendreSymbol.ZModChar。QuadraticReciprocity / JacobiSymbol / GaussSum 系は不使用。eisenstein_lemma / gauss_lemma も不使用（経路として独立）。

## ステップ別：見積 → 実績（行数）

| ステップ | 見積 | 実績 |
|---|---|---|
| S0 定義 | 15–30 | 26 |
| S1 スケーリング | 40–70 | 78 |
| S2 系 | 20–35 | 48 |
| S3 S₂(0) | 30–50 | 57 |
| S4 S₂(1) | 50–80 | 158 |
| S5 閉形式 | 25–40 | 14 |
| S6 畳み込み | 120–190 | 148 |
| S7 法 q 帰着 | 30–50 | 約31（関連節全体では57） |
| S8 軌道計数 | 120–200 | 393 |
| S9 組み立て | 20–35 | 32 |
| ヘッダー | — | 25 |
| 合計 | 470–780 | 1,036 |

- 合計は見積の上限を約33%超過。主因は S8（393行、見積上限の約2倍）と S4（158行）。
- S8 の設計：群作用 API は使わず、`ZMod.finEquiv` で添字を移し、巡回シフトの軌道による fiber 分解（Finset.sum_fiberwise_of_maps_to）で構成。
- S8 後半の反復の大半は、section 変数の暗黙の素数がメタ変数化して型クラス解決が詰まる問題の解消に費やされた（型注釈と名前付き暗黙引数で解決）。詳細は veklych-worklog.md。
- コンパイル反復は合計20回以上（見積 25–45 サイクルの下限側）。

## 証明項サイズ（M4、Expr ノード数・共有なし・定数は展開しない）

- qr_veklych: 123,825（measure_terms_veklych.lean で測定）
- 比較（同一規約）：Mathlib 65,135 / qr_eisenstein 10,495 / zolotarev 補題 135,225 / qr_zolotarev 20,847。
- 注意：qr_veklych の値は自前の補題群を定数として参照する最上位の項の大きさであり、経路全体の重さは行数（1,036行）と併せて読むこと。

## 予実

- 計算コスト: 0 CCU（Lean は CPU のみ、見積通り）。
- 行数: 見積 470–780 → 実績 1,036（超過の主因は S8 と S4、上記の通り）。
