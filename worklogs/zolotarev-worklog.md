# Zolotarev の補題 形式化 作業ログ

環境: Lean 4.35.0 / Mathlib v4.35.0。コンパイル: `cd ~/workspace/crispr9/lean-feeltest-2026-11-10/lean_feeltest && ~/.elan/bin/lake env lean <file>`。各試行は olean キャッシュ取得済み。

## 探査 1 (/tmp/zol-explore1.lean, 71秒)
- 確認済み: `ZMod.card_units p`、 `ZMod.isCyclic_units_prime`、legendreSym の合同性（unfold + rw）、`legendreSym p 1 = 1`、legendreSym の pow 補題（帰納法で証明可）。
- 失敗: mulPerm の適用形 `simp [mulPerm, MulAction.toPerm]` は `u • x = ↑u * x` を残して停止。`Units.smul_def` が別途必要。
- 失敗: 代表元 cast の `▸` による処理（`ZMod.natCast_self` の誤用）。`ZMod.natCast_val` は一般環への cast 版であり、直接の等式には `ZMod.natCast_zmod_val` が正しい。

## 探査 2 (/tmp/zol-explore2.lean, 7秒)
- `ZMod.natCast_zmod_val : (a.val : ZMod n) = a` [NeZero n] を確認。代表元 cast は `simp` だけで通る。
- 失敗: `simp [mulPerm, MulAction.toPerm, Units.smul_def]` は maxRecDepth で失敗（simp のループ）。

## 探査 3 (/tmp/zol-explore3.lean, 7秒)
- mulPerm の適用形は2通りとも成功: (a) `rw [show mulPerm u x = u • x from rfl, Units.smul_def, smul_eq_mul]`、(b) `simp only [mulPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]`。(b) を採用。
- ソース確認（追加）: `IsCycle` は `∃ x, f x ≠ x ∧ ∀ ⦃y⦄, f y ≠ y → SameCycle f x y`、`IsCycle.sign : sign f = -(-1) ^ #f.support`、`orderOf_eq_card_of_forall_mem_zpowers`、`zpow_mod_orderOf`、`Units.val_pow_eq_pow_val`（rfl 補題）、`Units.ne_zero`、`ZMod.pow_div_two_eq_neg_one_or_one`、`legendreSym.eq_pow`、`legendreSym.eq_one_or_neg_one` が存在。`LegendreSymbol.Basic` の import は `QuadraticChar.Basic` のみで、GaussSum / QuadraticReciprocity を推移的に含まない（grep で確認）。

## 本体 (Zolotarev.lean) — 完了

本体のコンパイル反復は 4 回（成功した最終ランを除く失敗 3 回）:

- 反復1（18秒、エラー4件）: (i) `Finset.card_sdiff` が引数なし版（∩ 形式）に変わっていた。(ii) `Odd.sub_odd odd_one` は多型の `odd_one` の型が決まらず型不一致。(iii) `ZMod.pow_div_two_eq_neg_one_or_one` はこの節では `p` が明示引数。(iv) `orderOf_pos` の引数名は `α` でなく `x`（位置引数で解決）。
- 反復2（9秒、エラー1件）: `Odd.sub_odd` の型注釈付きでも不一致が残り、`Even (p-1)` を `⟨k, by omega⟩`（Odd の定義を展開）で証明する形に変更する布石。
- 反復3（9秒、エラー2件）: `have hev : Even (p - 1) := by omega` が失敗。omega は文脈の `hsupp : #support = p - 1` を原子として取り込み、目標の偶数性を導けなかった（反例表示は #support に関するもの）。一方で後続の `rw [..., hev.neg_one_pow]` が目標を閉じており、`simp` が "No goals" になった。
- 反復4（10秒）: `hev` を `obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩` に変更し、rw 後の `simp` を削除して成功。公理は標準3つのみ。

最終ラン（検証ログ用、8秒）: 終了コード 0、エラーなし。残るのは `haveI` に対するスタイル linter の警告 1 件のみ（実害なし、そのまま採用）。

## 最終結果

- ファイル: `Zolotarev.lean`、187 行、7,925 文字。
- 主定理 `zolotarev`: 奇素数 p（`[Fact p.Prime]`、追加仮定 `p ≠ 2`）と `u : (ZMod p)ˣ` に対し
  `((Equiv.Perm.sign (mulPerm u) : ℤˣ) : ℤ) = legendreSym p (((u : ZMod p).val : ℤ))`。
  ここで `mulPerm := MulAction.toPermHom (ZMod p)ˣ (ZMod p)`、`((u : ZMod p).val : ℤ)` は代表元。
- 古典形 `zolotarev_int`: `(a : ZMod p) ≠ 0` なる `a : ℤ` に対し
  `((Equiv.Perm.sign (mulPerm (Units.mk0 (a : ZMod p) ha0)) : ℤˣ) : ℤ) = legendreSym p a`。
  適用形 `mulPerm_mk0_apply`（置換の作用が `x ↦ (a : ZMod p) * x` であること）も証明済み。
- `#print axioms`: `zolotarev`、`zolotarev_int` ともに `[propext, Classical.choice, Quot.sound]` のみ。sorryAx なし。ファイル内に sorry / admit の出現なし（grep 確認）。
- import は許可された3モジュールのみ。推移的にも QuadraticReciprocity / JacobiSymbol / GaussSum 系は含まれない。
- 検証ログ: `zolotarev-verify.log`。
- 手順3（生成元の置換がサイクルであること）は IsCycle の定義（基点 1 での SameCycle）に直接帰着して突破した。support の濃度は `univ \ {0}` との集合としての一致経由で p - 1。
