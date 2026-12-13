# Zolotarev 経由の相互法則（後段）作業ログ

## 証明配置（文献で確定）

出典:
- Brunyate–Clark, "Extending the Zolotarev–Frobenius approach to quadratic reciprocity", §0.1, §2.5 (Second Zolotarev Lemma, Theorem 2.8), §2.6 (Zolotarev Reciprocity, Theorem 2.9), §3.1. https://plclark.github.io/PeteLClark/Research/Brunyate-Clark_final.pdf
- Baker, "Zolotarev's Magical Proof of Quadratic Reciprocity"（カード配置による同じ Z の記述と転倒数計算）, arXiv html: https://arxiv.org/html/2603.00278
- Wikipedia, "Zolotarev's lemma"（First Lemma の内容確認）. https://en.wikipedia.org/wiki/Zolotarev%27s_lemma

配置（R = ℤ、素数は p, q、BC の記号では a = p, b = q）:

1. π = CRT 同型 `ZMod (p*q) ≃+* ZMod p × ZMod q`。剰余代表は標準代表 {0,...,p-1}, {0,...,q-1}（Lean では `.val`）。
   各 m mod pq は m ≡ q*x + y (mod pq), x ∈ [0,p), y ∈ [0,q) と一意に書ける。
2. 直積上の置換 α, β を
   - α(u, v) = (q*u + c(v), v), ただし c(v) = ((v.val : ℕ) : ZMod p)（代表を移す写像）
   - β(u, v) = (u, p*v + c'(u)), ただし c'(u) = ((u.val : ℕ) : ZMod q)
   と定める（BC の α, β を ZMod の言葉で書いたもの。代表の cast が ZMod 内の演算に帰着する）。
   A = π⁻¹ ∘ α ∘ π, B = π⁻¹ ∘ β ∘ π を ZMod (p*q) の置換とし、Z = B ∘ A⁻¹ と置く。
3. sign(A) の計算（BC Theorem 2.8 の証明）: α = α₂ ∘ α₁ と分解する。
   - α₁(u, v) = (q*u, v): 第1成分への q 倍写像（Zolotarev 本体 mulPerm）の q 本のコピー。
     sign(α₁) = sign(mulPerm q)^(q) = (q/p)^q = (q/p)（q は奇数）。prodCongrLeft の符号公式を使う。
   - α₂(u, v) = (u + c(v), v): 第1成分への平行移動の族。平行移動 t ↦ x + t (x ∈ ZMod p) は
     p 乗すると恒等写像（p*t = 0）なので符号は 1（符号は ±1 で、奇数 p 乗して 1 なら自明）。
     よって sign(α₂) = 1。
   したがって sign(α) = (q/p)（Zolotarev 本体 zolotarev_int 経由）。同様に sign(β) = (p/q)。
4. よって sign(Z) = sign(B) * sign(A)⁻¹ = (p/q) * (q/p)（値は ±1 なので逆元は自分自身）。
5. (-1)^((p-1)(q-1)/4) は Z の明示式から出る: Z(q*x + y) = x + p*y（BC §2.5 末尾の公式。
   x ∈ [0,p), y ∈ [0,q)）。ZMod (p*q) の元 m について x = m.val / q, y = m.val % q と書けば
   (Z m).val = x + p*y。これを Fin (p*q) 上の置換とみて転倒数を数える:
   m = qx + y < m' = qx' + y' かつ Z(m) > Z(m') となるのは x < x' かつ y' < y の場合に限る
   （場合分けは BC §3.1）。転倒数は C(p,2) * C(q,2) = (p(p-1)/2)(q(q-1)/2)。
   p, q が奇数なので、この指数のパリティは (p/2)*(q/2)（Lean の自然数除算）のパリティと一致する。
   よって sign(Z) = (-1)^(p/2 * (q/2))。
6. 4 と 5 を合わせると legendreSym q p * legendreSym p q = (-1)^(p/2 * (q/2))。これが目標命題。

Lean 化の要点:
- A, B 自体は `Equiv.permCongr` で定義し、符号は `sign_permCongr` で α, β に移す。
- Z の明示式 (手順5) は、e = chineseRemainder による座標計算で示す:
  e(Z m) の第1成分は q⁻¹(u - c v) = x、第2成分は p*v + c'(x の代表) で、(x + p*y) の cast と一致する。
- 転倒数による符号計算には Mathlib の signAux の特徴付けを使う（実装時に Sign.lean で確認）。

## 反復記録

- 反復 0: 文献確認と配置確定（本ログ冒頭）。出典は上記。
- 反復 1: Stage A（α/β の定義と分解）。Zolotarev.lean の内容を連結したファイルに、
  α = alpha₂ * alpha₁（alpha₁ = prodCongrLeft の mulPerm、alpha₂ = prodCongrLeft の
  addRight シアー）、β = beta₂ * beta₁ を追加し、明示形 alphaE/betaE（逆写像を直接与えた
  Equiv）との一致を証明。コンパイル成功まで 3 回の修正（right_inv の書き換え順序、
  Units.mk0 の値の補題 uq_val/up_val、ext の成分別処理）。
- 反復 2: Stage B（符号計算）。平行移動の符号 sign_addRight（r 次冪 = 恒等と符号 ±1 から
  導出）、sign_alpha₁/sign_beta₁（sign_prodCongrLeft/Right + Zolotarev 本体
  zolotarev_int）、sign_alpha/sign_beta を追加。途中で、暗黙引数 {p q} を持つ定数
  alpha₂/beta₂ を単独で使うと section 変数に結びつかず型クラス合成が詰まる問題を特定し、
  名前付き引数 (p := p) (q := q) で固定して解決。
- 反復 3: Stage C（CRT 側）。crtE = ZMod.chineseRemainder、Aperm/Bperm/Zperm を
  permCongr で定義。sign_Zperm（符号の積 = Legendre 記号の積）と Zperm_val
  （Z(qx + y) = x + py の val 公式）を証明。修正: Equiv.Perm.inv_def 経由の逆元の処理、
  Units.val_inv_eq_inv_val が DivisionMonoid 前提で ℤ に使えないため
  inv_eq_iff_mul_eq_one 経由に変更、Nat.div_add_mod の現在の形（q * (m/q) + m%q）に追随。
- 反復 4: Stage D 前半（Fin への移行）。finEquiv の代わりに val で明示した同値
  zmodFinEquiv を作り Zfin を定義、Zfin_val を証明。finProdFinEquiv の val 公式
  fpf_val は simp の正規形に合わせて (y + q*x) の形で確定し、fpf_div/fpf_mod は
  Nat.add_mul_div_left / Nat.add_mul_mod_self_left で処理（omega は変数除算の
  原子不一致で不可）。
- 反復 5: Stage D 後半（基数と gridFactor 評価）。hinner（∑_{y'<y} 1 = y.val、
  Fin.card_Iio 経由）、card_filter_snd_lt / card_filter_fst_lt（= n(n-1)/2）、
  gridFactor_eq_one_of_le（x' ≤ x で因子 1）、gridFactor_eq_of_lt（x < x' で因子は
  y' < y のときに限り -1）、H_eq_of_le / H_eq_of_lt を証明。
- 反復 6: Stage D 主計算 sign_Zfin_eq と Stage E（parity_exp、qr_zolotarev）。
  転倒数の数え上げには signAux を直接使わず、Mathlib の
  Equiv.Perm.sign_eq_prod_prod_Ioi（signAux 経由で証明されている公式）を採用した
  （冒頭メモの「signAux の特徴付け」はこの形で実現）。積の付け替えでは
  ← Fintype.prod_prod_type の高階単一化が失敗するため Finset.prod_product' 経由に変更し、
  gridSwap の付け替えは項モードの have + Equiv.prod_comp で処理。最終パリティの
  書き換えは conv_lhs で対象を固定。
- 反復 7（最終検証）: ファイル全体のコンパイル成功（exit 0、エラー・sorry なし）。
  #print axioms qr_zolotarev = [propext, Classical.choice, Quot.sound]（標準3公理のみ）。

## 最終測定

- 成果ファイル: ZolotarevQR.lean、792 行、34,225 文字。
- 検証ログ: zolotarev-qr-verify.log（lake env lean の全出力、exit 0）。
- 目標定理 qr_zolotarev: 異なる奇素数 p, q に対し
  legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))。
  qr_eisenstein と同一の文を Zolotarev 経路のみで証明（禁止モジュール・補題は不使用）。
