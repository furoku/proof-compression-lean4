import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Zolotarev's lemma

For an odd prime `p` and a unit `u` of `ZMod p`, the sign of the permutation
of `ZMod p` given by multiplication by `u` equals the Legendre symbol of `u`.

This file imports only basic modules: `legendreSym` is taken from
`Mathlib.NumberTheory.LegendreSymbol.Basic` (via `GaussEisensteinLemmas`),
the sign of a permutation from `Mathlib.GroupTheory.Perm.Cycle.Basic`, and
the cyclicity of `(ZMod p)ˣ` from `Mathlib.RingTheory.ZMod.UnitsCyclic`.
In particular, `QuadraticReciprocity` and `JacobiSymbol` are *not* imported,
and no Gauss sum modules are used.
-/

open Equiv Finset

variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by a unit `u`, as a permutation of `ZMod p`. -/
noncomputable def mulPerm : (ZMod p)ˣ →* Equiv.Perm (ZMod p) :=
  MulAction.toPermHom (ZMod p)ˣ (ZMod p)

theorem mulPerm_apply (u : (ZMod p)ˣ) (x : ZMod p) :
    mulPerm u x = (u : ZMod p) * x := by
  simp only [mulPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply, Units.smul_def,
    smul_eq_mul]

/-- Casting the chosen representative `v.val` of `v : ZMod p` back into
`ZMod p` returns `v`. -/
theorem cast_rep (v : ZMod p) : (((v.val : ℤ)) : ZMod p) = v := by simp

/-- The Legendre symbol only depends on the residue class of its argument. -/
theorem legendreSym_congr {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

theorem legendreSym_pow (a : ℤ) (k : ℕ) :
    legendreSym p (a ^ k) = (legendreSym p a) ^ k := by
  induction k with
  | zero => simp [legendreSym]
  | succ k ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]

/-- **Zolotarev's lemma.** For an odd prime `p` and `u : (ZMod p)ˣ`, the sign
of the permutation of `ZMod p` induced by multiplication by `u`, viewed as an
integer, equals the Legendre symbol of (the chosen representative of) `u`. -/
theorem zolotarev (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    ((Equiv.Perm.sign (mulPerm u) : ℤˣ) : ℤ) =
      legendreSym p (((u : ZMod p).val : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have h2le := hp.two_le
    omega
  have hne : NeZero p := ⟨hp.pos.ne'⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  -- The order of the generator `g` is `p - 1`.
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have hg1' : (g : ZMod p) ≠ 1 := by
    intro h
    exact hg1 (Units.ext (by simpa using h))
  -- The permutation induced by `g` is a single cycle of length `p - 1`.
  have hcycle : (mulPerm g).IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · rw [mulPerm_apply, mul_one]
      exact hg1'
    · intro y hy
      have hy0 : y ≠ 0 := by
        intro hy0
        apply hy
        rw [hy0, mulPerm_apply, mul_zero]
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy0))
      refine ⟨i, ?_⟩
      rw [(map_zpow mulPerm g i).symm, mulPerm_apply, mul_one, hi]
      rfl
  have hsupp : (mulPerm g).support.card = p - 1 := by
    have hset : (mulPerm g).support = Finset.univ \ {0} := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro h hx0
        apply h
        rw [hx0, mulPerm_apply, mul_zero]
      · intro hx0
        rw [mulPerm_apply]
        intro h
        have h2 : (g : ZMod p) * x = 1 * x := by rw [h, one_mul]
        have h3 : (g : ZMod p) = 1 := mul_right_cancel₀ hx0 h2
        exact hg1' h3
    rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_singleton]
  -- Hence its sign is `-1`.
  have hsign : Equiv.Perm.sign (mulPerm g) = -1 := by
    have hev : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    rw [hcycle.sign, hsupp, hev.neg_one_pow]
  -- The Legendre symbol of the generator is also `-1`.
  have hleg : legendreSym p (((g : ZMod p).val : ℤ)) = -1 := by
    have ha0 : ((((g : ZMod p).val : ℤ)) : ZMod p) ≠ 0 := by
      rw [cast_rep]
      exact Units.ne_zero g
    have hpow : (legendreSym p (((g : ZMod p).val : ℤ)) : ZMod p) = -1 := by
      rw [legendreSym.eq_pow, cast_rep]
      rcases ZMod.pow_div_two_eq_neg_one_or_one p (show (g : ZMod p) ≠ 0 from
        Units.ne_zero g) with h | h
      · exfalso
        have hval : ((g ^ (p / 2) : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [Units.val_pow_eq_pow_val]
          exact h
        have hgu : g ^ (p / 2) = 1 := Units.ext (by simpa using hval)
        have hdvd : orderOf g ∣ p / 2 := orderOf_dvd_iff_pow_eq_one.mpr hgu
        rw [hord] at hdvd
        have hpos : 0 < p / 2 := by omega
        have hlt : p / 2 < p - 1 := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
      · exact h
    rcases legendreSym.eq_one_or_neg_one p ha0 with h | h
    · exfalso
      have hcast : ((-1 : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
        have h1 := congrArg (fun z : ℤ => (z : ZMod p)) h
        rw [hpow] at h1
        have h2 : ((-1 : ℤ) : ZMod p) = (-1 : ZMod p) := by norm_cast
        rw [h2]
        exact h1
      rw [ZMod.intCast_eq_intCast_iff] at hcast
      have hdvd2 : (p : ℤ) ∣ 2 := by
        have h2 := (Int.modEq_iff_dvd).mp hcast
        rw [show (1 : ℤ) - -1 = 2 by norm_num] at h2
        exact h2
      have hdvdN : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd2
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvdN with h12 | h12
      · exact hp.ne_one h12
      · exact hp2 h12
    · exact h
  -- A general unit is a power of `g`; conclude by multiplicativity on both sides.
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hmod : g ^ (n % (orderOf g : ℤ)) = u := by rw [zpow_mod_orderOf, hn]
  set k : ℕ := (n % (orderOf g : ℤ)).toNat with hk
  have hkn : ((k : ℤ)) = n % (orderOf g : ℤ) := by
    rw [hk, Int.toNat_of_nonneg]
    exact Int.emod_nonneg n (by exact_mod_cast (orderOf_pos g).ne')
  have hku : g ^ k = u := by
    rw [← zpow_natCast, hkn]
    exact hmod
  have hsign_u : Equiv.Perm.sign (mulPerm u) = (-1 : ℤˣ) ^ k := by
    rw [← hku, map_pow, map_pow, hsign]
  have hleg_u : legendreSym p (((u : ZMod p).val : ℤ)) = (-1 : ℤ) ^ k := by
    have hcast : ((((u : ZMod p).val : ℤ)) : ZMod p) =
        (((((g : ZMod p).val : ℤ)) ^ k : ℤ) : ZMod p) := by
      rw [cast_rep, ← hku, Units.val_pow_eq_pow_val, Int.cast_pow, cast_rep]
    rw [legendreSym_congr hcast, legendreSym_pow, hleg]
  calc ((Equiv.Perm.sign (mulPerm u) : ℤˣ) : ℤ)
      = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := by rw [hsign_u]
    _ = (-1 : ℤ) ^ k := by simp [Units.val_pow_eq_pow_val]
    _ = legendreSym p (((u : ZMod p).val : ℤ)) := hleg_u.symm

/-- The permutation in the classical statement: multiplication by `a`. -/
theorem mulPerm_mk0_apply {a : ℤ} (ha0 : (a : ZMod p) ≠ 0) (x : ZMod p) :
    mulPerm (Units.mk0 (a : ZMod p) ha0) x = (a : ZMod p) * x := by
  rw [mulPerm_apply]
  rfl

/-- **Zolotarev's lemma, classical form.** For an odd prime `p` and an integer
`a` prime to `p`, the sign of the permutation `x ↦ a * x` of `ZMod p`, viewed
as an integer, equals the Legendre symbol of `a` mod `p`. -/
theorem zolotarev_int (hp2 : p ≠ 2) {a : ℤ} (ha0 : (a : ZMod p) ≠ 0) :
    ((Equiv.Perm.sign (mulPerm (Units.mk0 (a : ZMod p) ha0)) : ℤˣ) : ℤ) =
      legendreSym p a := by
  rw [zolotarev hp2 (Units.mk0 (a : ZMod p) ha0)]
  apply legendreSym_congr
  rw [cast_rep]
  rfl

/-! ## Part 2: Quadratic reciprocity via Zolotarev's lemma

Configuration: Brunyate–Clark, *Extending the Zolotarev–Frobenius approach
to quadratic reciprocity*, §§2.5–2.6, 3.1. With `π` the CRT isomorphism
`ZMod (p*q) ≃ ZMod p × ZMod q`, the permutations `α, β` of the product
(below) have signs `(q/p)` and `(p/q)`: each is a fiberwise multiplication
permutation (First Zolotarev Lemma) composed with a shear, and the shears
are even. The sign of `Z = B ∘ A⁻¹` (where `A = π⁻¹ α π`, `B = π⁻¹ β π`)
is then computed from the explicit formula `Z(qx + y) = x + py` by
counting inversions: there are `C(p,2) * C(q,2)` of them.
-/

variable {q : ℕ} [Fact q.Prime]

/-- The unit of `ZMod p` given by `q`. -/
noncomputable def uq (hpq : p ≠ q) : (ZMod p)ˣ :=
  Units.mk0 (q : ZMod p) (ZMod.prime_ne_zero p q hpq)

/-- The unit of `ZMod q` given by `p`. -/
noncomputable def up (hpq : p ≠ q) : (ZMod q)ˣ :=
  Units.mk0 (p : ZMod q) (ZMod.prime_ne_zero q p hpq.symm)

theorem uq_val (hpq : p ≠ q) : ((uq hpq : (ZMod p)ˣ) : ZMod p) = (q : ZMod p) := rfl

theorem up_val (hpq : p ≠ q) : ((up hpq : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) := rfl

/-- The "same representative" map `ZMod q → ZMod p`, via `val`. -/
def repCastP : ZMod q → ZMod p := fun v => ((v.val : ℕ) : ZMod p)

/-- The "same representative" map `ZMod p → ZMod q`, via `val`. -/
def repCastQ : ZMod p → ZMod q := fun u => ((u.val : ℕ) : ZMod q)

/-- Fiberwise multiplication by `q` on the first component. -/
noncomputable def alpha₁ (hpq : p ≠ q) : Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrLeft (fun _ : ZMod q => mulPerm (uq hpq))

/-- The shear on the first component: `(u, v) ↦ (u + repCastP v, v)`. -/
noncomputable def alpha₂ : Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrLeft (fun v : ZMod q => Equiv.addRight (repCastP v))

/-- The permutation `α` of Brunyate–Clark §2.5, in explicit form:
`(u, v) ↦ (q * u + repCastP v, v)`. -/
noncomputable def alphaE (hpq : p ≠ q) : Perm (ZMod p × ZMod q) where
  toFun z := ((q : ZMod p) * z.1 + repCastP z.2, z.2)
  invFun z := ((q : ZMod p)⁻¹ * (z.1 - repCastP z.2), z.2)
  left_inv z := by
    simp only [Prod.mk.injEq, true_and]
    rw [add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ (ZMod.prime_ne_zero p q hpq), one_mul]
  right_inv z := by
    simp only [Prod.mk.injEq, true_and]
    have h : (q : ZMod p) * ((q : ZMod p)⁻¹ * (z.1 - repCastP z.2)) =
        z.1 - repCastP z.2 := by
      rw [← mul_assoc, mul_inv_cancel₀ (ZMod.prime_ne_zero p q hpq), one_mul]
    rw [h, sub_add_cancel]

theorem alphaE_apply (hpq : p ≠ q) (z : ZMod p × ZMod q) :
    alphaE hpq z = ((q : ZMod p) * z.1 + repCastP z.2, z.2) := rfl

theorem alphaE_symm_apply (hpq : p ≠ q) (z : ZMod p × ZMod q) :
    (alphaE hpq).symm z = ((q : ZMod p)⁻¹ * (z.1 - repCastP z.2), z.2) := rfl

theorem alphaE_eq (hpq : p ≠ q) : alphaE hpq = alpha₂ * alpha₁ hpq := by
  have h1 : ∀ z : ZMod p × ZMod q, alpha₁ hpq z = ((q : ZMod p) * z.1, z.2) := by
    rintro ⟨u, v⟩
    simp [alpha₁, Equiv.prodCongrLeft_apply, mulPerm_apply, uq_val]
  have h2 : ∀ z : ZMod p × ZMod q, alpha₂ z = (z.1 + repCastP z.2, z.2) := by
    rintro ⟨u, v⟩
    simp [alpha₂, Equiv.prodCongrLeft_apply, Equiv.coe_addRight]
  ext ⟨u, v⟩
  · simp [Equiv.Perm.mul_apply, h1, h2, alphaE_apply]
  · simp [Equiv.Perm.mul_apply, h1, h2, alphaE_apply]

/-- Fiberwise multiplication by `p` on the second component. -/
noncomputable def beta₁ (hpq : p ≠ q) : Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrRight (fun _ : ZMod p => mulPerm (up hpq))

/-- The shear on the second component: `(u, v) ↦ (u, v + repCastQ u)`. -/
noncomputable def beta₂ : Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrRight (fun u : ZMod p => Equiv.addRight (repCastQ u))

/-- The permutation `β` of Brunyate–Clark §2.5, in explicit form:
`(u, v) ↦ (u, p * v + repCastQ u)`. -/
noncomputable def betaE (hpq : p ≠ q) : Perm (ZMod p × ZMod q) where
  toFun z := (z.1, (p : ZMod q) * z.2 + repCastQ z.1)
  invFun z := (z.1, (p : ZMod q)⁻¹ * (z.2 - repCastQ z.1))
  left_inv z := by
    simp only [Prod.mk.injEq, true_and]
    rw [add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ (ZMod.prime_ne_zero q p hpq.symm), one_mul]
  right_inv z := by
    simp only [Prod.mk.injEq, true_and]
    have h : (p : ZMod q) * ((p : ZMod q)⁻¹ * (z.2 - repCastQ z.1)) =
        z.2 - repCastQ z.1 := by
      rw [← mul_assoc, mul_inv_cancel₀ (ZMod.prime_ne_zero q p hpq.symm), one_mul]
    rw [h, sub_add_cancel]

theorem betaE_apply (hpq : p ≠ q) (z : ZMod p × ZMod q) :
    betaE hpq z = (z.1, (p : ZMod q) * z.2 + repCastQ z.1) := rfl

theorem betaE_symm_apply (hpq : p ≠ q) (z : ZMod p × ZMod q) :
    (betaE hpq).symm z = (z.1, (p : ZMod q)⁻¹ * (z.2 - repCastQ z.1)) := rfl

theorem betaE_eq (hpq : p ≠ q) : betaE hpq = beta₂ * beta₁ hpq := by
  have h1 : ∀ z : ZMod p × ZMod q, beta₁ hpq z = (z.1, (p : ZMod q) * z.2) := by
    rintro ⟨u, v⟩
    simp [beta₁, Equiv.prodCongrRight_apply, mulPerm_apply, up_val]
  have h2 : ∀ z : ZMod p × ZMod q, beta₂ z = (z.1, z.2 + repCastQ z.1) := by
    rintro ⟨u, v⟩
    simp [beta₂, Equiv.prodCongrRight_apply, Equiv.coe_addRight]
  ext ⟨u, v⟩
  · simp [Equiv.Perm.mul_apply, h1, h2, betaE_apply]
  · simp [Equiv.Perm.mul_apply, h1, h2, betaE_apply, add_comm]

/-- A translation of `ZMod r` (`r` an odd prime) is an even permutation:
its `r`-th power is the identity, and its sign is `±1`. -/
theorem sign_addRight {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (t : ZMod r) :
    Equiv.Perm.sign (Equiv.addRight t) = 1 := by
  have hodd : Odd r := (Fact.out : r.Prime).odd_of_ne_two hr2
  have hiter : ∀ n : ℕ, ∀ x : ZMod r, ((Equiv.addRight t) ^ n) x = x + n • t := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      simp only [pow_succ, Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]
      rw [succ_nsmul, add_assoc, add_comm t (n • t)]
  have hpow : (Equiv.addRight t) ^ r = 1 := by
    ext x
    simp [hiter, nsmul_eq_mul, ZMod.natCast_self]
  have hsign : (Equiv.Perm.sign (Equiv.addRight t)) ^ r = 1 := by
    rw [← map_pow, hpow, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight t)) with h | h
  · exact h
  · rw [h] at hsign
    obtain ⟨k, hk⟩ := hodd
    have h2 : (-1 : ℤˣ) ^ 2 = 1 := by
      rw [sq, ← Units.val_inj]
      simp [Units.val_mul, Units.val_neg, Units.val_one]
    have h3 : (-1 : ℤˣ) ^ r = -1 := by
      rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
    rw [h3] at hsign
    have hne : (-1 : ℤˣ) ≠ 1 := by
      rw [Ne, Units.ext_iff]
      simp
    exact absurd hsign hne

theorem sign_alpha₁ (hpq : p ≠ q) :
    Equiv.Perm.sign (alpha₁ hpq) = (Equiv.Perm.sign (mulPerm (uq hpq))) ^ q := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  rw [alpha₁, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ,
    ZMod.card q]

theorem sign_alpha₂ (hp2 : p ≠ 2) :
    Equiv.Perm.sign (alpha₂ (p := p) (q := q)) = 1 := by
  rw [alpha₂, Equiv.Perm.sign_prodCongrLeft]
  exact Finset.prod_eq_one (fun v _ => sign_addRight hp2 (repCastP v))

theorem sign_beta₁ (hpq : p ≠ q) :
    Equiv.Perm.sign (beta₁ hpq) = (Equiv.Perm.sign (mulPerm (up hpq))) ^ p := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  rw [beta₁, Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ,
    ZMod.card p]

theorem sign_beta₂ (hq2 : q ≠ 2) :
    Equiv.Perm.sign (beta₂ (p := p) (q := q)) = 1 := by
  rw [beta₂, Equiv.Perm.sign_prodCongrRight]
  exact Finset.prod_eq_one (fun u _ => sign_addRight hq2 (repCastQ u))

/-- The sign of `α`, cast to `ℤ`, is the Legendre symbol `(q/p)`. -/
theorem sign_alpha (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((Equiv.Perm.sign (alphaE hpq) : ℤˣ) : ℤ) = legendreSym p ((q : ℕ) : ℤ) := by
  have hqodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  have ha0 : (((q : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    have h := ZMod.prime_ne_zero p q hpq
    exact_mod_cast h
  have hmk : Units.mk0 (((q : ℕ) : ℤ) : ZMod p) ha0 = uq hpq := by
    apply Units.ext
    simp [uq, Int.cast_natCast]
  have hz : ((Equiv.Perm.sign (mulPerm (uq hpq)) : ℤˣ) : ℤ) =
      legendreSym p ((q : ℕ) : ℤ) := by
    rw [← hmk]
    exact zolotarev_int hp2 ha0
  rw [alphaE_eq, map_mul, sign_alpha₂ hp2, one_mul, sign_alpha₁,
    Units.val_pow_eq_pow_val, hz]
  rcases legendreSym.eq_one_or_neg_one p ha0 with h | h
  · rw [h, one_pow]
  · rw [h, hqodd.neg_one_pow]

/-- The sign of `β`, cast to `ℤ`, is the Legendre symbol `(p/q)`. -/
theorem sign_beta (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((Equiv.Perm.sign (betaE hpq) : ℤˣ) : ℤ) = legendreSym q ((p : ℕ) : ℤ) := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have ha0 : (((p : ℕ) : ℤ) : ZMod q) ≠ 0 := by
    have h := ZMod.prime_ne_zero q p hpq.symm
    exact_mod_cast h
  have hmk : Units.mk0 (((p : ℕ) : ℤ) : ZMod q) ha0 = up hpq := by
    apply Units.ext
    simp [up, Int.cast_natCast]
  have hz : ((Equiv.Perm.sign (mulPerm (up hpq)) : ℤˣ) : ℤ) =
      legendreSym q ((p : ℕ) : ℤ) := by
    rw [← hmk]
    exact zolotarev_int hq2 ha0
  rw [betaE_eq, map_mul, sign_beta₂ hq2, one_mul, sign_beta₁,
    Units.val_pow_eq_pow_val, hz]
  rcases legendreSym.eq_one_or_neg_one q ha0 with h | h
  · rw [h, one_pow]
  · rw [h, hpodd.neg_one_pow]

theorem qr_coprime (hpq : p ≠ q) : Nat.Coprime p q :=
  (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq

/-- The CRT isomorphism `ZMod (p * q) ≃+* ZMod p × ZMod q`. -/
noncomputable def crtE (hpq : p ≠ q) : ZMod (p * q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder (qr_coprime hpq)

theorem crtE_apply (hpq : p ≠ q) (m : ZMod (p * q)) :
    crtE hpq m = (((m.val : ℕ) : ZMod p), ((m.val : ℕ) : ZMod q)) := by
  haveI : NeZero (p * q) :=
    ⟨(Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos).ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val m]
  ext <;> simp [crtE, ZMod.chineseRemainder]

/-- `A = π⁻¹ α π` in Brunyate–Clark's notation. -/
noncomputable def Aperm (hpq : p ≠ q) : Perm (ZMod (p * q)) :=
  Equiv.permCongr (crtE hpq).symm.toEquiv (alphaE hpq)

/-- `B = π⁻¹ β π` in Brunyate–Clark's notation. -/
noncomputable def Bperm (hpq : p ≠ q) : Perm (ZMod (p * q)) :=
  Equiv.permCongr (crtE hpq).symm.toEquiv (betaE hpq)

/-- `Z = B ∘ A⁻¹`, whose sign is computed by inversion counting. -/
noncomputable def Zperm (hpq : p ≠ q) : Perm (ZMod (p * q)) :=
  Bperm hpq * (Aperm hpq)⁻¹

theorem Aperm_crt (hpq : p ≠ q) (m : ZMod (p * q)) :
    crtE hpq (Aperm hpq m) = alphaE hpq (crtE hpq m) := by
  have h : Aperm hpq m = (crtE hpq).symm (alphaE hpq (crtE hpq m)) := rfl
  rw [h, RingEquiv.apply_symm_apply]

theorem Bperm_crt (hpq : p ≠ q) (m : ZMod (p * q)) :
    crtE hpq (Bperm hpq m) = betaE hpq (crtE hpq m) := by
  have h : Bperm hpq m = (crtE hpq).symm (betaE hpq (crtE hpq m)) := rfl
  rw [h, RingEquiv.apply_symm_apply]

theorem Aperm_inv_crt (hpq : p ≠ q) (m : ZMod (p * q)) :
    crtE hpq ((Aperm hpq)⁻¹ m) = (alphaE hpq).symm (crtE hpq m) := by
  have h := Aperm_crt hpq ((Aperm hpq)⁻¹ m)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  rw [Equiv.Perm.inv_def, h]
  exact (Equiv.symm_apply_apply (alphaE hpq) _).symm

theorem Zperm_crt (hpq : p ≠ q) (m : ZMod (p * q)) :
    crtE hpq (Zperm hpq m) = betaE hpq ((alphaE hpq).symm (crtE hpq m)) := by
  rw [Zperm, Equiv.Perm.mul_apply, Bperm_crt, Aperm_inv_crt]

/-- The sign of `Z`, cast to `ℤ`, is the product of the two Legendre symbols. -/
theorem sign_Zperm (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((Equiv.Perm.sign (Zperm hpq) : ℤˣ) : ℤ) =
      legendreSym q ((p : ℕ) : ℤ) * legendreSym p ((q : ℕ) : ℤ) := by
  have hsA : Equiv.Perm.sign (Aperm hpq) = Equiv.Perm.sign (alphaE hpq) :=
    Equiv.Perm.sign_permCongr _ _
  have hsB : Equiv.Perm.sign (Bperm hpq) = Equiv.Perm.sign (betaE hpq) :=
    Equiv.Perm.sign_permCongr _ _
  have hα := sign_alpha hp2 hq2 hpq
  have hβ := sign_beta hp2 hq2 hpq
  have ha0 : (((q : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    have h := ZMod.prime_ne_zero p q hpq
    exact_mod_cast h
  have hsq : (Equiv.Perm.sign (alphaE hpq))⁻¹ = Equiv.Perm.sign (alphaE hpq) := by
    rw [inv_eq_iff_mul_eq_one]
    apply Units.ext
    rw [Units.val_mul, hα]
    rcases legendreSym.eq_one_or_neg_one p ha0 with h | h <;> rw [h] <;> norm_num
  have hsign : Equiv.Perm.sign (Zperm hpq) =
      Equiv.Perm.sign (betaE hpq) * Equiv.Perm.sign (alphaE hpq) := by
    rw [Zperm, map_mul, hsB, map_inv, hsA, hsq]
  rw [hsign, Units.val_mul, hβ, hα]

/-- The explicit formula for `Z`: if `m = qx + y` with `x < p`, `y < q`,
then `Z(m) = x + py` (Brunyate–Clark §3.1). -/
theorem Zperm_val (hpq : p ≠ q) (m : ZMod (p * q)) :
    (Zperm hpq m).val = m.val / q + p * (m.val % q) := by
  haveI : NeZero (p * q) :=
    ⟨(Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos).ne'⟩
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  set x := m.val / q with hx_def
  set y := m.val % q with hy_def
  have hval : m.val = q * x + y := (Nat.div_add_mod m.val q).symm
  have hx_lt : x < p := by
    have h1 : m.val < p * q := ZMod.val_lt m
    have hle : x * q ≤ m.val := Nat.div_mul_le_self _ _
    by_contra hcon
    push_neg at hcon
    have hle2 : p * q ≤ x * q := Nat.mul_le_mul_right q hcon
    omega
  have hy_lt : y < q := Nat.mod_lt _ hqpos
  have hvalP : ((m.val : ℕ) : ZMod p) =
      (q : ZMod p) * ((x : ℕ) : ZMod p) + ((y : ℕ) : ZMod p) := by
    rw [hval]; push_cast; ring
  have hvalQ : ((m.val : ℕ) : ZMod q) = ((y : ℕ) : ZMod q) := by
    rw [hval]
    simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  have hrep : repCastP ((m.val : ℕ) : ZMod q) = ((y : ℕ) : ZMod p) := by
    rw [hvalQ]
    show ((((y : ℕ) : ZMod q).val : ℕ) : ZMod p) = ((y : ℕ) : ZMod p)
    rw [ZMod.val_natCast_of_lt hy_lt]
  have hrepQ : repCastQ ((x : ℕ) : ZMod p) = ((x : ℕ) : ZMod q) := by
    show ((((x : ℕ) : ZMod p).val : ℕ) : ZMod q) = ((x : ℕ) : ZMod q)
    rw [ZMod.val_natCast_of_lt hx_lt]
  have hZ : crtE hpq (Zperm hpq m) =
      (((x + p * y : ℕ) : ZMod p), ((x + p * y : ℕ) : ZMod q)) := by
    rw [Zperm_crt, crtE_apply, alphaE_symm_apply, hrep, hvalP, add_sub_cancel_right,
      ← mul_assoc, inv_mul_cancel₀ (ZMod.prime_ne_zero p q hpq), one_mul, betaE_apply,
      hrepQ, hvalQ]
    refine Prod.ext ?_ ?_
    · push_cast
      rw [ZMod.natCast_self]
      simp
    · push_cast
      rw [add_comm]
  have hlt : x + p * y < p * q := by
    have h2 : x + p * y < p * (y + 1) := by
      rw [Nat.mul_succ]
      omega
    have h3 : p * (y + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
    exact lt_of_lt_of_le h2 h3
  have hZ' : Zperm hpq m = ((x + p * y : ℕ) : ZMod (p * q)) := by
    apply (crtE hpq).toEquiv.injective
    show crtE hpq (Zperm hpq m) = crtE hpq (((x + p * y : ℕ) : ZMod (p * q)))
    rw [hZ, crtE_apply, ZMod.val_natCast_of_lt hlt]
  rw [hZ', ZMod.val_natCast_of_lt hlt]

instance : NeZero (p * q) :=
  ⟨(Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos).ne'⟩

/-- The explicit equivalence `ZMod (p * q) ≃ Fin (p * q)` via `val`. -/
def zmodFinEquiv : ZMod (p * q) ≃ Fin (p * q) where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun k := ((k.val : ℕ) : ZMod (p * q))
  left_inv z := ZMod.natCast_zmod_val z
  right_inv k := by
    ext
    exact ZMod.val_natCast_of_lt k.isLt

/-- The permutation of `Fin (p * q)` corresponding to `Zperm`. -/
noncomputable def Zfin (hpq : p ≠ q) : Perm (Fin (p * q)) :=
  Equiv.permCongr (zmodFinEquiv (p := p) (q := q)) (Zperm hpq)

theorem Zfin_val (hpq : p ≠ q) (k : Fin (p * q)) :
    (Zfin hpq k).val = k.val / q + p * (k.val % q) := by
  have h : (Zfin hpq k).val = (Zperm hpq ((k.val : ℕ) : ZMod (p * q))).val := rfl
  rw [h, Zperm_val, ZMod.val_natCast_of_lt k.isLt]

theorem sign_Zfin (hpq : p ≠ q) :
    Equiv.Perm.sign (Zfin hpq) = Equiv.Perm.sign (Zperm hpq) :=
  Equiv.Perm.sign_permCongr _ _

theorem fpf_val (z : Fin p × Fin q) :
    (finProdFinEquiv z).val = z.2.val + q * z.1.val := by
  obtain ⟨x, y⟩ := z
  simp [finProdFinEquiv]

theorem fpf_div (z : Fin p × Fin q) :
    (finProdFinEquiv z).val / q = z.1.val := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  rw [fpf_val, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt z.2.isLt, zero_add]

theorem fpf_mod (z : Fin p × Fin q) :
    (finProdFinEquiv z).val % q = z.2.val := by
  rw [fpf_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2.isLt]

/-- The factor in the inversion product for `Zfin`, in grid coordinates. -/
def gridFactor (z w : Fin p × Fin q) : ℤˣ :=
  if z.2.val + q * z.1.val < w.2.val + q * w.1.val then
    (if z.1.val + p * z.2.val < w.1.val + p * w.2.val then 1 else -1)
  else 1

theorem factor_eq (hpq : p ≠ q) (z w : Fin p × Fin q) :
    (if finProdFinEquiv z < finProdFinEquiv w then
      (if Zfin hpq (finProdFinEquiv z) < Zfin hpq (finProdFinEquiv w) then
        (1 : ℤˣ) else -1)
    else 1) = gridFactor z w := by
  have h1 : (finProdFinEquiv z < finProdFinEquiv w) ↔
      z.2.val + q * z.1.val < w.2.val + q * w.1.val := by
    rw [Fin.lt_def, fpf_val, fpf_val]
  have h2 : (Zfin hpq (finProdFinEquiv z) < Zfin hpq (finProdFinEquiv w)) ↔
      z.1.val + p * z.2.val < w.1.val + p * w.2.val := by
    rw [Fin.lt_def, Zfin_val, Zfin_val, fpf_div, fpf_mod, fpf_div, fpf_mod]
  unfold gridFactor
  simp only [h1, h2]

theorem hinner (n : ℕ) (y : Fin n) :
    (∑ y' : Fin n, if y' < y then (1 : ℕ) else 0) = y.val := by
  have hfil : Finset.univ.filter (fun y' : Fin n => y' < y) = Finset.Iio y := by
    ext y'
    simp [Finset.mem_Iio]
  rw [← Finset.card_filter, hfil, Fin.card_Iio]

theorem card_filter_snd_lt (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun yy => yy.2 < yy.1)).card
      = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun y _ => hinner n y)]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
  exact Finset.sum_range_id n

theorem card_filter_fst_lt (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun yy => yy.1 < yy.2)).card
      = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y _ => hinner n y)]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
  exact Finset.sum_range_id n

/-- If `x' ≤ x`, the grid factor is `1` for all `y, y'`: either the first
condition fails, or `x = x'` and the two conditions coincide. -/
theorem gridFactor_eq_one_of_le {x x' : Fin p} (h : x' ≤ x) (y y' : Fin q) :
    gridFactor (x, y) (x', y') = 1 := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hy : y.val < q := y.isLt
  have hy' : y'.val < q := y'.isLt
  have hx : x.val < p := x.isLt
  have hx' : x'.val < p := x'.isLt
  have hv : x'.val ≤ x.val := h
  unfold gridFactor
  by_cases hc1 : y.val + q * x.val < y'.val + q * x'.val
  · have hxx : x.val = x'.val := by
      by_contra hne
      have hlt : x'.val < x.val := lt_of_le_of_ne hv (Ne.symm hne)
      have h2 : q * (x'.val + 1) ≤ q * x.val :=
        Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at h2
      omega
    have hyy : y.val < y'.val := by
      rw [hxx] at hc1
      omega
    have hc2 : x.val + p * y.val < x'.val + p * y'.val := by
      have h3 : p * y.val < p * y'.val := (Nat.mul_lt_mul_left hp).mpr hyy
      omega
    rw [if_pos hc1, if_pos hc2]
  · rw [if_neg hc1]

/-- If `x < x'`, the first grid condition always holds, and the second
holds iff `y ≤ y'`; hence the grid factor is `-1` iff `y' < y`. -/
theorem gridFactor_eq_of_lt {x x' : Fin p} (h : x < x') (y y' : Fin q) :
    gridFactor (x, y) (x', y') = (if y'.val < y.val then (-1 : ℤˣ) else 1) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hy : y.val < q := y.isLt
  have hy' : y'.val < q := y'.isLt
  have hx : x.val < p := x.isLt
  have hx' : x'.val < p := x'.isLt
  have hv : x.val < x'.val := h
  have key1 : y.val + q * x.val < y'.val + q * x'.val := by
    have h2 : q * (x.val + 1) ≤ q * x'.val :=
      Nat.mul_le_mul_left q (Nat.succ_le_of_lt hv)
    rw [Nat.mul_succ] at h2
    omega
  have key2 : (x.val + p * y.val < x'.val + p * y'.val) ↔ y.val ≤ y'.val := by
    constructor
    · intro hc2
      by_contra hcon
      push_neg at hcon
      have h3 : p * (y'.val + 1) ≤ p * y.val :=
        Nat.mul_le_mul_left p (Nat.succ_le_of_lt hcon)
      rw [Nat.mul_succ] at h3
      omega
    · intro hyy
      rcases lt_or_eq_of_le hyy with hlt | heq
      · have h3 : p * y.val < p * y'.val := (Nat.mul_lt_mul_left hp).mpr hlt
        omega
      · rw [← heq]
        omega
  unfold gridFactor
  rw [if_pos key1]
  by_cases hyy : y'.val < y.val
  · rw [if_pos hyy, if_neg (fun hc => absurd (key2.mp hc) (by omega : ¬ y.val ≤ y'.val))]
  · rw [if_neg hyy, if_pos (key2.mpr (by omega : y.val ≤ y'.val))]

theorem H_eq_of_le {x x' : Fin p} (h : x' ≤ x) :
    (∏ yy : Fin q × Fin q, gridFactor (x, yy.1) (x', yy.2)) = 1 := by
  apply Finset.prod_eq_one
  intro yy _
  exact gridFactor_eq_one_of_le h yy.1 yy.2

theorem H_eq_of_lt {x x' : Fin p} (h : x < x') :
    (∏ yy : Fin q × Fin q, gridFactor (x, yy.1) (x', yy.2)) =
      (-1 : ℤˣ) ^ (q * (q - 1) / 2) := by
  rw [Finset.prod_congr rfl (g := fun yy : Fin q × Fin q =>
    if yy.2.val < yy.1.val then (-1 : ℤˣ) else 1)
    (fun yy _ => gridFactor_eq_of_lt h yy.1 yy.2)]
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hfil : Finset.univ.filter (fun yy : Fin q × Fin q => yy.2.val < yy.1.val) =
      Finset.univ.filter (fun yy : Fin q × Fin q => yy.2 < yy.1) := by
    apply Finset.filter_congr
    intro yy _
    rw [Fin.lt_def]
  rw [hfil, card_filter_snd_lt]

/-- The coordinate swap `((x, y), (x', y')) ↦ ((x, x'), (y, y'))`. -/
def gridSwap : ((Fin p × Fin q) × (Fin p × Fin q)) ≃
    ((Fin p × Fin p) × (Fin q × Fin q)) where
  toFun zw := ((zw.1.1, zw.2.1), (zw.1.2, zw.2.2))
  invFun uv := ((uv.1.1, uv.2.1), (uv.1.2, uv.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem gridSwap_apply (zw : (Fin p × Fin q) × (Fin p × Fin q)) :
    gridSwap zw = ((zw.1.1, zw.2.1), (zw.1.2, zw.2.2)) := rfl

/-- The sign of `Zfin`, computed by counting inversions of the explicit
formula `Z(qx + y) = x + py`: the inversions are exactly the pairs
`((x, y), (x', y'))` with `x < x'` and `y' < y`, numbering
`C(p, 2) * C(q, 2)` (Brunyate–Clark §3.1). -/
theorem sign_Zfin_eq (hpq : p ≠ q) :
    Equiv.Perm.sign (Zfin hpq) =
      (-1 : ℤˣ) ^ (p * (p - 1) / 2 * (q * (q - 1) / 2)) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have step1 : ∀ i : Fin (p * q),
      (∏ j ∈ Finset.Ioi i, (if Zfin hpq i < Zfin hpq j then (1 : ℤˣ) else -1)) =
        ∏ j, (if i < j then (if Zfin hpq i < Zfin hpq j then (1 : ℤˣ) else -1)
          else 1) := by
    intro i
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [Finset.mem_Ioi]
  rw [Finset.prod_congr rfl (fun i _ => step1 i)]
  have step2 : (∏ i, ∏ j, (if i < j then
        (if Zfin hpq i < Zfin hpq j then (1 : ℤˣ) else -1) else 1)) =
      ∏ ij : Fin (p * q) × Fin (p * q), (if ij.1 < ij.2 then
        (if Zfin hpq ij.1 < Zfin hpq ij.2 then (1 : ℤˣ) else -1) else 1) := by
    rw [← Finset.univ_product_univ]
    exact (Finset.prod_product' Finset.univ Finset.univ _).symm
  rw [step2]
  rw [← Equiv.prod_comp (finProdFinEquiv.prodCongr finProdFinEquiv)]
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, factor_eq hpq]
  have step3 : (∏ zw : (Fin p × Fin q) × (Fin p × Fin q), gridFactor zw.1 zw.2) =
      ∏ uv : (Fin p × Fin p) × (Fin q × Fin q),
        gridFactor (uv.1.1, uv.2.1) (uv.1.2, uv.2.2) := by
    have h : ∀ i : (Fin p × Fin q) × (Fin p × Fin q),
        gridFactor i.1 i.2 =
          (fun uv : (Fin p × Fin p) × (Fin q × Fin q) =>
            gridFactor (uv.1.1, uv.2.1) (uv.1.2, uv.2.2)) (gridSwap i) :=
      fun i => rfl
    rw [Finset.prod_congr rfl (fun i _ => h i)]
    exact Equiv.prod_comp (gridSwap (p := p) (q := q))
      (fun uv : (Fin p × Fin p) × (Fin q × Fin q) =>
        gridFactor (uv.1.1, uv.2.1) (uv.1.2, uv.2.2))
  rw [step3]
  rw [Fintype.prod_prod_type]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun xx : Fin p × Fin p => xx.1 < xx.2)
    (fun xx => ∏ yy : Fin q × Fin q, gridFactor (xx.1, yy.1) (xx.2, yy.2))]
  have piece2 : (∏ xx ∈ Finset.univ.filter (fun xx : Fin p × Fin p => ¬ xx.1 < xx.2),
      ∏ yy : Fin q × Fin q, gridFactor (xx.1, yy.1) (xx.2, yy.2)) = 1 := by
    apply Finset.prod_eq_one
    intro xx hxx
    exact H_eq_of_le (le_of_not_gt (Finset.mem_filter.mp hxx).2)
  have piece1 : (∏ xx ∈ Finset.univ.filter (fun xx : Fin p × Fin p => xx.1 < xx.2),
      ∏ yy : Fin q × Fin q, gridFactor (xx.1, yy.1) (xx.2, yy.2)) =
      (-1 : ℤˣ) ^ (p * (p - 1) / 2 * (q * (q - 1) / 2)) := by
    rw [Finset.prod_congr rfl (g := fun _ : Fin p × Fin p =>
      (-1 : ℤˣ) ^ (q * (q - 1) / 2))
      (fun xx hxx => H_eq_of_lt (Finset.mem_filter.mp hxx).2)]
    rw [Finset.prod_const, card_filter_fst_lt, ← pow_mul,
      Nat.mul_comm (q * (q - 1) / 2) (p * (p - 1) / 2)]
  rw [piece1, piece2, mul_one]

theorem parity_exp (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (p * (p - 1) / 2 * (q * (q - 1) / 2)) % 2 = (p / 2 * (q / 2)) % 2 := by
  have hpodd : p % 2 = 1 :=
    ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr hp2
  have hqodd : q % 2 = 1 :=
    ((Fact.out : q.Prime).mod_two_eq_one_iff_ne_two).mpr hq2
  have hC : ∀ r : ℕ, r % 2 = 1 → r * (r - 1) / 2 = r * (r / 2) := by
    intro r hr
    have h1 : (r - 1) / 2 = r / 2 := by omega
    have h2 : 2 ∣ (r - 1) := by omega
    rw [Nat.mul_div_assoc _ h2, h1]
  have e1 : (p * (p / 2)) % 2 = (p / 2) % 2 := by
    rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod]
  have e2 : (q * (q / 2)) % 2 = (q / 2) % 2 := by
    rw [Nat.mul_mod, hqodd, one_mul, Nat.mod_mod]
  rw [hC p hpodd, hC q hqodd, Nat.mul_mod, e1, e2, ← Nat.mul_mod]

/-- **Quadratic reciprocity via Zolotarev's lemma.** For distinct odd
primes `p, q`: `legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))`,
the same statement as `qr_eisenstein`, proved through the sign of the
permutation `Z` of Brunyate–Clark §§2.5–2.6, 3.1. -/
theorem qr_zolotarev (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  have h1 : legendreSym q ((p : ℕ) : ℤ) * legendreSym p ((q : ℕ) : ℤ) =
      ((Equiv.Perm.sign (Zfin hpq) : ℤˣ) : ℤ) := by
    rw [sign_Zfin, sign_Zperm hp2 hq2 hpq]
  rw [h1, sign_Zfin_eq, Units.val_pow_eq_pow_val]
  have hval : (((-1 : ℤˣ) : ℤ)) = -1 := by
    simp [Units.val_neg, Units.val_one]
  rw [hval]
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two, parity_exp hp2 hq2]
  rw [← neg_one_pow_eq_pow_mod_two]

#print axioms qr_zolotarev

open Lean in
partial def countNodesF : Expr → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .mvar _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .app f a => countNodesF f + countNodesF a + 1
  | .lam _ t b _ => countNodesF t + countNodesF b + 1
  | .forallE _ t b _ => countNodesF t + countNodesF b + 1
  | .letE _ t v b _ => countNodesF t + countNodesF v + countNodesF b + 1
  | .lit _ => 1
  | .mdata _ e => countNodesF e + 1
  | .proj _ _ e => countNodesF e + 1
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for name in [`zolotarev, `qr_zolotarev] do
    let some ci := env.find? name | throwError s!"not found: {name}"
    match ci with
    | .thmInfo tv =>
      IO.println s!"{name}: proof-term Expr nodes (no sharing) = {countNodesF tv.value}"
    | _ => throwError s!"not a theorem: {name}"
