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

#print axioms zolotarev
#print axioms zolotarev_int
