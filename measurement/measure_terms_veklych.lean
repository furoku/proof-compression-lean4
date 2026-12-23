import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Quadratic reciprocity via Veklych's minimalist proof

Formalization of the proof of Bogdan Veklych, "A Minimalist Proof of the Law
of Quadratic Reciprocity", Amer. Math. Monthly 126 (2019), 928
(arXiv:2106.08121), in Lean 4 / Mathlib v4.35.0.

The central objects are the sums, for `t : ZMod p`,
`S n t = ∑_{x₁ + ⋯ + xₙ = t} χ (x₁ ⋯ xₙ)`, where `χ = quadraticChar (ZMod p)`.

This file does *not* import `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`
or `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`, nor any Gauss-sum
module, and it does not use Gauss's lemma or Eisenstein's lemma: the route is
independent of the Eisenstein route formalized in `QR_Eisenstein.lean`.
-/

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Veklych's sums: `S n t = ∑_{x₁ + ⋯ + xₙ = t} χ (x₁ ⋯ xₙ)` over `ZMod p`,
where `χ` is the quadratic character. The value is an integer. -/
noncomputable def S (n : ℕ) (t : ZMod p) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod p => ∑ i, x i = t),
    quadraticChar (ZMod p) (∏ i, x i)

theorem S_eq_sum_ite (n : ℕ) (t : ZMod p) :
    S n t = ∑ x : Fin n → ZMod p,
      if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0 := by
  rw [S, Finset.sum_filter]

/-- The value of the quadratic character at `-1`, as a power of `-1`. -/
theorem chi_neg_one (hp : p ≠ 2) :
    quadraticChar (ZMod p) (-1) = (-1 : ℤ) ^ (p / 2) := by
  have h1 : ringChar (ZMod p) ≠ 2 := by
    have h2 : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    rw [h2]; exact hp
  rw [quadraticChar_neg_one h1, ZMod.card p,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp))]

/-- The quadratic character of a natural number cast equals the Legendre symbol. -/
theorem chi_natCast (q : ℕ) :
    quadraticChar (ZMod p) (q : ZMod p) = legendreSym p (q : ℤ) := by
  rw [legendreSym]; push_cast; rfl

/-! ### S1: the scaling law -/

/-- Coordinatewise multiplication by `a`, as an equivalence on tuples. -/
def coordMulEquiv {n : ℕ} {a : ZMod p} (ha : a ≠ 0) :
    (Fin n → ZMod p) ≃ (Fin n → ZMod p) where
  toFun x i := a * x i
  invFun x i := a⁻¹ * x i
  left_inv x := by
    funext i
    show a⁻¹ * (a * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv x := by
    funext i
    show a * (a⁻¹ * x i) = x i
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem coordMulEquiv_apply {n : ℕ} {a : ZMod p} (ha : a ≠ 0)
    (x : Fin n → ZMod p) (i : Fin n) :
    coordMulEquiv ha x i = a * x i := rfl

/-- S1 (general form): scaling the target by `a ≠ 0` scales `S n` by `χ(a) ^ n`. -/
theorem S_smul {n : ℕ} {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    S n (a * t) = (quadraticChar (ZMod p) a) ^ n * S n t := by
  have hsum : ∀ x : Fin n → ZMod p,
      (∑ i, coordMulEquiv ha x i) = a * (∑ i, x i) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordMulEquiv_apply]
  have hprod : ∀ x : Fin n → ZMod p,
      (∏ i, coordMulEquiv ha x i) = a ^ n * ∏ i, x i := by
    intro x
    have h1 : (∏ i, coordMulEquiv ha x i) = (∏ _i : Fin n, a) * ∏ i, x i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [coordMulEquiv_apply]
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have key : ∀ x : Fin n → ZMod p,
      (if (∑ i, coordMulEquiv ha x i) = a * t
        then quadraticChar (ZMod p) (∏ i, coordMulEquiv ha x i) else 0)
      = (quadraticChar (ZMod p) a) ^ n *
        (if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0) := by
    intro x
    rw [hsum x, hprod x]
    by_cases hx : (∑ i, x i) = t
    · rw [if_pos (by rw [hx]), if_pos hx, map_mul]
      congr 1
      exact map_pow _ _ _
    · rw [if_neg (fun h => hx (mul_left_cancel₀ ha h)), if_neg hx, mul_zero]
  calc S n (a * t)
      = ∑ y : Fin n → ZMod p,
          if (∑ i, y i) = a * t then quadraticChar (ZMod p) (∏ i, y i) else 0 :=
        S_eq_sum_ite n (a * t)
    _ = ∑ x : Fin n → ZMod p,
          if (∑ i, coordMulEquiv ha x i) = a * t
            then quadraticChar (ZMod p) (∏ i, coordMulEquiv ha x i) else 0 :=
        (Equiv.sum_comp (coordMulEquiv ha)
          (fun y : Fin n → ZMod p =>
            if (∑ i, y i) = a * t then quadraticChar (ZMod p) (∏ i, y i) else 0)).symm
    _ = ∑ x : Fin n → ZMod p, (quadraticChar (ZMod p) a) ^ n *
          (if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0) :=
        Finset.sum_congr rfl (fun x _ => key x)
    _ = (quadraticChar (ZMod p) a) ^ n * S n t := by
        rw [← Finset.mul_sum, S_eq_sum_ite]

/-- S1 (odd form): for odd `n`, scaling the target by `a ≠ 0` scales `S n` by `χ(a)`. -/
theorem S_smul_odd {n : ℕ} (hn : Odd n) {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    S n (a * t) = quadraticChar (ZMod p) a * S n t := by
  obtain ⟨k, hk⟩ := hn
  rw [S_smul ha t, hk, pow_succ, pow_mul, quadraticChar_sq_one ha, one_pow, one_mul]

/-- S1 (even form, `n = 2`): scaling the target by `a ≠ 0` does not change `S 2`. -/
theorem S_smul_two {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    S 2 (a * t) = S 2 t := by
  rw [S_smul ha t, quadraticChar_sq_one ha, one_mul]

/-! ### S2: first corollaries -/

/-- S2: for odd `n`, `S n 0 = 0` (scale by a nonsquare). -/
theorem S_zero_of_odd {n : ℕ} (hn : Odd n) (hp : p ≠ 2) : S n (0 : ZMod p) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    have h2 : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    rw [h2]; exact hp
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  have hχ : quadraticChar (ZMod p) a = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have h := S_smul_odd hn ha0 (0 : ZMod p)
  rw [mul_zero, hχ, neg_one_mul] at h
  linarith

/-- S2: for odd `n` and `s ≠ 0`, `S n s = χ(s) * S n 1`. -/
theorem S_eq_chi_mul_S_one {n : ℕ} (hn : Odd n) {s : ZMod p} (hs : s ≠ 0) :
    S n s = quadraticChar (ZMod p) s * S n (1 : ZMod p) := by
  have h := S_smul_odd hn hs (1 : ZMod p)
  rwa [mul_one] at h

/-- Evaluation at the unique index, as an equivalence. -/
def tupleOneEquiv : (Fin 1 → ZMod p) ≃ ZMod p where
  toFun x := x 0
  invFun a _ := a
  left_inv x := by
    funext i
    rw [Fin.eq_zero i]
  right_inv _ := rfl

/-- The case `n = 1`: `S 1 t = χ t`. -/
theorem S_one (t : ZMod p) : S 1 t = quadraticChar (ZMod p) t := by
  rw [S_eq_sum_ite]
  have step1 : (∑ x : Fin 1 → ZMod p,
        if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0)
      = ∑ x : Fin 1 → ZMod p, if x 0 = t then quadraticChar (ZMod p) (x 0) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Fin.sum_univ_one, Fin.prod_univ_one]
  rw [step1]
  have step2 := Fintype.sum_equiv tupleOneEquiv
    (fun x : Fin 1 → ZMod p => if x 0 = t then quadraticChar (ZMod p) (x 0) else 0)
    (fun a : ZMod p => if a = t then quadraticChar (ZMod p) a else 0)
    (fun x => rfl)
  rw [step2, Finset.sum_ite_eq', if_pos (Finset.mem_univ t)]

/-! ### S3, S4: the values of `S 2` -/

/-- Pair form of `S 2`: `S 2 t = ∑ u, χ (u * (t - u))`. -/
theorem S_two_eq (t : ZMod p) :
    S 2 t = ∑ u : ZMod p, quadraticChar (ZMod p) (u * (t - u)) := by
  rw [S_eq_sum_ite]
  have step1 := Fintype.sum_equiv (finTwoArrowEquiv (ZMod p))
    (fun x : Fin 2 → ZMod p =>
      if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0)
    (fun z : ZMod p × ZMod p =>
      if z.1 + z.2 = t then quadraticChar (ZMod p) (z.1 * z.2) else 0)
    (fun x => by
      show (if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0)
        = if x 0 + x 1 = t then quadraticChar (ZMod p) (x 0 * x 1) else 0
      rw [Fin.sum_univ_two, Fin.prod_univ_two])
  rw [step1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have hcond : ∀ v : ZMod p, (u + v = t) ↔ v = t - u := by
    intro v
    rw [eq_sub_iff_add_eq, add_comm]
  calc (∑ v : ZMod p, if u + v = t then quadraticChar (ZMod p) (u * v) else 0)
      = ∑ v : ZMod p, if v = t - u then quadraticChar (ZMod p) (u * v) else 0 :=
        Finset.sum_congr rfl (fun v _ => by
          by_cases hv : v = t - u
          · rw [if_pos ((hcond v).mpr hv), if_pos hv]
          · rw [if_neg (fun h => hv ((hcond v).mp h)), if_neg hv])
    _ = quadraticChar (ZMod p) (u * (t - u)) := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ (t - u))]

/-- If `f : ZMod p → ℤ` vanishes at `a` and is constantly `c` elsewhere,
then `∑ u, f u = c * (p - 1)`. -/
theorem sum_const_off_singleton {f : ZMod p → ℤ} {c : ℤ} {a : ZMod p}
    (h0 : f a = 0) (h : ∀ u : ZMod p, u ≠ a → f u = c) :
    ∑ u, f u = c * ((p : ℤ) - 1) := by
  have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a) f
  rw [h0, zero_add] at hsplit
  rw [hsplit]
  have hrest : (∑ u ∈ Finset.univ \ {a}, f u) = ((p : ℤ) - 1) * c := by
    have h1 : (∑ u ∈ Finset.univ \ {a}, f u)
        = ∑ u ∈ Finset.univ \ {a}, c :=
      Finset.sum_congr rfl (fun u hu => h u (by
        rw [Finset.mem_sdiff] at hu
        exact fun hh => hu.2 (Finset.mem_singleton.mpr hh)))
    rw [h1, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card p, Finset.card_singleton, nsmul_eq_mul]
    congr 1
    rw [Nat.cast_sub (Nat.Prime.pos Fact.out), Nat.cast_one]
  rw [hrest, mul_comm]

/-- S3: `S 2 0 = χ (-1) * (p - 1)`. -/
theorem S_two_zero : S 2 (0 : ZMod p) = quadraticChar (ZMod p) (-1) * ((p : ℤ) - 1) := by
  rw [S_two_eq]
  apply sum_const_off_singleton (a := 0)
  · rw [show (0 : ZMod p) * (0 - 0) = 0 by simp, quadraticChar_zero]
  · intro u hu
    have hId : u * (0 - u) = (-1) * u ^ 2 := by ring
    rw [hId, map_mul, quadraticChar_sq_one' hu, mul_one]

/-- S4: `S 2 1 = -χ (-1)`. -/
theorem S_two_one (hp : p ≠ 2) :
    S 2 (1 : ZMod p) = - quadraticChar (ZMod p) (-1) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    have h2 : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    rw [h2]; exact hp
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [S_two_eq]
  -- Step 1: only the terms with `u ∉ {0, 1}` survive.
  have step1 : (∑ u : ZMod p, quadraticChar (ZMod p) (u * (1 - u)))
      = ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1),
          quadraticChar (ZMod p) (u * (1 - u)) := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
    intro u _ hu
    rw [Finset.mem_filter] at hu
    push_neg at hu
    have h01 : u = 0 ∨ u = 1 := by
      by_cases h0 : u = 0
      · exact Or.inl h0
      · exact Or.inr (hu (Finset.mem_univ u) h0)
    rcases h01 with rfl | rfl
    · rw [show (0 : ZMod p) * (1 - 0) = 0 by simp, quadraticChar_zero]
    · rw [show (1 : ZMod p) * (1 - 1) = 0 by simp, quadraticChar_zero]
  rw [step1]
  -- Step 2: on the filtered set, rewrite the summand using `u⁻¹`.
  have step2 : (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1),
        quadraticChar (ZMod p) (u * (1 - u)))
      = ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1),
          quadraticChar (ZMod p) (u⁻¹ - 1) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_filter] at hu
    have hId : u ^ 2 * (u⁻¹ - 1) = u * (1 - u) := by
      calc u ^ 2 * (u⁻¹ - 1) = u * (u * u⁻¹) - u ^ 2 := by ring
        _ = u * (1 - u) := by rw [mul_inv_cancel₀ hu.2.1]; ring
    rw [← hId, map_mul, quadraticChar_sq_one' hu.2.1, one_mul]
  rw [step2]
  -- Step 3: reindex by inversion, which preserves the filtered set.
  have himage : (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1)).image
        (fun u : ZMod p => u⁻¹)
      = Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, huv⟩ := hv
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ v, ?_, ?_⟩
      · rw [← huv]
        exact inv_ne_zero hu.2.1
      · rw [← huv]
        exact fun hcon => hu.2.2 (inv_eq_one.mp hcon)
    · intro hv
      rw [Finset.mem_image]
      refine ⟨v⁻¹, ?_, inv_inv v⟩
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ v⁻¹, ?_, ?_⟩
      · exact inv_ne_zero hv.2.1
      · exact fun hcon => hv.2.2 (inv_eq_one.mp hcon)
  have step3 : (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1),
        quadraticChar (ZMod p) (u⁻¹ - 1))
      = ∑ v ∈ Finset.univ.filter (fun v : ZMod p => v ≠ 0 ∧ v ≠ 1),
          quadraticChar (ZMod p) (v - 1) := by
    have h : (∑ x ∈ (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1)).image
            (fun u : ZMod p => u⁻¹),
          quadraticChar (ZMod p) (x - 1))
        = ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1),
            quadraticChar (ZMod p) (u⁻¹ - 1) := by
      apply Finset.sum_image
      intro x _ y _ hxy
      exact inv_inj.mp hxy
    rw [himage] at h
    exact h.symm
  rw [step3]
  -- Step 4: shift by `1`; the summation range becomes `{w ≠ -1, w ≠ 0}`.
  have himage2 : (Finset.univ.filter (fun v : ZMod p => v ≠ 0 ∧ v ≠ 1)).image
        (fun v : ZMod p => v - 1)
      = Finset.univ.filter (fun w : ZMod p => w ≠ -1 ∧ w ≠ 0) := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ w, ?_, ?_⟩
      · intro hcon
        apply hv.2.1
        have hv0 : v = w + 1 := by rw [← hvw]; simp
        rw [hv0, hcon]
        simp
      · intro hcon
        apply hv.2.2
        have hv1 : v = w + 1 := by rw [← hvw]; simp
        rw [hv1, hcon]
        simp
    · intro hw
      rw [Finset.mem_image]
      rw [Finset.mem_filter] at hw
      refine ⟨w + 1, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ (w + 1), ?_, ?_⟩
      · intro hcon
        apply hw.2.1
        have hw' : w = (w + 1) - 1 := by simp
        rw [hw', hcon]
        simp
      · intro hcon
        apply hw.2.2
        have hw' : w = (w + 1) - 1 := by simp
        rw [hw', hcon]
        simp
  have step4 : (∑ v ∈ Finset.univ.filter (fun v : ZMod p => v ≠ 0 ∧ v ≠ 1),
        quadraticChar (ZMod p) (v - 1))
      = ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ≠ -1 ∧ w ≠ 0),
          quadraticChar (ZMod p) w := by
    have h : (∑ x ∈ (Finset.univ.filter (fun v : ZMod p => v ≠ 0 ∧ v ≠ 1)).image
            (fun v : ZMod p => v - 1),
          quadraticChar (ZMod p) x)
        = ∑ v ∈ Finset.univ.filter (fun v : ZMod p => v ≠ 0 ∧ v ≠ 1),
            quadraticChar (ZMod p) (v - 1) := by
      apply Finset.sum_image
      intro x _ y _ hxy
      have h2 := congrArg (· + 1) hxy
      simpa using h2
    rw [himage2] at h
    exact h.symm
  rw [step4]
  -- Step 5: the remaining sum is `-χ (-1)` since the full sum vanishes.
  have htotal : (∑ w : ZMod p, quadraticChar (ZMod p) w) = 0 :=
    quadraticChar_sum_zero hchar
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : ZMod p => w ≠ -1 ∧ w ≠ 0) (quadraticChar (ZMod p))
  rw [htotal] at hsplit
  have hcomp : (Finset.univ.filter (fun w : ZMod p => ¬(w ≠ -1 ∧ w ≠ 0)))
      = {-1, 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      push_neg at h
      by_cases hw : w = -1
      · exact Or.inl hw
      · exact Or.inr (h hw)
    · intro h
      rcases h with rfl | rfl
      · simp
      · simp
  rw [hcomp] at hsplit
  have hsum01 : (∑ w ∈ ({-1, 0} : Finset (ZMod p)), quadraticChar (ZMod p) w)
      = quadraticChar (ZMod p) (-1) := by
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, quadraticChar_zero,
      add_zero]
  rw [hsum01] at hsplit
  linarith

/-! ### S6: the convolution recurrence -/

/-- Splitting a tuple into its first coordinate and the remaining tuple. -/
def consEquiv {n : ℕ} : (Fin (n + 1) → ZMod p) ≃ ZMod p × (Fin n → ZMod p) where
  toFun x := (x 0, Fin.tail x)
  invFun z := Fin.cons z.1 z.2
  left_inv x := Fin.cons_self_tail x
  right_inv z := by
    refine Prod.ext ?_ ?_
    · show (Fin.cons z.1 z.2 : Fin (n + 1) → ZMod p) 0 = z.1
      rw [Fin.cons_zero]
    · show Fin.tail (Fin.cons z.1 z.2 : Fin (n + 1) → ZMod p) = z.2
      rw [Fin.tail_cons]

/-- Splitting off the first coordinate: `S (n+1) t = ∑ y, χ y * S n (t - y)`. -/
theorem S_succ (n : ℕ) (t : ZMod p) :
    S (n + 1) t = ∑ y : ZMod p, quadraticChar (ZMod p) y * S n (t - y) := by
  have step1 : S (n + 1) t
      = ∑ z : ZMod p × (Fin n → ZMod p),
        if z.1 + (∑ i, z.2 i) = t then quadraticChar (ZMod p) (z.1 * ∏ i, z.2 i) else 0 := by
    rw [S_eq_sum_ite]
    apply Fintype.sum_equiv consEquiv
    intro x
    show (if (∑ i, x i) = t then quadraticChar (ZMod p) (∏ i, x i) else 0)
      = if x 0 + (∑ i : Fin n, x (Fin.succ i)) = t
        then quadraticChar (ZMod p) (x 0 * ∏ i : Fin n, x (Fin.succ i)) else 0
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  rw [step1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [S_eq_sum_ite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x' _
  dsimp only
  by_cases hx : (∑ i, x' i) = t - y
  · have hcond : y + (∑ i, x' i) = t := by
      rw [hx, add_comm]
      exact sub_add_cancel t y
    rw [if_pos hcond, if_pos hx, map_mul]
  · have hcond : y + (∑ i, x' i) ≠ t := by
      intro h
      apply hx
      rw [eq_sub_iff_add_eq, add_comm]
      exact h
    rw [if_neg hcond, if_neg hx, mul_zero]

/-- The shear `(z, y) ↦ (1 - z - y, y)` on pairs, used to regroup the convolution. -/
def shearEquiv : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun z := (1 - z.1 - z.2, z.2)
  invFun w := (1 - w.1 - w.2, w.2)
  left_inv z := by
    refine Prod.ext ?_ rfl
    show 1 - (1 - z.1 - z.2) - z.2 = z.1
    ring
  right_inv w := by
    refine Prod.ext ?_ rfl
    show 1 - (1 - w.1 - w.2) - w.2 = w.1
    ring

/-- S6 (convolution form): `S (n+2) 1 = ∑ s, S n s * S 2 (1 - s)`. -/
theorem S_add_two (n : ℕ) :
    S (n + 2) (1 : ZMod p) = ∑ s : ZMod p, S n s * S 2 (1 - s) := by
  have e1 : S (n + 2) (1 : ZMod p)
      = ∑ z : ZMod p, ∑ y : ZMod p,
          quadraticChar (ZMod p) z * (quadraticChar (ZMod p) y * S n (1 - z - y)) := by
    show S (n + 1 + 1) 1 = _
    rw [S_succ (n + 1) (1 : ZMod p)]
    apply Finset.sum_congr rfl
    intro z _
    rw [S_succ n (1 - z), Finset.mul_sum]
  have key : (∑ w : ZMod p × ZMod p,
        quadraticChar (ZMod p) w.1 * (quadraticChar (ZMod p) w.2 * S n (1 - w.1 - w.2)))
      = ∑ w : ZMod p × ZMod p,
        S n w.1 * (quadraticChar (ZMod p) w.2 * quadraticChar (ZMod p) (1 - w.1 - w.2)) := by
    apply Fintype.sum_equiv shearEquiv
    intro z
    have hr : 1 - (1 - z.1 - z.2) - z.2 = z.1 := by ring
    show quadraticChar (ZMod p) z.1 * (quadraticChar (ZMod p) z.2 * S n (1 - z.1 - z.2))
      = S n (1 - z.1 - z.2) * (quadraticChar (ZMod p) z.2 *
          quadraticChar (ZMod p) (1 - (1 - z.1 - z.2) - z.2))
    rw [hr]
    ring
  calc S (n + 2) (1 : ZMod p)
      = ∑ z : ZMod p, ∑ y : ZMod p,
          quadraticChar (ZMod p) z * (quadraticChar (ZMod p) y * S n (1 - z - y)) := e1
    _ = ∑ w : ZMod p × ZMod p,
          quadraticChar (ZMod p) w.1 * (quadraticChar (ZMod p) w.2 * S n (1 - w.1 - w.2)) :=
        (Fintype.sum_prod_type (fun w : ZMod p × ZMod p =>
          quadraticChar (ZMod p) w.1 * (quadraticChar (ZMod p) w.2 * S n (1 - w.1 - w.2)))).symm
    _ = ∑ w : ZMod p × ZMod p,
          S n w.1 * (quadraticChar (ZMod p) w.2 * quadraticChar (ZMod p) (1 - w.1 - w.2)) := key
    _ = ∑ s : ZMod p, ∑ u : ZMod p,
          S n s * (quadraticChar (ZMod p) u * quadraticChar (ZMod p) (1 - s - u)) :=
        Fintype.sum_prod_type (fun w : ZMod p × ZMod p =>
          S n w.1 * (quadraticChar (ZMod p) w.2 * quadraticChar (ZMod p) (1 - w.1 - w.2)))
    _ = ∑ s : ZMod p, S n s * S 2 (1 - s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [S_two_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [map_mul]

/-- S6 (evaluated): for odd `n`, `S (n+2) 1 = χ (-1) * p * S n 1`. -/
theorem S_add_two_odd {n : ℕ} (hn : Odd n) (hp : p ≠ 2) :
    S (n + 2) (1 : ZMod p) = quadraticChar (ZMod p) (-1) * (p : ℤ) * S n (1 : ZMod p) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    have h2 : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    rw [h2]; exact hp
  have hχrest : (∑ s ∈ Finset.univ \ ({0, 1} : Finset (ZMod p)),
        quadraticChar (ZMod p) s) = -1 := by
    have hdecomp := Finset.sum_sdiff (s₁ := ({0, 1} : Finset (ZMod p)))
      (s₂ := Finset.univ) (f := quadraticChar (ZMod p)) (Finset.subset_univ {0, 1})
    have htot : (∑ s : ZMod p, quadraticChar (ZMod p) s) = 0 :=
      quadraticChar_sum_zero hchar
    rw [htot, Finset.sum_pair (show (0 : ZMod p) ≠ 1 from zero_ne_one),
      quadraticChar_zero, map_one] at hdecomp
    linarith
  have hFrest : ∀ s ∈ Finset.univ \ ({0, 1} : Finset (ZMod p)),
      S n s * S 2 (1 - s)
        = (S n (1 : ZMod p) * (- quadraticChar (ZMod p) (-1))) * quadraticChar (ZMod p) s := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    have hs0 : s ≠ 0 := fun h => hs.2 (Finset.mem_insert.mpr (Or.inl h))
    have hs1 : s ≠ 1 := fun h =>
      hs.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have h1s : (1 : ZMod p) - s ≠ 0 := by
      intro hcon
      rw [sub_eq_zero] at hcon
      exact hs1 hcon.symm
    have e1 : S n s = quadraticChar (ZMod p) s * S n (1 : ZMod p) := S_eq_chi_mul_S_one hn hs0
    have e2 : S 2 (1 - s) = - quadraticChar (ZMod p) (-1) := by
      have h := S_smul_two h1s (1 : ZMod p)
      rw [mul_one] at h
      rw [h, S_two_one hp]
    rw [e1, e2]
    ring
  have hrest : (∑ s ∈ Finset.univ \ ({0, 1} : Finset (ZMod p)), S n s * S 2 (1 - s))
      = (S n (1 : ZMod p) * (- quadraticChar (ZMod p) (-1))) * (-1) := by
    rw [← hχrest, Finset.mul_sum]
    exact Finset.sum_congr rfl hFrest
  have hdecomp := Finset.sum_sdiff (s₁ := ({0, 1} : Finset (ZMod p)))
    (s₂ := Finset.univ) (f := fun s => S n s * S 2 (1 - s)) (Finset.subset_univ {0, 1})
  rw [S_add_two, ← hdecomp, hrest,
    Finset.sum_pair (show (0 : ZMod p) ≠ 1 from zero_ne_one),
    S_zero_of_odd hn hp, zero_mul, zero_add, sub_self, S_two_zero]
  ring

/-! ### S5: the closed form -/

/-- S5: `S (2k+1) 1 = (χ (-1) * p) ^ k`. -/
theorem S_closed_form (hp : p ≠ 2) (k : ℕ) :
    S (2 * k + 1) (1 : ZMod p) = (quadraticChar (ZMod p) (-1) * (p : ℤ)) ^ k := by
  induction k with
  | zero =>
    show S 1 (1 : ZMod p) = (quadraticChar (ZMod p) (-1) * (p : ℤ)) ^ 0
    rw [pow_zero, S_one, map_one]
  | succ k ih =>
    have h := S_add_two_odd (n := 2 * k + 1) ⟨k, rfl⟩ hp
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
    rw [e, h, ih, pow_succ]
    ring

/-! ### S7: the closed form modulo `q`; S9: the sign lemma -/

section SecondPrime

variable {q : ℕ} [Fact q.Prime]

/-- S7 (closed form at `n = q`): `S q 1 = (χ (-1) * p) ^ (q / 2)` in `ℤ`. -/
theorem S_q_one_closed (hp : p ≠ 2) (hq : q ≠ 2) :
    S q (1 : ZMod p) = (quadraticChar (ZMod p) (-1) * (p : ℤ)) ^ (q / 2) := by
  obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : q.Prime) hq
  have hk2 : q / 2 = k := by omega
  rw [hk2, hk, S_closed_form hp k]

/-- S7 (descent): the closed form of `S q 1`, read in `ZMod q`. -/
theorem S_q_one_mod (hp : p ≠ 2) (hq : q ≠ 2) :
    ((S q (1 : ZMod p) : ℤ) : ZMod q)
      = (-1) ^ (p / 2 * (q / 2)) * (legendreSym q (p : ℤ) : ZMod q) := by
  rw [S_q_one_closed hp hq, chi_neg_one hp]
  push_cast
  rw [mul_pow, ← pow_mul]
  congr 1
  rw [legendreSym.eq_pow, Int.cast_natCast]

/-- A prime cast to the other prime's residue field is nonzero. -/
theorem intCast_prime_ne_zero (hpq : p ≠ q) : ((q : ℤ) : ZMod p) ≠ 0 := by
  intro hcon
  rw [Int.cast_natCast] at hcon
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hcon
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdvd with h | h
  · exact Nat.Prime.ne_one (Fact.out : p.Prime) h
  · exact hpq h

/-- S9: two integers with square `1` that agree modulo `q ≥ 3` are equal. -/
theorem eq_of_cast_zmod_eq_of_sq_eq_one {x y : ℤ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hq : q ≠ 2) (h : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have hdvd : (q : ℤ) ∣ y - x :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff x y q).mp h)
  have hq3 : 3 ≤ q := by
    have h2 := Nat.Prime.two_le (Fact.out : q.Prime)
    omega
  by_contra hxy
  have h2 : (y - x).natAbs = 2 := by
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · rfl
    · exact absurd rfl hxy
  have h3 : q ∣ (y - x).natAbs := by
    have h4 := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_natCast] at h4
  rw [h2] at h3
  have h5 : q ≤ 2 := Nat.le_of_dvd (by norm_num) h3
  omega

end SecondPrime

/-! ### S8: the orbit count -/

section Orbit

variable {q : ℕ} [Fact q.Prime]

/-- Cyclic shift of a `ZMod q`-indexed tuple. -/
def shift (k : ZMod q) (y : ZMod q → ZMod p) : ZMod q → ZMod p :=
  fun j => y (j + k)

theorem shift_zero (y : ZMod q → ZMod p) : shift 0 y = y := by
  funext j
  show y (j + 0) = y j
  rw [add_zero]

theorem shift_add (a b : ZMod q) (y : ZMod q → ZMod p) :
    shift a (shift b y) = shift (a + b) y := by
  funext j
  show y (j + a + b) = y (j + (a + b))
  rw [add_assoc]

theorem sum_shift (k : ZMod q) (y : ZMod q → ZMod p) :
    (∑ j, shift k y j) = ∑ j, y j :=
  Equiv.sum_comp (Equiv.addRight k) y

theorem prod_shift (k : ZMod q) (y : ZMod q → ZMod p) :
    (∏ j, shift k y j) = ∏ j, y j :=
  Equiv.prod_comp (Equiv.addRight k) y

theorem shift_injective (b : ZMod q) :
    Function.Injective (fun y : ZMod q → ZMod p => shift b y) := by
  intro y₁ y₂ h
  have h2 := congrArg (fun z => shift (-b) z) h
  simpa [shift_add, shift_zero] using h2

theorem shift_sub_eq_iff {a b : ZMod q} {y : ZMod q → ZMod p} :
    shift (a - b) y = y ↔ shift a y = shift b y := by
  constructor
  · intro h
    have e1 : shift a y = shift b (shift (a - b) y) := by
      rw [shift_add]
      have e : b + (a - b) = a := by
        rw [add_comm b (a - b), sub_add_cancel]
      rw [e]
    rw [e1, h]
  · intro h
    apply shift_injective b
    show shift b (shift (a - b) y) = shift b y
    rw [shift_add]
    have e : b + (a - b) = a := by
      rw [add_comm b (a - b), sub_add_cancel]
    rw [e]
    exact h

/-- If a tuple is invariant under a nonzero shift, it is constant. -/
theorem const_of_shift_eq {d : ZMod q} (hd : d ≠ 0) {y : ZMod q → ZMod p}
    (h : shift d y = y) : ∀ j, y j = y 0 := by
  have key : ∀ (m : ℕ) (j : ZMod q), y (j + m • d) = y j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have e : j + (m + 1) • d = (j + m • d) + d := by
        rw [succ_nsmul, add_assoc]
      have h2 : y ((j + m • d) + d) = y (j + m • d) := congrFun h (j + m • d)
      rw [e, h2, ih]
  intro j
  set m : ℕ := (-j * d⁻¹).val with hm
  have hmcast : (m : ZMod q) = -j * d⁻¹ := ZMod.natCast_zmod_val _
  have hmd : m • d = -j := by
    rw [nsmul_eq_mul, hmcast, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have h3 := key m j
  rw [hmd, add_neg_cancel] at h3
  exact h3.symm

/-- Reindexing tuples from `Fin q` to `ZMod q` along `ZMod.finEquiv`. -/
def reindexEquiv : (Fin q → ZMod p) ≃ (ZMod q → ZMod p) where
  toFun x := fun j => x ((ZMod.finEquiv q).toEquiv.symm j)
  invFun y := fun i => y ((ZMod.finEquiv q).toEquiv i)
  left_inv x := by
    funext i
    show x ((ZMod.finEquiv q).toEquiv.symm ((ZMod.finEquiv q).toEquiv i)) = x i
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext j
    show y ((ZMod.finEquiv q).toEquiv ((ZMod.finEquiv q).toEquiv.symm j)) = y j
    rw [Equiv.apply_symm_apply]

theorem sum_reindex (x : Fin q → ZMod p) :
    (∑ j, reindexEquiv x j) = ∑ i, x i :=
  Equiv.sum_comp (ZMod.finEquiv q).toEquiv.symm (fun i => x i)

theorem prod_reindex (x : Fin q → ZMod p) :
    (∏ j, reindexEquiv x j) = ∏ i, x i :=
  Equiv.prod_comp (ZMod.finEquiv q).toEquiv.symm (fun i => x i)

/-- The cast of `S q 1` to `ZMod q`, as a sum over `ZMod q`-indexed tuples. -/
theorem S_cast :
    ((S q (1 : ZMod p) : ℤ) : ZMod q)
      = ∑ y : ZMod q → ZMod p,
        if (∑ j, y j) = 1 then ((quadraticChar (ZMod p) (∏ j, y j) : ℤ) : ZMod q)
        else 0 := by
  rw [S_eq_sum_ite, Int.cast_sum]
  apply Fintype.sum_equiv reindexEquiv
  intro x
  show ((if (∑ i, x i) = 1 then quadraticChar (ZMod p) (∏ i, x i) else 0 : ℤ) : ZMod q)
    = if (∑ j, reindexEquiv x j) = 1
      then ((quadraticChar (ZMod p) (∏ j, reindexEquiv x j) : ℤ) : ZMod q) else 0
  rw [sum_reindex, prod_reindex]
  split_ifs with h
  · rfl
  · exact Int.cast_zero

/-- The orbit of a tuple under cyclic shifts. -/
def orbit (y : ZMod q → ZMod p) : Finset (ZMod q → ZMod p) :=
  Finset.univ.image (fun k => shift k y)

theorem mem_orbit {y z : ZMod q → ZMod p} :
    z ∈ orbit y ↔ ∃ k, shift k y = z := by
  rw [orbit, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h
    exact ⟨k, hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Finset.mem_univ k, hk⟩

theorem mem_orbit_self (y : ZMod q → ZMod p) : y ∈ orbit y :=
  mem_orbit.mpr ⟨0, shift_zero y⟩

theorem orbit_eq_of_mem {y z : ZMod q → ZMod p} (h : z ∈ orbit y) :
    orbit z = orbit y := by
  obtain ⟨k, hk⟩ := mem_orbit.mp h
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨m, hm⟩ := mem_orbit.mp hw
    apply mem_orbit.mpr
    refine ⟨m + k, ?_⟩
    rw [← shift_add, hk, hm]
  · intro w hw
    obtain ⟨m, hm⟩ := mem_orbit.mp hw
    have hy : shift (-k) z = y := by
      rw [← hk, shift_add, neg_add_cancel, shift_zero]
    apply mem_orbit.mpr
    refine ⟨m + -k, ?_⟩
    rw [← shift_add, hy, hm]

/-- The stabilizer of `y` under cyclic shifts. -/
def stab (y : ZMod q → ZMod p) : Finset (ZMod q) :=
  Finset.univ.filter (fun k => shift k y = y)

theorem card_orbit_dvd (y : ZMod q → ZMod p) : (orbit y).card ∣ q := by
  have hfiber : ∀ z ∈ orbit y,
      (Finset.univ.filter (fun k => shift k y = z)).card = (stab y).card := by
    intro z hz
    obtain ⟨b, hb⟩ := mem_orbit.mp hz
    apply Finset.card_bij (fun a _ => a - b)
    · intro a ha
      rw [Finset.mem_filter] at ha
      show (a - b) ∈ Finset.univ.filter (fun k => shift k y = y)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, shift_sub_eq_iff.mpr (ha.2.trans hb.symm)⟩
    · intro a₁ _ a₂ _ h
      have h2 := congrArg (· + b) h
      rwa [sub_add_cancel, sub_add_cancel] at h2
    · intro k hk
      have hk' : k ∈ Finset.univ.filter (fun k => shift k y = y) := hk
      rw [Finset.mem_filter] at hk'
      refine ⟨k + b, ?_, add_sub_cancel_right k b⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have e : shift (k + b) y = shift b (shift k y) := by
        rw [add_comm k b, shift_add]
      rw [e, hk'.2]
      exact hb
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := orbit y)
    (f := fun k => shift k y) (by
      intro k _
      exact mem_orbit.mpr ⟨k, rfl⟩)
  rw [Finset.card_univ, ZMod.card q] at hsum
  have hsum2 : (∑ z ∈ orbit y, (Finset.univ.filter (fun k => shift k y = z)).card)
      = (orbit y).card * (stab y).card := by
    have h1 : (∑ z ∈ orbit y, (Finset.univ.filter (fun k => shift k y = z)).card)
        = ∑ z ∈ orbit y, (stab y).card :=
      Finset.sum_congr rfl hfiber
    rw [h1, Finset.sum_const, smul_eq_mul]
  have hfin : q = (orbit y).card * (stab y).card := hsum.trans hsum2
  exact ⟨(stab y).card, hfin⟩

theorem card_orbit_eq_one_or (y : ZMod q → ZMod p) :
    (orbit y).card = 1 ∨ (orbit y).card = q := by
  have h := card_orbit_dvd y
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp h with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

end Orbit

/-! ### S8 (continued): evaluation of the orbit fibers -/

section OrbitEval

variable {q : ℕ} [Fact q.Prime]

/-- The summation range of the orbit count: tuples with coordinate sum `1`. -/
def oneTuples : Finset (ZMod q → ZMod p) :=
  Finset.univ.filter (fun y => (∑ j, y j) = 1)

/-- The summand of the orbit count. -/
def chiProd (y : ZMod q → ZMod p) : ZMod q :=
  ((quadraticChar (ZMod p) (∏ j, y j) : ℤ) : ZMod q)

theorem mem_oneTuples {y : ZMod q → ZMod p} :
    y ∈ oneTuples ↔ (∑ j, y j) = 1 := by
  have hOT : oneTuples = Finset.univ.filter (fun y : ZMod q → ZMod p => (∑ j, y j) = 1) := rfl
  rw [hOT, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

theorem shift_mem_oneTuples {k : ZMod q} {y : ZMod q → ZMod p}
    (hy : y ∈ oneTuples) : shift k y ∈ oneTuples := by
  rw [mem_oneTuples] at hy ⊢
  rw [sum_shift]
  exact hy

theorem chiProd_shift (k : ZMod q) (y : ZMod q → ZMod p) :
    chiProd (shift k y) = chiProd y := by
  show ((quadraticChar (ZMod p) (∏ j, shift k y j) : ℤ) : ZMod q)
    = ((quadraticChar (ZMod p) (∏ j, y j) : ℤ) : ZMod q)
  rw [prod_shift]

/-- The fiber of the orbit map over `orbit y₀` is the orbit itself. -/
theorem filter_orbit_eq {y₀ : ZMod q → ZMod p} (hy₀ : y₀ ∈ oneTuples) :
    oneTuples.filter (fun y => orbit y = orbit y₀) = orbit y₀ := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [← hy.2]
    exact mem_orbit_self y
  · intro y hy
    rw [Finset.mem_filter]
    refine ⟨?_, orbit_eq_of_mem hy⟩
    obtain ⟨k, hk⟩ := mem_orbit.mp hy
    rw [← hk]
    exact shift_mem_oneTuples hy₀

/-- The inner sum over one orbit fiber. -/
theorem sum_fiber {y₀ : ZMod q → ZMod p} (hy₀ : y₀ ∈ oneTuples) :
    (∑ y ∈ oneTuples.filter (fun y => orbit y = orbit y₀), chiProd y)
      = (orbit y₀).card • chiProd y₀ := by
  rw [filter_orbit_eq hy₀, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨k, hk⟩ := mem_orbit.mp hy
  rw [← hk, chiProd_shift]

/-- `(q : ZMod p) ≠ 0` for distinct primes. -/
theorem natCast_prime_ne_zero (hpq : p ≠ q) : (q : ZMod p) ≠ 0 := by
  intro hcon
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hcon
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdvd with h | h
  · exact Nat.Prime.ne_one (Fact.out : p.Prime) h
  · exact hpq h

/-- The unique constant tuple in the summation range. -/
def constTuple : ZMod q → ZMod p := fun _ => ((q : ZMod p))⁻¹

theorem constTuple_mem (hpq : p ≠ q) : (constTuple : ZMod q → ZMod p) ∈ oneTuples := by
  have hne : (q : ZMod p) ≠ 0 := natCast_prime_ne_zero hpq
  rw [mem_oneTuples]
  show (∑ _j : ZMod q, ((q : ZMod p))⁻¹) = 1
  rw [Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul,
    mul_inv_cancel₀ hne]

theorem shift_constTuple (k : ZMod q) :
    shift k (constTuple : ZMod q → ZMod p) = constTuple := rfl

theorem orbit_constTuple : orbit (constTuple : ZMod q → ZMod p) = {constTuple} := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨k, hk⟩ := mem_orbit.mp hy
    rw [Finset.mem_singleton, ← hk, shift_constTuple]
  · intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact mem_orbit_self _

theorem eq_constTuple_of_shift_one_eq {y : ZMod q → ZMod p} (hy : y ∈ oneTuples)
    (h : shift 1 y = y) : y = constTuple := by
  have hconst : ∀ j, y j = y 0 := const_of_shift_eq one_ne_zero h
  have hsum : (q : ZMod p) * y 0 = 1 := by
    have h1 : (∑ j : ZMod q, y j) = 1 := mem_oneTuples.mp hy
    have h2 : (∑ j : ZMod q, y j) = (q : ZMod p) * y 0 := by
      calc (∑ j : ZMod q, y j) = ∑ _j : ZMod q, y 0 :=
            Finset.sum_congr rfl (fun j _ => hconst j)
        _ = (q : ZMod p) * y 0 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
    rw [h1] at h2
    exact h2.symm
  funext j
  show y j = ((q : ZMod p))⁻¹
  rw [hconst j]
  exact (inv_eq_of_mul_eq_one_right hsum).symm

theorem chiProd_constTuple (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    chiProd (constTuple : ZMod q → ZMod p) = (legendreSym p (q : ℤ) : ZMod q) := by
  have hne : (q : ZMod p) ≠ 0 := natCast_prime_ne_zero hpq
  have hprod : (∏ j : ZMod q, constTuple j) = (((q : ZMod p))⁻¹) ^ q := by
    show (∏ _j : ZMod q, ((q : ZMod p))⁻¹) = (((q : ZMod p))⁻¹) ^ q
    rw [Finset.prod_const, Finset.card_univ, ZMod.card q]
  have hchi : quadraticChar (ZMod p) (((q : ZMod p))⁻¹)
      = quadraticChar (ZMod p) (q : ZMod p) := by
    have h1 : quadraticChar (ZMod p) (q : ZMod p)
        * quadraticChar (ZMod p) (((q : ZMod p))⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    have h2 : (quadraticChar (ZMod p) (q : ZMod p)) ^ 2 = 1 :=
      quadraticChar_sq_one hne
    calc quadraticChar (ZMod p) (((q : ZMod p))⁻¹)
        = (quadraticChar (ZMod p) (q : ZMod p)) ^ 2
            * quadraticChar (ZMod p) (((q : ZMod p))⁻¹) := by rw [h2, one_mul]
      _ = quadraticChar (ZMod p) (q : ZMod p)
            * (quadraticChar (ZMod p) (q : ZMod p)
              * quadraticChar (ZMod p) (((q : ZMod p))⁻¹)) := by ring
      _ = quadraticChar (ZMod p) (q : ZMod p) := by rw [h1, mul_one]
  have hpow : quadraticChar (ZMod p) ((((q : ZMod p))⁻¹) ^ q)
      = quadraticChar (ZMod p) (((q : ZMod p))⁻¹) := by
    rw [map_pow]
    obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : q.Prime) hq
    have hsq : (quadraticChar (ZMod p) (((q : ZMod p))⁻¹)) ^ 2 = 1 :=
      quadraticChar_sq_one (inv_ne_zero hne)
    calc (quadraticChar (ZMod p) (((q : ZMod p))⁻¹)) ^ q
        = (quadraticChar (ZMod p) (((q : ZMod p))⁻¹)) ^ (2 * k + 1) := by rw [hk]
      _ = ((quadraticChar (ZMod p) (((q : ZMod p))⁻¹)) ^ 2) ^ k
            * quadraticChar (ZMod p) (((q : ZMod p))⁻¹) := by
          rw [pow_succ, pow_mul]
      _ = quadraticChar (ZMod p) (((q : ZMod p))⁻¹) := by
          rw [hsq, one_pow, one_mul]
  show ((quadraticChar (ZMod p) (∏ j, constTuple j) : ℤ) : ZMod q)
    = (legendreSym p (q : ℤ) : ZMod q)
  rw [hprod, hpow, hchi, chi_natCast]

/-- S8: modulo `q`, only the constant tuple contributes, giving `S q 1 ≡ χ (q)`. -/
theorem S_q_one_mod_orbit (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    ((S q (1 : ZMod p) : ℤ) : ZMod q) = (legendreSym p (q : ℤ) : ZMod q) := by
  have hmaps : ∀ y ∈ (oneTuples : Finset (ZMod q → ZMod p)),
      orbit y ∈ (oneTuples : Finset (ZMod q → ZMod p)).image orbit :=
    fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hfib : (∑ O ∈ oneTuples.image orbit,
        ∑ y ∈ oneTuples.filter (fun y => orbit y = O), chiProd (p := p) (q := q) y)
      = ∑ y ∈ oneTuples, chiProd (p := p) (q := q) y :=
    Finset.sum_fiberwise_of_maps_to hmaps (chiProd (p := p) (q := q))
  have hcast : ((S q (1 : ZMod p) : ℤ) : ZMod q)
      = ∑ y ∈ oneTuples, chiProd (p := p) (q := q) y := by
    rw [S_cast]
    have hOT : oneTuples = Finset.univ.filter (fun y : ZMod q → ZMod p => (∑ j, y j) = 1) := rfl
    rw [hOT, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    rfl
  have hinner : ∀ O ∈ oneTuples.image orbit,
      (∑ y ∈ oneTuples.filter (fun y => orbit y = O), chiProd (p := p) (q := q) y)
        = if O = orbit constTuple then chiProd (p := p) (q := q) constTuple else 0 := by
    intro O hO
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hO
    by_cases hcard : (orbit y₀).card = 1
    · have horb : orbit y₀ = {y₀} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have hmem : y₀ ∈ orbit y₀ := mem_orbit_self y₀
        rw [ha, Finset.mem_singleton] at hmem
        subst hmem
        exact ha
      have hshift1 : shift 1 y₀ = y₀ := by
        have hmem : shift 1 y₀ ∈ orbit y₀ := mem_orbit.mpr ⟨1, rfl⟩
        rw [horb, Finset.mem_singleton] at hmem
        exact hmem
      have hy₀eq : y₀ = constTuple := eq_constTuple_of_shift_one_eq hy₀ hshift1
      rw [if_pos (show orbit y₀ = orbit constTuple by rw [hy₀eq])]
      rw [sum_fiber hy₀, hy₀eq, orbit_constTuple, Finset.card_singleton, one_smul]
    · have hcardq : (orbit y₀).card = q := by
        rcases card_orbit_eq_one_or y₀ with h | h
        · exact absurd h hcard
        · exact h
      rw [if_neg (show orbit y₀ ≠ orbit constTuple by
        intro hcon
        have hcc : (orbit y₀).card = 1 := by
          rw [hcon, orbit_constTuple, Finset.card_singleton]
        exact hcard hcc)]
      rw [sum_fiber hy₀, hcardq, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hmem : orbit constTuple ∈ oneTuples.image orbit :=
    Finset.mem_image.mpr ⟨constTuple, constTuple_mem hpq, rfl⟩
  rw [hcast, ← hfib, Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    if_pos hmem, chiProd_constTuple hp hq hpq]

end OrbitEval

/-! ### Assembly: quadratic reciprocity via Veklych's proof -/

/-- **Quadratic reciprocity, proved by Veklych's method.** For distinct odd
primes `p` and `q`,
`legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))`. -/
theorem qr_veklych {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  have hmod : (legendreSym p (q : ℤ) : ZMod q)
      = (-1) ^ (p / 2 * (q / 2)) * (legendreSym q (p : ℤ) : ZMod q) :=
    (S_q_one_mod_orbit hp hq hpq).symm.trans (S_q_one_mod hp hq)
  have hsq1 : (legendreSym p (q : ℤ)) ^ 2 = 1 :=
    legendreSym.sq_one p (intCast_prime_ne_zero hpq)
  have hsqL : (legendreSym q (p : ℤ)) ^ 2 = 1 :=
    legendreSym.sq_one q (intCast_prime_ne_zero (p := q) (q := p) hpq.symm)
  have hsq2 : ((-1) ^ (p / 2 * (q / 2)) * legendreSym q (p : ℤ)) ^ 2 = 1 := by
    rw [mul_pow, hsqL, mul_one, ← pow_mul]
    exact Even.neg_one_pow ⟨p / 2 * (q / 2), by ring⟩
  have hmod' : (legendreSym p (q : ℤ) : ZMod q)
      = (((-1) ^ (p / 2 * (q / 2)) * legendreSym q (p : ℤ) : ℤ) : ZMod q) := by
    push_cast
    exact hmod
  have hEq : legendreSym p (q : ℤ)
      = (-1) ^ (p / 2 * (q / 2)) * legendreSym q (p : ℤ) :=
    eq_of_cast_zmod_eq_of_sq_eq_one hsq1 hsq2 hq hmod'
  calc legendreSym q p * legendreSym p q
      = legendreSym q p * ((-1) ^ (p / 2 * (q / 2)) * legendreSym q p) := by rw [hEq]
    _ = (-1) ^ (p / 2 * (q / 2)) * (legendreSym q p * legendreSym q p) := by ring
    _ = (-1) ^ (p / 2 * (q / 2)) := by rw [← pow_two, hsqL, mul_one]

#print axioms qr_veklych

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
  for name in [`qr_veklych] do
    let some ci := env.find? name | throwError s!"not found: {name}"
    match ci with
    | .thmInfo tv =>
      IO.println s!"{name}: proof-term Expr nodes (no sharing) = {countNodesF tv.value}"
    | _ => throwError s!"not a theorem: {name}"
