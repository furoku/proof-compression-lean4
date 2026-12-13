import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Nat.Factors

/-!
# Quadratic reciprocity for the Jacobi symbol, via Eisenstein's lemma

This file rebuilds the theory of the Jacobi symbol and its quadratic
reciprocity law *without* importing
`Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` or
`Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`
(and without any Gauss-sum module).  The only Legendre-symbol inputs are

* `Mathlib.NumberTheory.LegendreSymbol.Basic` (the definition of
  `legendreSym`, Euler's criterion, multiplicativity, the `(-1)` law),
* `Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas`
  (Gauss's and Eisenstein's lemmas and lattice-point counting),
* `Mathlib.NumberTheory.LegendreSymbol.ZModChar` (the characters `χ₄`, `χ₈`),
* `Mathlib.Data.Nat.Factors` (prime factorisation lists).

In particular, Mathlib's `legendreSym.quadratic_reciprocity` is not available
in this environment.  The Legendre-symbol reciprocity used below is
`qr_eisenstein`, proved here from Eisenstein's lemma (the proof is copied
from `QR_Eisenstein.lean`), and the supplementary law for `2` is proved
from Gauss's lemma by a direct counting argument
(`legendreSym_at_twoE`), since Mathlib's `legendreSym.at_two` lives in the
forbidden `QuadraticReciprocity` file.
-/

/-! ### Legendre-symbol reciprocity via Eisenstein's lemma (copied) -/

/-- **The Law of Quadratic Reciprocity** (Eisenstein route):
if `p` and `q` are distinct odd primes, then
`(q / p) * (p / q) = (-1)^((p-1)(q-1)/4)`, written with natural division
as in Mathlib's own statement. -/
theorem qr_eisenstein {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  have hpodd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  have hqodd : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq
  have hq0 : (q : ZMod p) ≠ 0 := ZMod.prime_ne_zero p q hpq
  have hp0 : (p : ZMod q) ≠ 0 := ZMod.prime_ne_zero q p hpq.symm
  have e1 := ZMod.eisenstein_lemma (p := p) (a := q) hp hqodd hq0
  have e2 := ZMod.eisenstein_lemma (p := q) (a := p) hq hpodd hp0
  have hsum := ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q hq0
  have hsum' :
      (∑ x ∈ Finset.Ico 1 (q / 2).succ, x * p / q) +
        (∑ x ∈ Finset.Ico 1 (p / 2).succ, x * q / p) =
      p / 2 * (q / 2) := by
    rw [add_comm]
    exact hsum
  rw [e2, e1, ← pow_add, hsum']

/-- The ratio form of quadratic reciprocity for Legendre symbols,
including the case `p = q` (where both sides are `0`):
`legendreSym q p = (-1) ^ (p / 2 * (q / 2)) * legendreSym p q`.
Derived from `qr_eisenstein`; this replaces Mathlib's
`legendreSym.quadratic_reciprocity'`. -/
theorem legendreSymE_reciprocity' {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q p = (-1) ^ (p / 2 * (q / 2)) * legendreSym p q := by
  rcases eq_or_ne p q with rfl | hpq
  · have h0 : legendreSym p (p : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff]
      exact_mod_cast ZMod.natCast_self p
    rw [h0, mul_zero]
  · have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
      exact_mod_cast ZMod.prime_ne_zero p q hpq
    have hsq : legendreSym p (q : ℤ) ^ 2 = 1 := legendreSym.sq_one p hne
    have hprod := qr_eisenstein hp hq hpq
    calc legendreSym q p
        = legendreSym q p * (legendreSym p (q : ℤ) ^ 2) := by rw [hsq, mul_one]
      _ = (legendreSym q p * legendreSym p (q : ℤ)) * legendreSym p (q : ℤ) := by
          rw [pow_two, mul_assoc]
      _ = (-1) ^ (p / 2 * (q / 2)) * legendreSym p q := by rw [hprod]

/-! ### The Jacobi symbol, rebuilt -/

/-- The Jacobi symbol of `a` and `b`, defined exactly as in Mathlib:
the product of the Legendre symbols `legendreSym p a` over the prime
factors `p` of `b`, counted with multiplicity. -/
def jacobiSymE (a : ℤ) (b : ℕ) : ℤ :=
  (b.primeFactorsList.pmap (fun p pp => @legendreSym p ⟨pp⟩ a) fun _ pf =>
    Nat.prime_of_mem_primeFactorsList pf).prod

namespace jacobiSymE

/-- The symbol `J(a | 0)` has the value `1`. -/
theorem zero_right (a : ℤ) : jacobiSymE a 0 = 1 := by
  simp only [jacobiSymE, Nat.primeFactorsList_zero, List.prod_nil, List.pmap]

/-- The symbol `J(a | 1)` has the value `1`. -/
theorem one_right (a : ℤ) : jacobiSymE a 1 = 1 := by
  simp only [jacobiSymE, Nat.primeFactorsList_one, List.prod_nil, List.pmap]

/-- The Legendre symbol agrees with the Jacobi symbol at a prime. -/
theorem legendreSym.to_jacobiSymE (p : ℕ) [fp : Fact p.Prime] (a : ℤ) :
    legendreSym p a = jacobiSymE a p := by
  simp only [jacobiSymE, Nat.primeFactorsList_prime fp.1, List.prod_cons, List.prod_nil,
    mul_one, List.pmap]

/-- The Jacobi symbol is multiplicative in its second argument. -/
theorem mul_right' (a : ℤ) {b₁ b₂ : ℕ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    jacobiSymE a (b₁ * b₂) = jacobiSymE a b₁ * jacobiSymE a b₂ := by
  rw [jacobiSymE, ((Nat.perm_primeFactorsList_mul hb₁ hb₂).pmap _).prod_eq,
    List.pmap_append, List.prod_append]
  pick_goal 2
  · exact fun p hp =>
      (List.mem_append.mp hp).elim Nat.prime_of_mem_primeFactorsList
        Nat.prime_of_mem_primeFactorsList
  · rfl

/-- The Jacobi symbol is multiplicative in its second argument. -/
theorem mul_right (a : ℤ) (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂] :
    jacobiSymE a (b₁ * b₂) = jacobiSymE a b₁ * jacobiSymE a b₂ :=
  mul_right' a (NeZero.ne b₁) (NeZero.ne b₂)

/-- The symbol `J(1 | b)` has the value `1`. -/
theorem one_left (b : ℕ) : jacobiSymE 1 b = 1 :=
  List.prod_eq_one fun z hz => by
    let ⟨p, hp, he⟩ := List.mem_pmap.1 hz
    rw [← he, legendreSym.at_one]

/-- The Jacobi symbol is multiplicative in its first argument. -/
theorem mul_left (a₁ a₂ : ℤ) (b : ℕ) :
    jacobiSymE (a₁ * a₂) b = jacobiSymE a₁ b * jacobiSymE a₂ b := by
  simp_rw [jacobiSymE, List.pmap_eq_map_attach, legendreSym.mul]
  exact List.prod_map_mul (l := (Nat.primeFactorsList b).attach)
    (f := fun x ↦ @legendreSym x { out := Nat.prime_of_mem_primeFactorsList x.2 } a₁)
    (g := fun x ↦ @legendreSym x { out := Nat.prime_of_mem_primeFactorsList x.2 } a₂)

/-- If `χ` is a multiplicative function such that `J(a | p) = χ p` for all
odd primes `p`, then `J(a | b)` equals `χ b` for all odd natural numbers `b`.
This is the induction principle that reduces Jacobi-symbol identities to
prime moduli. -/
theorem value_at (a : ℤ) {R : Type*} [Semiring R] (χ : R →* ℤ)
    (hp : ∀ (p : ℕ) (pp : p.Prime), p ≠ 2 → @legendreSym p ⟨pp⟩ a = χ p) {b : ℕ}
    (hb : Odd b) :
    jacobiSymE a b = χ b := by
  conv_rhs => rw [← Nat.prod_primeFactorsList hb.pos.ne', Nat.cast_list_prod,
    map_list_prod χ]
  rw [jacobiSymE, List.map_map, ← List.pmap_eq_map
    fun _ => Nat.prime_of_mem_primeFactorsList]
  congr 1; apply List.pmap_congr_left
  exact fun p h pp _ => hp p pp (hb.ne_two_of_dvd_nat <| Nat.dvd_of_mem_primeFactorsList h)

/-- If `b` is odd, then `J(-1 | b)` is given by `χ₄ b`.
Uses only `legendreSym.at_neg_one` from `Basic`. -/
theorem at_neg_one {b : ℕ} (hb : Odd b) : jacobiSymE (-1) b = ZMod.χ₄ b :=
  value_at (-1) ZMod.χ₄.toMonoidHom (fun p pp => @legendreSym.at_neg_one p ⟨pp⟩) hb

end jacobiSymE

/-! ### The sign factor `qrSign` -/

/-- The bi-multiplicative sign in the law of quadratic reciprocity,
defined as in Mathlib via `χ₄` and the Jacobi symbol. -/
def qrSignE (m n : ℕ) : ℤ :=
  jacobiSymE (ZMod.χ₄ m) n

namespace qrSignE

/-- We can express `qrSignE m n` as a power of `-1` when `m` and `n` are odd. -/
theorem neg_one_pow {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    qrSignE m n = (-1) ^ (m / 2 * (n / 2)) := by
  rw [qrSignE, pow_mul, ← ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm)]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, jacobiSymE.one_left, one_pow]
  · rw [ZMod.χ₄_nat_three_mod_four h, ← ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn),
      jacobiSymE.at_neg_one hn]

/-- When `m` and `n` are odd, then the square of `qrSignE m n` is `1`. -/
theorem sq_eq_one {m n : ℕ} (hm : Odd m) (hn : Odd n) : qrSignE m n ^ 2 = 1 := by
  rw [neg_one_pow hm hn, ← pow_mul, mul_comm (m / 2 * (n / 2)) 2, pow_mul]
  simp

/-- `qrSignE` is multiplicative in the first argument. -/
theorem mul_left (m₁ m₂ n : ℕ) :
    qrSignE (m₁ * m₂) n = qrSignE m₁ n * qrSignE m₂ n := by
  simp_rw [qrSignE, Nat.cast_mul, map_mul, jacobiSymE.mul_left]

/-- `qrSignE` is multiplicative in the second argument. -/
theorem mul_right (m n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    qrSignE m (n₁ * n₂) = qrSignE m n₁ * qrSignE m n₂ :=
  jacobiSymE.mul_right (ZMod.χ₄ m) n₁ n₂

/-- `qrSignE` is symmetric when both arguments are odd. -/
protected theorem symm {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    qrSignE m n = qrSignE n m := by
  rw [neg_one_pow hm hn, neg_one_pow hn hm, mul_comm (m / 2)]

/-- We can move `qrSignE m n` from one side of an equality to the other
when `m` and `n` are odd. -/
theorem eq_iff_eq {m n : ℕ} (hm : Odd m) (hn : Odd n) (x y : ℤ) :
    qrSignE m n * x = y ↔ x = qrSignE m n * y := by
  refine
      ⟨fun h' =>
        let h := h'.symm
        ?_,
        fun h => ?_⟩ <;>
    rw [h, ← mul_assoc, ← pow_two, sq_eq_one hm hn, one_mul]

end qrSignE

namespace jacobiSymE

/-- The **Law of Quadratic Reciprocity for the Jacobi symbol**,
version with `qrSignE`. -/
theorem quadratic_reciprocity' {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    jacobiSymE a b = qrSignE b a * jacobiSymE b a := by
  -- define the right-hand side for fixed `a` as a `ℕ →* ℤ`
  let rhs : ℕ → ℕ →* ℤ := fun a =>
    { toFun := fun x => qrSignE x a * jacobiSymE x a
      map_one' := by
        convert ← mul_one (M := ℤ) _; (on_goal 1 => symm); all_goals apply one_left
      map_mul' := fun x y => by
        simp_rw [qrSignE.mul_left x y a, Nat.cast_mul, mul_left, mul_mul_mul_comm] }
  have rhs_apply : ∀ a b : ℕ, rhs a b = qrSignE b a * jacobiSymE b a := fun a b => rfl
  refine value_at a (rhs a) (fun p pp hp => Eq.symm ?_) hb
  have hpo := pp.eq_two_or_odd'.resolve_left hp
  rw [@legendreSym.to_jacobiSymE p ⟨pp⟩, rhs_apply, Nat.cast_id,
    qrSignE.eq_iff_eq hpo ha, qrSignE.symm hpo ha]
  refine value_at p (rhs p) (fun q pq hq => ?_) ha
  have hqo := pq.eq_two_or_odd'.resolve_left hq
  rw [rhs_apply, Nat.cast_id, ← @legendreSym.to_jacobiSymE p ⟨pp⟩, qrSignE.symm hqo hpo,
    qrSignE.neg_one_pow hpo hqo, @legendreSymE_reciprocity' p q ⟨pp⟩ ⟨pq⟩ hp hq]

/-- The **Law of Quadratic Reciprocity for the Jacobi symbol**:
for odd natural numbers `a` and `b`,
`J(a | b) = (-1) ^ (a / 2 * (b / 2)) * J(b | a)`.
This is the same mathematical content as Mathlib's
`jacobiSym.quadratic_reciprocity`, proved here without it. -/
theorem quadratic_reciprocity {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    jacobiSymE a b = (-1) ^ (a / 2 * (b / 2)) * jacobiSymE b a := by
  rw [← qrSignE.neg_one_pow ha hb, qrSignE.symm ha hb, quadratic_reciprocity' ha hb]

/-- Quadratic reciprocity, `1 mod 4` case. -/
theorem quadratic_reciprocity_one_mod_four {a b : ℕ} (ha : a % 4 = 1) (hb : Odd b) :
    jacobiSymE a b = jacobiSymE b a := by
  rw [quadratic_reciprocity (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one ha)) hb,
    pow_mul, ZMod.neg_one_pow_div_two_of_one_mod_four ha, one_pow, one_mul]

/-- Quadratic reciprocity, `3 mod 4` case. -/
theorem quadratic_reciprocity_three_mod_four {a b : ℕ} (ha : a % 4 = 3)
    (hb : b % 4 = 3) :
    jacobiSymE a b = -jacobiSymE b a := by
  have ha' : Odd a := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three ha)
  have hb' : Odd b := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hb)
  rw [quadratic_reciprocity ha' hb', pow_mul,
    ZMod.neg_one_pow_div_two_of_three_mod_four ha,
    ZMod.neg_one_pow_div_two_of_three_mod_four hb, neg_one_mul]

end jacobiSymE

/-! ### The supplementary law for `2`, proved from Gauss's lemma -/

/-- The Legendre symbol at `2`: for an odd prime `p`,
`legendreSym p 2 = χ₈ p`.

Proof: by Gauss's lemma, `legendreSym p 2 = (-1)^N`, where `N` counts the
`x ∈ [1, p/2]` with `(2x mod p) > p/2`.  Since `2x < p` for such `x`, we have
`(2x mod p) = 2x`, so the condition is `x > p/4` and `N = p/2 - p/4`.
The parity of `p/2 - p/4` depends only on `p % 8`, and a case check against
`ZMod.χ₈_nat_eq_if_mod_eight` finishes the proof.

This replaces Mathlib's `legendreSym.at_two`, which lives in the forbidden
`QuadraticReciprocity` file. -/
theorem legendreSym_at_twoE {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = ZMod.χ₈ p := by
  have hpp : p.Prime := Fact.out
  have hpodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hpp).mpr hp
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h' : p ∣ 2 := by exact_mod_cast h
    rcases (Nat.dvd_prime Nat.prime_two).mp h' with h1 | h2
    · exact hpp.ne_one h1
    · exact hp h2
  have hset : {x ∈ Finset.Ico 1 (p / 2).succ | p / 2 < ((2 : ℤ) * x.cast : ZMod p).val}
      = Finset.Ico (p / 4).succ (p / 2).succ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.succ_le_iff]
    have hx2 : x ≤ p / 2 → 2 * x < p := by
      intro hx
      have h1 : 2 * (p / 2) = p - 1 := by omega
      have h2 : 2 * x ≤ 2 * (p / 2) := by omega
      omega
    have hval : x ≤ p / 2 → ((2 : ℤ) * x.cast : ZMod p).val = 2 * x := by
      intro hx
      have hcast : ((2 : ℤ) * x.cast : ZMod p) = ((2 * x : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [hcast, ZMod.val_cast_of_lt (hx2 hx)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx : x ≤ p / 2 := by omega
      rw [hval hx] at h3
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have hx : x ≤ p / 2 := by omega
      refine ⟨⟨by omega, h2⟩, ?_⟩
      rw [hval hx]
      omega
  have hcard : (Finset.Ico (p / 4).succ (p / 2).succ).card = p / 2 - p / 4 := by
    rw [Nat.card_Ico]
    omega
  rw [ZMod.gauss_lemma hp h2ne, hset, hcard, ZMod.χ₈_nat_eq_if_mod_eight]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h2' : ¬p % 2 = 0 := by omega
  rcases h8 with h | h | h | h
  · have hexp : p / 2 - p / 4 = 2 * (p / 8) := by omega
    rw [if_neg h2', if_pos (Or.inl h), hexp, pow_mul]
    simp
  · have hexp : p / 2 - p / 4 = 2 * (p / 8) + 1 := by omega
    rw [if_neg h2', if_neg (by omega), hexp, pow_succ, pow_mul]
    simp
  · have hexp : p / 2 - p / 4 = 2 * (p / 8) + 1 := by omega
    rw [if_neg h2', if_neg (by omega), hexp, pow_succ, pow_mul]
    simp
  · have hexp : p / 2 - p / 4 = 2 * (p / 8 + 1) := by omega
    rw [if_neg h2', if_pos (Or.inr h), hexp, pow_mul]
    simp

namespace jacobiSymE

/-- If `b` is odd, then `J(2 | b)` is given by `χ₈ b`. -/
theorem at_two {b : ℕ} (hb : Odd b) : jacobiSymE 2 b = ZMod.χ₈ b :=
  value_at 2 ZMod.χ₈.toMonoidHom (fun p pp hp => @legendreSym_at_twoE p ⟨pp⟩ hp) hb

/-- If `b` is odd, then `J(-2 | b)` is given by `χ₈' b`. -/
theorem at_neg_two {b : ℕ} (hb : Odd b) : jacobiSymE (-2) b = ZMod.χ₈' b := by
  apply value_at (-2) ZMod.χ₈'.toMonoidHom _ hb
  intro p pp hp
  haveI : Fact p.Prime := ⟨pp⟩
  have h1 : legendreSym p (-2) = ZMod.χ₄ p * legendreSym p 2 :=
    legendreSym.at_neg hp 2
  have h2 : legendreSym p 2 = ZMod.χ₈ p := @legendreSym_at_twoE p ⟨pp⟩ hp
  have h3 : ZMod.χ₈' p = ZMod.χ₄ p * ZMod.χ₈ p := by
    have h := ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (p : ℤ)
    exact_mod_cast h
  rw [h1, h2]
  exact h3.symm

end jacobiSymE

#print axioms qr_eisenstein
#print axioms legendreSymE_reciprocity'
#print axioms jacobiSymE.quadratic_reciprocity
#print axioms jacobiSymE.quadratic_reciprocity'
#print axioms legendreSym_at_twoE
#print axioms jacobiSymE.at_two
#print axioms jacobiSymE.at_neg_one
#print axioms jacobiSymE.at_neg_two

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
  for name in [`jacobiSymE.quadratic_reciprocity, `legendreSym_at_twoE] do
    let some ci := env.find? name | throwError s!"not found: {name}"
    match ci with
    | .thmInfo tv =>
      IO.println s!"{name}: proof-term Expr nodes (no sharing) = {countNodesF tv.value}"
    | _ => throwError s!"not a theorem: {name}"
