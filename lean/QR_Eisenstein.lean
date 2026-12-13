import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

/-!
# Quadratic reciprocity via Eisenstein's lemma (alternative proof)

This file proves the law of quadratic reciprocity for distinct odd primes
using only:
* `ZMod.eisenstein_lemma` (Eisenstein's lemma), and
* `ZMod.sum_mul_div_add_sum_mul_div_eq_mul` (lattice-point counting).

It imports only `Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas`,
which in turn imports only `Mathlib.NumberTheory.LegendreSymbol.Basic`.
The Mathlib theorem `legendreSym.quadratic_reciprocity` lives in
`Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`, which is *not*
imported here, so that theorem is not even present in the environment:
the proof below cannot refer to it, directly or indirectly.
-/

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

#print axioms qr_eisenstein
