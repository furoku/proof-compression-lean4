import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

/-! Measurement-only file (not part of the verified proof):
    counts the elaborated proof-term size (Expr nodes, without sharing)
    of Mathlib's `legendreSym.quadratic_reciprocity` and of a copy of
    `qr_eisenstein` whose proof script is identical to QR_Eisenstein.lean. -/

theorem qr_eisenstein_copy {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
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

open Lean in
partial def countNodes : Expr → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .mvar _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .app f a => countNodes f + countNodes a + 1
  | .lam _ t b _ => countNodes t + countNodes b + 1
  | .forallE _ t b _ => countNodes t + countNodes b + 1
  | .letE _ t v b _ => countNodes t + countNodes v + countNodes b + 1
  | .lit _ => 1
  | .mdata _ e => countNodes e + 1
  | .proj _ _ e => countNodes e + 1

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for name in [`legendreSym.quadratic_reciprocity, `qr_eisenstein_copy] do
    let some ci := env.find? name | throwError s!"not found: {name}"
    match ci with
    | .thmInfo tv =>
      IO.println s!"{name}: proof-term Expr nodes (no sharing) = {countNodes tv.value}"
    | _ => throwError s!"not a theorem: {name}"
