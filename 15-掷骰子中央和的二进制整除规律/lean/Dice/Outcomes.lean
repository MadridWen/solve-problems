import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! The literal number of ordered rolls with a given total. -/

open Polynomial Finset

namespace Dice

/-- Ordered rolls of `n` dice with faces `0,...,L-1` that add up to `k`. -/
def rollCount (L n k : ℕ) : ℕ :=
  (univ.filter (fun roll : Fin n → Fin L => (∑ i, (roll i).val) = k)).card

theorem coeff_eq_rollCount (L n k : ℕ) :
    (((∑ j ∈ range L, (X : ℕ[X]) ^ j) ^ n).coeff k) = rollCount L n k := by
  classical
  have h : (∑ j ∈ range L, (X : ℕ[X]) ^ j) ^ n =
      ∑ f : Fin n → Fin L, X ^ (∑ i, (f i).val) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (X : ℕ[X]) ^ j), Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro f _
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [h, finsetSum_coeff, rollCount, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp [coeff_X_pow, eq_comm]

end Dice
