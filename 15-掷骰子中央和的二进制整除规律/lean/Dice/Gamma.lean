import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! The change of basis for an arbitrary geometric polynomial, by Pascal's identity. -/

open Finset Polynomial

namespace Dice

/-- The signed binomial term in the degree-`d` change of basis. -/
noncomputable def gammaTerm (d i : ℕ) : ℤ[X] :=
  C ((-1 : ℤ) ^ i * ((d - i).choose i : ℤ)) * X ^ i * (1 + X) ^ (d - 2 * i)

private theorem term_zero {d i : ℕ} (h : d < 2 * i) : gammaTerm d i = 0 := by
  simp [gammaTerm, Nat.choose_eq_zero_of_lt (show d - i < i by omega)]

private theorem term_first (d : ℕ) : gammaTerm d 0 = (1 + X) ^ d := by simp [gammaTerm]

private theorem term_step (d i : ℕ) :
    gammaTerm (d + 2) (i + 1) =
      (1 + X) * gammaTerm (d + 1) (i + 1) - X * gammaTerm d i := by
  by_cases h : 2 * (i + 1) ≤ d + 1
  · have ha : d + 2 - (i + 1) = (d-i) + 1 := by omega
    have hb : d + 1 - (i + 1) = d-i := by omega
    have he : d + 2 - 2*(i+1) = (d+1-2*(i+1)) + 1 := by omega
    have hf : d - 2*i = (d+1-2*(i+1)) + 1 := by omega
    simp only [gammaTerm, ha, hb, he, hf, Nat.choose_succ_succ', Nat.cast_add,
      map_mul, map_pow, map_neg, map_one, map_add, pow_succ]
    ring
  · by_cases hb : d = 2 * i
    · subst d
      rw [term_zero (show 2*i+1 < 2*(i+1) by omega)]
      have h1 : 2*i+2-(i+1) = i+1 := by omega
      have h2 : 2*i-i = i := by omega
      have h3 : 2*i+2-2*(i+1) = 0 := by omega
      simp only [gammaTerm, h1, h2, h3, Nat.sub_self, Nat.choose_self, Nat.cast_one,
        mul_one, pow_zero, mul_zero, zero_sub, map_mul, map_pow, map_neg, map_one, pow_succ]
      ring
    · rw [term_zero (show d+2 < 2*(i+1) by omega),
          term_zero (show d+1 < 2*(i+1) by omega), term_zero (show d < 2*i by omega)]
      ring

private noncomputable def fullExpansion (d : ℕ) : ℤ[X] :=
  ∑ i ∈ range (d+1), gammaTerm d i

private theorem expansion_step (d : ℕ) :
    fullExpansion (d+2) = (1+X) * fullExpansion (d+1) - X * fullExpansion d := by
  have hb : (∑ i ∈ range (d+2), gammaTerm (d+1) (i+1)) + gammaTerm (d+1) 0 =
      fullExpansion (d+1) := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [term_zero (show d+1 < 2*(d+2) by omega), add_zero, fullExpansion]
  have ha : (∑ i ∈ range (d+2), gammaTerm d i) = fullExpansion d := by
    rw [Finset.sum_range_succ]
    simp only [term_zero (show d < 2*(d+1) by omega), add_zero, fullExpansion]
  rw [show fullExpansion (d+2) =
    (∑ i ∈ range (d+2), gammaTerm (d+2) (i+1)) + gammaTerm (d+2) 0
    from Finset.sum_range_succ' _ _]
  simp only [term_step, Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
  rw [← hb, term_first, term_first, pow_succ (1 + (X : ℤ[X])) (d+1)]
  ring

private noncomputable def geomSum (d : ℕ) : ℤ[X] :=
  ∑ j ∈ range (d+1), (X : ℤ[X]) ^ j

private theorem geom_step (d : ℕ) :
    geomSum (d+2) = (1+X) * geomSum (d+1) - X * geomSum d := by
  have hs (n : ℕ) : geomSum (n+1) = geomSum n + X^(n+1) :=
    Finset.sum_range_succ _ _
  rw [hs (d+1), hs d, pow_succ X (d+1)]
  ring

private theorem geom_full : ∀ d : ℕ, geomSum d = fullExpansion d
  | 0 => by simp [geomSum, fullExpansion, gammaTerm]
  | 1 => by simp [geomSum, fullExpansion, Finset.sum_range_succ, gammaTerm, add_comm]
  | d+2 => by rw [geom_step, expansion_step, geom_full d, geom_full (d+1)]

/-- Change the geometric sum of degree `d` to the basis
`X^i (1+X)^(d-2i)`. All terms outside the displayed range vanish. -/
theorem geom_gamma (d : ℕ) :
    (∑ j ∈ range (d+1), (X : ℤ[X]) ^ j) =
    ∑ i ∈ range (d/2+1), C ((-1 : ℤ)^i * ((d-i).choose i : ℤ)) *
      X^i * (1+X)^(d-2*i) := by
  change geomSum d = ∑ i ∈ range (d/2+1), gammaTerm d i
  rw [geom_full, fullExpansion]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  exact term_zero (by simp only [mem_range] at hi; omega)

end Dice
