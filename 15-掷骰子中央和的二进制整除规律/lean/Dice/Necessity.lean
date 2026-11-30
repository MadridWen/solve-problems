import Dice.Binary
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open Polynomial Finset
open scoped BigOperators

namespace Dice

/-- Each allowed face occurs once in the single-die polynomial. -/
theorem die_coeff_of_lt {L j : ℕ} (hj : j < L) :
    (∑ k ∈ range L, (X : ℕ[X]) ^ k).coeff j = 1 := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · exact coeff_X_pow_self j
  · intro k _ hkj
    simp [coeff_X_pow, Ne.symm hkj]
  · intro hj'
    exact (hj' (mem_range.mpr hj)).elim

/-- If there are two dice, the first face determines the second uniquely. -/
theorem two_dice_middle (L : ℕ) (hL : 0 < L) :
    ((∑ j ∈ range L, (X : ℕ[X]) ^ j) ^ 2).coeff (L - 1) = L := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ _j ∈ range (L - 1 + 1), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [die_coeff_of_lt (L := L) (j := j) (by omega),
        die_coeff_of_lt (L := L) (j := L - 1 - j) (by omega), one_mul]
    _ = L := by simpa using (show L - 1 + 1 = L by omega)

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Already the valuation predicted for two dice forces a power-of-two
number of faces. In the even case, strip the final binary zero; for an odd
number of faces greater than one, its valuation is zero and its predecessor
has a positive digit sum. -/
theorem faces_power_of_two_dice (L : ℕ) (hL : 0 < L)
    (h : padicValNat 2 L = weight (L - 1)) : ∃ r : ℕ, L = 2 ^ r := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hone : L = 1
    · exact ⟨0, by simpa using hone⟩
    by_cases heven : 2 ∣ L
    · obtain ⟨k, rfl⟩ := heven
      have hk : 0 < k := by omega
      have hsub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hk.ne',
        padicValNat_self, hsub, weight_double_add_one] at h
      obtain ⟨r, hr⟩ := ih k (by omega) hk (by omega)
      exact ⟨r + 1, by rw [hr, pow_succ, Nat.mul_comm]⟩
    · have hzero := padicValNat.eq_zero_of_not_dvd heven
      have hpos := weight_pos (n := L - 1) (by omega)
      omega

/-- Necessity in the classification, obtained by specializing to two dice. -/
theorem faces_power_of_law (L : ℕ) (hL : 0 < L)
    (h : ∀ m : ℕ, padicValNat 2
      (((∑ j ∈ range L, (X : ℕ[X]) ^ j) ^ (2*m)).coeff ((L-1)*m)) =
        weight ((L-1)*m)) : ∃ r : ℕ, L = 2^r := by
  apply faces_power_of_two_dice L hL
  simpa only [Nat.mul_one, two_dice_middle L hL] using h 1

end Dice
