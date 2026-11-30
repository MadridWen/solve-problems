import Dice.Gamma
import Dice.Necessity
import Dice.Outcomes
import Dice.Transfer

/-! # Classifying the face counts with the central binary valuation law

The count is the middle coefficient over the natural numbers of the ordinary
dice generating polynomial. Faces are numbered from zero and outcomes are ordered.
The implication from the gamma expansion to the valuation specializes the
Apache-2.0 argument credited in Dice.Basic and Dice.Transfer.
-/

open Finset Polynomial

namespace Dice

/-- Number of ordered rolls of 2*m L-faced dice whose total is (L-1)*m. -/
noncomputable def centralCount (L m : ℕ) : ℕ :=
  (((∑ j ∈ range L, (X : ℕ[X]) ^ j) ^ (2 * m)).coeff ((L - 1) * m))

private def gammaCoeff (d i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i * ((d - i).choose i : ℤ)

private noncomputable def gammaPoly (d : ℕ) : ℤ[X] :=
  ∑ i ∈ range (d / 2 + 1), monomial i (gammaCoeff d i)

private theorem gammaPoly_coeff (d j : ℕ) :
    (gammaPoly d).coeff j = if j < d / 2 + 1 then gammaCoeff d j else 0 := by
  simp only [gammaPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

private theorem gammaPoly_degree (d : ℕ) : (gammaPoly d).natDegree ≤ d / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  simp [gammaPoly_coeff, show ¬ j < d / 2 + 1 by omega]

private theorem gammaPoly_zero (d : ℕ) : (gammaPoly d).coeff 0 = 1 := by
  simp [gammaPoly_coeff, gammaCoeff]

private theorem gammaPoly_weak (r j : ℕ) :
    (2 : ℤ) ^ weight j ∣ (gammaPoly (2 ^ r - 1)).coeff j := by
  rw [gammaPoly_coeff]
  split
  next h => exact gamma_dvd r j (by omega)
  next => exact dvd_zero _

private theorem geometric_as_lift (d : ℕ) :
    (∑ j ∈ range (d + 1), (X : ℤ[X]) ^ j) =
      (1 + X) ^ (d % 2) * lift (d / 2) (gammaPoly d) := by
  rw [geom_gamma, lift_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : d - 2*j = 2*(d/2-j) + d%2 := by omega
  rw [gammaPoly_coeff, ite_eq_left hj', he, pow_add]
  simp only [gammaCoeff]
  ring

private theorem geometric_square (d : ℕ) :
    (∑ j ∈ range (d + 1), (X : ℤ[X]) ^ j) ^ 2 =
      lift d (gammaPoly d ^ 2) := by
  have hd : (gammaPoly d ^ 2).natDegree ≤ (d / 2) * 2 := by
    simpa [Nat.mul_comm] using natDegree_pow_le_of_le 2 (gammaPoly_degree d)
  have hl := lift_pow (gammaPoly_degree d) 2
  rw [geometric_as_lift, mul_pow]
  by_cases he : d % 2 = 0
  · rw [he, pow_zero, one_pow, one_mul, ← hl]
    congr 1
    omega
  · have ho : d % 2 = 1 := by omega
    have hd' : d = d/2*2 + 1 := by omega
    rw [ho, pow_one, ← hl]
    conv_rhs => arg 1; rw [hd']
    rw [lift_pad _ _ hd]

/-- All powers of two satisfy the law, including one face and the empty roll. -/
theorem central_valuation_powTwo (r m : ℕ) :
    0 < centralCount (2 ^ r) m ∧
    padicValNat 2 (centralCount (2 ^ r) m) = weight ((2 ^ r - 1) * m) := by
  let d : ℕ := 2 ^ r - 1
  have hf : (gammaPoly d ^ 2).natDegree ≤ d :=
    (show (gammaPoly d ^ 2).natDegree ≤ (d/2)*2 from by
      simpa [Nat.mul_comm] using natDegree_pow_le_of_le 2 (gammaPoly_degree d)).trans (by omega)
  have hs : Strong ((gammaPoly d ^ 2) ^ m) :=
    strong_pow (strong_square (gammaPoly d) (gammaPoly_weak r)) m
  have hc : ((gammaPoly d ^ 2) ^ m).coeff 0 = 1 := by
    change Polynomial.constantCoeff ((gammaPoly d ^ 2) ^ m) = 1
    simp [map_pow, show Polynomial.constantCoeff (gammaPoly d) = 1 from gammaPoly_zero d]
  apply valuation_of_lift (d*m) _ _ hc hs
  let natToInt : ℕ →+* ℤ := Nat.castRingHom ℤ
  change natToInt (((∑ j ∈ range (2^r), (X : ℕ[X])^j) ^ (2*m)).coeff (d*m)) = _
  rw [← coeff_map]
  simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_X]
  have hfaces : 2 ^ r = d + 1 := by
    have hp := Nat.two_pow_pos r
    dsimp [d]
    omega
  rw [hfaces, pow_mul, geometric_square, ← lift_pow hf]

/-- The complete classification. All positive face counts and every m are quantified. -/
theorem central_valuation_iff (L : ℕ) (hL : 0 < L) :
    (∀ m : ℕ, padicValNat 2 (centralCount L m) = (Nat.digits 2 ((L-1)*m)).sum)
      ↔ ∃ r : ℕ, L = 2 ^ r := by
  constructor
  · exact faces_power_of_law L hL
  · rintro ⟨r, rfl⟩ m
    exact (central_valuation_powTwo r m).2

/-- The same classification for the cardinality of the set of actual ordered rolls. -/
theorem roll_valuation_iff (L : ℕ) (hL : 0 < L) :
    (∀ m : ℕ, padicValNat 2 (rollCount L (2*m) ((L-1)*m)) =
      (Nat.digits 2 ((L-1)*m)).sum) ↔ ∃ r : ℕ, L = 2 ^ r := by
  simpa only [centralCount, coeff_eq_rollCount] using central_valuation_iff L hL

end Dice

#print axioms Dice.roll_valuation_iff
#print axioms Dice.coeff_eq_rollCount
#print axioms Dice.central_valuation_iff
#print axioms Dice.central_valuation_powTwo
