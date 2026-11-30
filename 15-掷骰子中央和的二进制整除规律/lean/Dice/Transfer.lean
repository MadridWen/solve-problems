/-
Adapted from the-omega-institute/trureturing, commit
6e3d2cfaaf8705df1c20186e0d164e3336e69d12, file
D5/S3/Combinatorics/BinomialBases/HussainA402341CentralCoefficientValuation.lean.
Licensed under Apache-2.0; see LICENSE-Apache-2.0. Changes for this project:
expose general lemmas and use them for arbitrary dice face counts.
-/
import Dice.Basic
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped BigOperators Nat

namespace Dice

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A polynomial whose positive coefficients have one extra factor of two. -/
def Strong (f : ℤ[X]) : Prop := ∀ j : ℕ, 0 < j → (2 : ℤ) ^ (1 + weight j) ∣ f.coeff j

/-- The square of a polynomial with the digit-sum divisibility has the extra factor. -/
theorem strong_square (f : ℤ[X]) (hf : ∀ j : ℕ, (2 : ℤ) ^ weight j ∣ f.coeff j) :
    Strong (f ^ 2) := by
  intro j hj
  rw [pow_two, coeff_mul]
  let term (p : ℕ × ℕ) : ℤ := f.coeff p.1 * f.coeff p.2
  let paired (p : ℕ × ℕ) : ℤ :=
    if p.1 < p.2 then 2 * term p else if p.1 = p.2 then term p else 0
  have hsplit : ∀ p : ℕ × ℕ, paired p + paired p.swap = term p + term p := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [paired, term, h, h.ne', h.not_gt, two_mul]
    · simp [paired, term, h]
    · simp [paired, term, h, h.ne', h.not_gt, two_mul, mul_comm]
  have hsum : (∑ p ∈ antidiagonal j, paired p) = ∑ p ∈ antidiagonal j, term p := by
    have h := Finset.sum_congr (rfl : antidiagonal j = antidiagonal j)
      (fun p _ => hsplit p)
    simp only [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap] at h
    omega
  change (2 : ℤ) ^ (1 + weight j) ∣ ∑ p ∈ antidiagonal j, term p
  rw [← hsum]
  apply Finset.dvd_sum
  intro p hp
  have hdeg : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
  have hproduct : (2 : ℤ) ^ (weight p.1 + weight p.2) ∣ term p := by
    rw [pow_add]
    exact mul_dvd_mul (hf p.1) (hf p.2)
  by_cases hlt : p.1 < p.2
  · rw [show paired p = 2 * term p by simp [paired, hlt]]
    have hle : weight j ≤ weight p.1 + weight p.2 := by
      simpa [hdeg] using weight_add_le p.1 p.2
    refine (int_pow_dvd_of_le (Nat.add_le_add_left hle 1)).trans ?_
    rw [pow_add, pow_one]
    exact mul_dvd_mul_left 2 hproduct
  by_cases heq : p.1 = p.2
  · rw [show paired p = term p by simp [paired, heq]]
    refine (int_pow_dvd_of_le ?_).trans hproduct
    have hj' : 2 * p.1 = j := by omega
    have hw : weight j = weight p.1 := by rw [← hj', weight_double]
    have hpos := weight_pos (n := p.1) (by omega)
    have hweights := congrArg weight heq
    omega
  · simp [paired, hlt, heq]

theorem strong_mul {f g : ℤ[X]} (hf : Strong f) (hg : Strong g) : Strong (f * g) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro p hp
  have hdeg : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
  by_cases ha : p.1 = 0
  · have hb : p.2 = j := by omega
    rw [ha, hb]
    exact dvd_mul_of_dvd_right (hg j hj) _
  by_cases hb : p.2 = 0
  · have ha' : p.1 = j := by omega
    rw [ha', hb]
    exact dvd_mul_of_dvd_left (hf j hj) _
  have hle : 1 + weight j ≤ (1 + weight p.1) + (1 + weight p.2) := by
    have := weight_add_le p.1 p.2
    rw [hdeg] at this
    omega
  apply dvd_trans (int_pow_dvd_of_le hle)
  rw [pow_add]
  exact mul_dvd_mul (hf _ (Nat.pos_of_ne_zero ha)) (hg _ (Nat.pos_of_ne_zero hb))

theorem strong_pow {f : ℤ[X]} (hf : Strong f) (k : ℕ) : Strong (f ^ k) := by
  induction k with
  | zero =>
    intro j hj
    simp [Polynomial.coeff_one, hj.ne']
  | succ k ih => rw [pow_succ]; exact strong_mul ih hf

/-- The ordinary polynomial obtained by substituting X and (1 + X)^2
    into the degree-m homogenization of f. -/
noncomputable def lift (m : ℕ) (f : ℤ[X]) : ℤ[X] :=
  MvPolynomial.aeval ![X, (1 + X) ^ 2] (f.homogenize m)

theorem lift_mul {a b : ℕ} {f g : ℤ[X]}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    lift (a + b) (f * g) = lift a f * lift b g := by
  rw [lift, homogenize_mul _ _ hf hg, map_mul]
  rfl

theorem lift_pow {a : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ a) (k : ℕ) :
    lift (a * k) (f ^ k) = (lift a f) ^ k := by
  induction k with
  | zero => simp [lift]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ f, lift_mul ?_ hf, ih, pow_succ]
    simpa [Nat.mul_comm] using natDegree_pow_le_of_le k hf

theorem lift_expansion (m : ℕ) (f : ℤ[X]) :
    lift m f = ∑ j ∈ range (m + 1), C (f.coeff j) * X ^ j * (1 + X) ^ (2 * (m - j)) := by
  rw [lift, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two] <;>
    simp [← pow_mul, mul_assoc]

theorem lift_pad (m : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ m) :
    lift (m + 1) f = (1 + X) ^ 2 * lift m f := by
  have h : lift 1 (1 : ℤ[X]) = (1 + X) ^ 2 := by simp [lift]
  rw [← h, mul_comm, ← lift_mul hf (by simp), mul_one]

theorem lift_central_coeff (m : ℕ) (f : ℤ[X]) :
    (lift m f).coeff m = ∑ j ∈ range (m + 1), f.coeff j * ((m - j).centralBinom : ℤ) := by
  rw [lift_expansion, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by simpa using hj
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hjm, coeff_one_add_X_pow,
    Nat.centralBinom_eq_two_mul_choose]

/-- The coefficient of the lifted polynomial has the central binomial valuation
    whenever it is the cast of a natural number, the constant coefficient is one,
    and the other coefficients satisfy the digit-sum divisibility. -/
theorem valuation_of_lift (m c : ℕ) (f : ℤ[X]) (hf₀ : f.coeff 0 = 1)
    (hf : Strong f) (hc : (c : ℤ) = (lift m f).coeff m) :
    0 < c ∧ padicValNat 2 c = weight m := by
  let term (j : ℕ) := f.coeff j * ((m - j).centralBinom : ℤ)
  let remainder := ∑ j ∈ (range (m + 1)).erase 0, term j
  have hsplit : (c : ℤ) = (m.centralBinom : ℤ) + remainder := by
    rw [hc, lift_central_coeff]
    change ∑ j ∈ range (m + 1), term j = _
    rw [← Finset.sum_erase_add _ _ (by simp : 0 ∈ range (m + 1)), add_comm]
    simp [term, hf₀, remainder]
  have hbinom (k : ℕ) : (2 : ℤ) ^ weight k ∣ (k.centralBinom : ℤ) := by
    rw [int_two_pow_dvd_cast, padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero k), central_val]
  have hrest : (2 : ℤ) ^ (1 + weight m) ∣ remainder := by
    apply Finset.dvd_sum
    intro j hj
    have hjpos := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    have hjle : j ≤ m := by simpa using (Finset.mem_erase.mp hj).2
    have hle : 1 + weight m ≤ (1 + weight j) + weight (m - j) := by
      have h := weight_add_le j (m - j)
      rw [Nat.add_sub_of_le hjle] at h
      omega
    apply dvd_trans (int_pow_dvd_of_le hle)
    rw [pow_add]
    exact mul_dvd_mul (hf j hjpos) (hbinom (m - j))
  have hlo : (2 : ℕ) ^ weight m ∣ c := by
    rw [← int_two_pow_dvd_cast, hsplit]
    exact dvd_add (hbinom m) (dvd_trans (int_pow_dvd_of_le (by omega)) hrest)
  have hhi : ¬ (2 : ℕ) ^ (1 + weight m) ∣ c := by
    rw [← int_two_pow_dvd_cast, hsplit]
    intro h
    have h' := dvd_sub h hrest
    rw [add_sub_cancel_right, int_two_pow_dvd_cast,
      padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero m), central_val] at h'
    omega
  have hc' : c ≠ 0 := by
    intro hz
    exact hhi (hz ▸ dvd_zero _)
  rw [padicValNat_dvd_iff_le hc'] at hlo hhi
  exact ⟨Nat.pos_of_ne_zero hc', by omega⟩


end Dice
