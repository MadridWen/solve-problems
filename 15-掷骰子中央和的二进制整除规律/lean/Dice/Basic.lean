/-
Adapted from the-omega-institute/trureturing, commit
6e3d2cfaaf8705df1c20186e0d164e3336e69d12, file
D5/S3/Combinatorics/BinomialBases/HussainA402341CentralCoefficientValuation.lean.
Licensed under Apache-2.0; see LICENSE-Apache-2.0. Changes for this project:
expose general lemmas and use them for arbitrary dice face counts.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Binary weights and valuations of binomial coefficients -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators Nat

namespace Dice

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary digit sum. -/
def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

theorem weight_double (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [weight, Nat.digits_base_mul (by decide : 1 < (2 : ℕ)) (Nat.pos_of_ne_zero hn)]

theorem factorial_val (n : ℕ) : padicValNat 2 n ! + weight n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hle := Nat.digit_sum_le 2 n
  have heq : padicValNat 2 n ! = n - weight n := by simpa [weight] using h
  change weight n ≤ n at hle
  omega

theorem weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
  have hlt := padicValNat_factorial_lt_of_ne_zero 2 hn.ne'
  have heq := factorial_val n
  omega

/-- The unsaturated binary carry identity, obtained from the factorial identity. -/
theorem carry (a b : ℕ) :
    padicValNat 2 ((a + b).choose b) + weight (a + b) = weight a + weight b := by
  have hchoose := Nat.choose_ne_zero (Nat.le_add_left b a)
  have h := congrArg (padicValNat 2) (Nat.add_choose_mul_factorial_mul_factorial a b)
  rw [padicValNat.mul (mul_ne_zero hchoose (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
    padicValNat.mul hchoose (Nat.factorial_ne_zero a)] at h
  have ha := factorial_val a
  have hb := factorial_val b
  have hab := factorial_val (a + b)
  omega

theorem weight_add_le (a b : ℕ) : weight (a + b) ≤ weight a + weight b := by
  have := carry a b
  omega

theorem central_val (m : ℕ) : padicValNat 2 m.centralBinom = weight m := by
  have h := carry m m
  rw [← two_mul, weight_double, ← Nat.centralBinom_eq_two_mul_choose] at h
  omega

theorem int_pow_dvd_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ∣ 2 ^ b :=
  pow_dvd_pow _ h

theorem int_two_pow_dvd_cast (e n : ℕ) :
    ((2 : ℤ) ^ e ∣ (n : ℤ)) ↔ (2 : ℕ) ^ e ∣ n := by
  exact_mod_cast (Int.natCast_dvd_natCast (m := 2 ^ e) (n := n))


end Dice
