import Dice.Basic

/-! Binary complements and the exact power of two in the change-of-basis coefficients. -/

namespace Dice

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem weight_double_add_one (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  unfold weight
  rw [Nat.add_comm (2 * n) 1, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp [Nat.add_comm]

/-- Complementing all r low bits interchanges zero bits and one bits. -/
theorem weight_complement_add (r k : ℕ) (hk : k < 2 ^ r) :
    weight (2 ^ r - 1 - k) + weight k = r := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this]
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ _ _
    have hhalf : k / 2 < 2 ^ r := by omega
    have hsum := ih (k / 2) hhalf
    by_cases he : k % 2 = 0
    · have hlow : k = 2 * (k / 2) := by omega
      have hw : weight k = weight (k / 2) := (congrArg weight hlow).trans (weight_double _)
      have hc : 2 ^ (r + 1) - 1 - k = 2 * (2 ^ r - 1 - k / 2) + 1 := by omega
      rw [hc, weight_double_add_one, hw]
      omega
    · have hlow : k = 2 * (k / 2) + 1 := by omega
      have hw : weight k = weight (k / 2) + 1 :=
        (congrArg weight hlow).trans (weight_double_add_one _)
      have hc : 2 ^ (r + 1) - 1 - k = 2 * (2 ^ r - 1 - k / 2) := by omega
      rw [hc, weight_double, hw]
      omega

theorem weight_complement (r k : ℕ) (hk : k < 2 ^ r) :
    weight (2 ^ r - 1 - k) = r - weight k := by
  have := weight_complement_add r k hk
  omega

/-- The magnitude of the i-th gamma coefficient is choose (d-i) i,
where d = 2^r-1. Its binary valuation is exactly the weight of i. -/
theorem gamma_val (r i : ℕ) (hi : 2 * i ≤ 2 ^ r - 1) :
    padicValNat 2 ((2 ^ r - 1 - i).choose i) = weight i := by
  have hp : 0 < 2 ^ r := Nat.two_pow_pos _
  have ha := weight_complement_add r i (by omega)
  have hb := weight_complement_add r (2 * i) (by omega)
  rw [weight_double] at hb
  have h := carry (2 ^ r - 1 - 2 * i) i
  rw [show 2 ^ r - 1 - 2 * i + i = 2 ^ r - 1 - i by omega] at h
  omega

theorem gamma_dvd (r i : ℕ) (hi : 2 * i ≤ 2 ^ r - 1) :
    (2 : ℤ) ^ weight i ∣ (-1 : ℤ) ^ i * (((2 ^ r - 1 - i).choose i : ℕ) : ℤ) := by
  have hpos := Nat.choose_ne_zero (show i ≤ 2 ^ r - 1 - i by omega)
  apply dvd_mul_of_dvd_right _ _
  rw [int_two_pow_dvd_cast, padicValNat_dvd_iff_le hpos, gamma_val r i hi]

end Dice
