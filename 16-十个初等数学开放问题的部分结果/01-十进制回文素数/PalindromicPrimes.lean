import Std

namespace PalindromicPrimes

/-- If y = 3k+1, then y^2-y+1 can be written without natural subtraction. -/
def newFactor (k : Nat) := 9 * k ^ 2 + 3 * k + 1

theorem factorAtCube (k : Nat) :
    (3 * k + 1) ^ 3 + 1 = (3 * k + 2) * newFactor k := by
  dsimp [newFactor]
  grind

/-- A Bezout certificate rules out all common divisors except 1. -/
theorem factorsCoprime (k : Nat) :
    Nat.gcd (3 * k + 2) (newFactor k) = 1 := by
  let g := Nat.gcd (3 * k + 2) (newFactor k)
  have hg₁ : g ∣ 3 * k + 2 := Nat.gcd_dvd_left _ _
  have hg₂ : g ∣ newFactor k := Nat.gcd_dvd_right _ _
  have cert : (3 * k + 2) * (6 * k ^ 2 + k + 1) =
      newFactor k * (2 * k + 1) + 1 := by
    dsimp [newFactor]
    grind
  have hleft := Nat.dvd_mul_right_of_dvd hg₁ (6 * k ^ 2 + k + 1)
  have hright := Nat.dvd_mul_right_of_dvd hg₂ (2 * k + 1)
  rw [cert] at hleft
  have hone : g ∣ 1 := (Nat.dvd_add_right hright).mp hleft
  exact Nat.eq_one_of_dvd_one hone

theorem cubeStep (y : Nat) (hy : 1 < y) (hres : y % 3 = 1) :
    ∃ f : Nat, 1 < f ∧ y ^ 3 + 1 = (y + 1) * f ∧ Nat.gcd (y + 1) f = 1 := by
  let k := y / 3
  have hyk : y = 3 * k + 1 := by dsimp [k]; omega
  have hk : 0 < k := by omega
  refine ⟨newFactor k, ?_, ?_, ?_⟩
  · unfold newFactor
    omega
  · rw [hyk, factorAtCube]
  · rw [hyk]
    exact factorsCoprime k

/-- One step of the paper construction, stated for the actual decimal numbers. -/
theorem palindromeStep (h j : Nat) (hh : 0 < h) :
    ∃ f : Nat, 1 < f ∧
      10 ^ (2 * h * 3 ^ (j + 1)) + 1 = (10 ^ (2 * h * 3 ^ j) + 1) * f ∧
      Nat.gcd (10 ^ (2 * h * 3 ^ j) + 1) f = 1 := by
  let e := 2 * h * 3 ^ j
  have he : 0 < e := Nat.mul_pos (Nat.mul_pos (by decide) hh) (Nat.pow_pos (by decide))
  have hgt : 1 < 10 ^ e := Nat.one_lt_pow (Nat.ne_of_gt he) (by decide)
  have hm : 10 ^ e % 3 = 1 := by
    rw [Nat.pow_mod, show (10 : Nat) % 3 = 1 by decide]
    simp
  have hexp : 2 * h * 3 ^ (j + 1) = e * 3 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  rw [hexp, Nat.pow_mul]
  exact cubeStep (10 ^ e) hgt hm

/-- A residue 1 remains 1 under powering, so adding one yields residue 2. -/
theorem avoidModulus (a d m : Nat) (ha : a % m = 1) :
    (a ^ d + 1) % m = 2 % m := by
  rw [Nat.add_mod, Nat.pow_mod, ha]
  simp only [Nat.one_pow, ← Nat.add_mod]

end PalindromicPrimes
