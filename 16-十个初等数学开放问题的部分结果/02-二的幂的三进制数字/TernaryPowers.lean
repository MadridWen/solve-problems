import Std

namespace TernaryPowers

/-- Subtracting 1 from 4^(3^j) gives exactly j+1 factors of 3.
    The remaining factor has the stronger form 1 + 3*c. -/
theorem exactLift (j : Nat) :
    ∃ c : Nat, 4 ^ (3 ^ j) = 1 + 3 * (3 ^ j) * (1 + 3 * c) := by
  induction j with
  | zero => exact ⟨0, by decide⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    let s := 3 ^ j
    let u := 1 + 3 * c
    refine ⟨c + s * u ^ 2 + s ^ 2 * u ^ 3, ?_⟩
    rw [Nat.pow_succ 3 j, Nat.pow_mul, hc]
    dsimp [s, u]
    grind

/-- Inspect k low ternary digits, permitting leading zeroes. -/
def suffixOK : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, x => x % 3 != 2 && suffixOK k (x / 3)

/-- A concrete period and the exact survivors of the three-digit suffix test. -/
theorem period27 (n : Nat) : 2 ^ (n + 18) % 27 = 2 ^ n % 27 := by
  rw [Nat.pow_add, Nat.mul_mod, show (2 : Nat)^18 % 27 = 1 by decide,
      Nat.mul_one, Nat.mod_mod]

theorem threeDigitSurvivors :
    (List.range 18).filter (fun n => suffixOK 3 (2 ^ n)) = [0, 2, 6, 8] := by
  decide

theorem suffixOK_mod (k x : Nat) : suffixOK k (x % 3 ^ k) = suffixOK k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [suffixOK, Nat.pow_succ, Nat.mod_mul_left_mod,
      Nat.mod_mul_left_div_self, ih]

theorem reduceExponent27 (n : Nat) : 2 ^ n % 27 = 2 ^ (n % 18) % 27 := by
  have split : 2 ^ n = 2 ^ (n % 18) * (2 ^ 18) ^ (n / 18) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
  rw [split, Nat.mul_mod, Nat.pow_mod (2 ^ 18), show (2 : Nat)^18 % 27 = 1 by decide]
  simp

/-- The finite computation now applies to every exponent, via the period. -/
theorem threeDigitCriterion (n : Nat) :
    suffixOK 3 (2 ^ n) = true ↔ n % 18 ∈ [0, 2, 6, 8] := by
  have heq : suffixOK 3 (2 ^ n) = suffixOK 3 (2 ^ (n % 18)) := by
    calc
      _ = suffixOK 3 (2 ^ n % 27) := (suffixOK_mod 3 _).symm
      _ = suffixOK 3 (2 ^ (n % 18) % 27) := by rw [reduceExponent27 n]
      _ = _ := suffixOK_mod 3 _
  rw [heq, ← threeDigitSurvivors, List.mem_filter]
  simp [List.mem_range, Nat.mod_lt n (by decide : 0 < 18)]

end TernaryPowers
