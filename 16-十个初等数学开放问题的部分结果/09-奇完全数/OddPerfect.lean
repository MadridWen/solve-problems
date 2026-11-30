import Std

namespace TenProblems.OddPerfect

/-- Divisor sum of p^e when p is prime. -/
def geometric (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => p * geometric p e + 1

theorem geometric97_mod_three (e : Nat) :
    geometric 97 e % 3 = (e + 1) % 3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    simp only [geometric]
    omega

/-- Each multiplicative factor displayed in the table forces its next prime. -/
theorem factor_from_three (n s : Nat) (h : geometric 3 2 * s = 2 * n) : 13 ∣ n := by
  change 13 * s = 2 * n at h
  exact ⟨s/2, by omega⟩

theorem factor_from_thirteen (n s : Nat) (h : geometric 13 2 * s = 2 * n) : 61 ∣ n := by
  change 183 * s = 2 * n at h
  exact ⟨3*(s/2), by omega⟩

theorem factor_from_sixty_one (n s : Nat) (h : geometric 61 2 * s = 2 * n) : 97 ∣ n := by
  change 3783 * s = 2 * n at h
  exact ⟨39*(s/2), by omega⟩

/-- After multiplicativity of the divisor sum, this rules out the branch
    with exact exponents 2 at 3, 13, 61 and exponent 3t+2 at 97.
    Here the candidate integer is 9u and s is the remaining divisor-sum factor. -/
theorem factor_chain_contradiction (u s t : Nat) (hu : u % 3 ≠ 0) :
    geometric 3 2 * geometric 13 2 * geometric 61 2 *
      geometric 97 (3 * t + 2) * s ≠ 2 * (9 * u) := by
  intro h
  change 13 * 183 * 3783 * geometric 97 (3 * t + 2) * s = 2 * (9 * u) at h
  have hmod := geometric97_mod_three (3 * t + 2)
  let q := geometric 97 (3 * t + 2) / 3
  have hq : geometric 97 (3 * t + 2) = 3 * q := by
    dsimp [q]
    omega
  rw [hq] at h
  have regroup : 9 * (3 * (999973 * q * s)) = 9 * (2 * u) := by
    calc
      _ = 13 * 183 * 3783 * (3 * q) * s := by grind
      _ = _ := by simpa only [Nat.mul_left_comm 2 9 u] using h
  have small := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) regroup
  clear regroup h hq hmod
  generalize 999973 * q * s = v at small
  omega

end TenProblems.OddPerfect
