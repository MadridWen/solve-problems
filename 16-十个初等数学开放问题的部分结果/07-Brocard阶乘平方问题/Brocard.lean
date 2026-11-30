import Std

namespace TenProblems.Brocard

/-- An integer square congruent to d modulo p. -/
def SquareMod (p d : Int) : Prop := ∃ x, p ∣ x * x - d

/-- If A f ≡ e and f + 1 = m², the witness for the required residue is A m. -/
theorem necessary_residue (A f m p e : Int)
    (hm : m * m = f + 1) (hlocal : p ∣ A * f - e) :
    SquareMod p (A * (A + e)) := by
  obtain ⟨z, hz⟩ := hlocal
  have hf : m * m - 1 = f := by omega
  refine ⟨A * m, A * z, ?_⟩
  calc
    A * m * (A * m) - A * (A + e) = A * (A * (m * m - 1) - e) := by grind
    _ = A * (A * f - e) := by rw [hf]
    _ = p * (A * z) := by rw [hz]; grind

/-- The product of two consecutive positive integers lies strictly between squares. -/
theorem consecutive_product_nonsquare (a k : Nat) (ha : 0 < a) :
    k * k ≠ a * (a + 1) := by
  intro h
  by_cases hk : k ≤ a
  · have hlo := Nat.mul_le_mul hk hk
    have hhi : a * a < a * (a + 1) := Nat.mul_lt_mul_of_pos_left (by omega) ha
    omega
  · have hk' : a + 1 ≤ k := by omega
    have hhi := Nat.mul_le_mul hk' hk'
    have hlo : a * (a + 1) < (a + 1) * (a + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

end TenProblems.Brocard
