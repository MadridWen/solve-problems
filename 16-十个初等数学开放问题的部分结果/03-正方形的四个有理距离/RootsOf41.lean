import Std

namespace FourCornerLifting

/-- Every integer congruent to 1 modulo 5 has a square root modulo
    every power of 5. The root here is built as 1 + 5*a. -/
theorem lift (t : Int) (k : Nat) :
    ∃ a e : Int, 1 + 5*t = (1+5*a)^2 + (5 : Int)^(k+1)*e := by
  induction k with
  | zero => exact ⟨0, t, by grind⟩
  | succ k ih =>
    obtain ⟨a, e, h⟩ := ih
    refine ⟨a + 3 * (5 : Int)^k * e, -e*(1+6*a+9*(5 : Int)^k*e), ?_⟩
    rw [h]
    simp only [Int.pow_succ]
    grind

/-- A square modulo 5^k for every k, including k = 0. -/
theorem root41 (k : Nat) : ∃ r : Int, (5 : Int)^k ∣ r^2 - 41 := by
  obtain ⟨a, e, h⟩ := lift 8 k
  refine ⟨1+5*a, -5*e, ?_⟩
  rw [Int.pow_succ] at h
  grind

/-- Squares modulo 3 exclude even a single global integral root. -/
theorem notSquare41 : ¬∃ z : Int, z^2 = 41 := by
  rintro ⟨z, hz⟩
  have hm : (z % 3) * (z % 3) % 3 = 2 := by
    have hprod : z*z = 41 := by grind
    rw [← Int.mul_emod, hprod]
    decide
  have hc : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hc with h | h | h <;> simp [h] at hm

private theorem bothDivisible {p q : Nat} (h : p^2 = 41*q^2) :
    3 ∣ p ∧ 3 ∣ q := by
  have residues : (p % 3 * (p % 3)) % 3 = (2 * (q % 3 * (q % 3) % 3)) % 3 := by
    calc
      _ = p^2 % 3 := by rw [← Nat.mul_mod]; grind
      _ = _ := by rw [h, Nat.mul_mod 41, show q^2 = q*q by grind, Nat.mul_mod q q]
  have h3 : ∀ a b : Fin 3, (a.val*a.val) % 3 = (2*(b.val*b.val % 3))%3 → a.val = 0 ∧ b.val = 0 := by decide
  obtain ⟨hp, hq⟩ := h3 ⟨p%3, by omega⟩ ⟨q%3, by omega⟩ residues
  exact ⟨Nat.dvd_of_mod_eq_zero hp, Nat.dvd_of_mod_eq_zero hq⟩

/-- No positive rational, written as p/q with q>0, squares to 41. -/
theorem nonSquareRatio (q : Nat) : ∀ p : Nat, 0 < q → p^2 ≠ 41*q^2 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro p hq h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := bothDivisible h
    have scaled : 9*x^2 = 9*(41*y^2) := by rw [hx,hy] at h; grind
    have hsmall : x^2 = 41*y^2 := by omega
    exact ih y (by omega) x (by omega) hsmall

/-- After multiplying all coordinates by 8, P becomes (4,3).
    The four squared distances have common denominator 64. -/
private def sqDist (x y u v : Int) : Int := (x-u)^2 + (y-v)^2

theorem scaledCornerDistances :
    sqDist 4 3 0 0 = 25 ∧ sqDist 4 3 8 0 = 25 ∧
    sqDist 4 3 0 8 = 41 ∧ sqDist 4 3 8 8 = 41 := by decide

end FourCornerLifting
