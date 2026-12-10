import SixRows
import SixRowOrbits
import SixRowPalCounts

/-! Coefficients of the actual six-row board symmetry classes for exactly
one and two four-tile crossings (Mathar (58) and (59)). -/
namespace SixRowCrossingClasses
open SixRowWords SixRowOrbits

/-- Multiplication of the class series for score t by z^k. -/
def delay (t : Int) (k n : Nat) : Int := if k ≤ n then classes (n-k) t else 0

def product58 (n : Nat) : Int :=
  classes n 1 - delay 1 5 n - delay 1 10 n + delay 1 15 n

def product59 (n : Nat) : Int :=
  classes n 2 - 2*delay 2 5 n + 2*delay 2 15 n - delay 2 20 n

/-- Numerator including the separate z^4 term after clearing denominators. -/
def rhs58 : Nat → Int
  | 4 | 7 | 10 | 12 => 1
  | _ => 0

/-- Numerator including the separate z^6 term after clearing denominators. -/
def rhs59 : Nat → Int
  | 6 | 8 | 9 | 10 | 11 | 12 | 14 | 26 => 1
  | 15 | 18 => -1
  | 21 => -2
  | _ => 0

open SixRows.Poly (z)

/-- Exact matches to the factored denominator and numerator in the paper,
including the binary width-six square correction in the actual class counts. -/
theorem polynomial_certificates :
    (1+z^5)*(1-z^5)^2 = 1-z^5-z^10+z^15 ∧
    (1+z^5)*(1-z^5)^3 = 1-2*z^5+2*z^15-z^20 ∧
    (z^4*((1+z^5)*(1-z^5)^2)+z^7*(1+z^2+z^3+z^5+z^7-z^12)).coeffs =
      (List.range 13).map rhs58 ∧
    (z^6*((1+z^5)*(1-z^5)^3)+z^8*(1+z+z^2+3*z^3+z^4+z^6-z^7-z^10-4*z^13+2*z^18)).coeffs =
      (List.range 27).map rhs59 := by decide +kernel

private theorem one_tail (k : Nat)
    (period : ∀ n, palindromes (n+18) 1 = palindromes (n+8) 1) :
    classes (k+23) 1 - classes (k+18) 1 - classes (k+13) 1 + classes (k+8) 1 = 0 := by
  have a := classes_twice (k+23) 1
  have b := classes_twice (k+18) 1
  have c := classes_twice (k+13) 1
  have d := classes_twice (k+8) 1
  have wa := word_one_tail (k+9)
  have wb := word_one_tail (k+4)
  have pa := period (k+5)
  have pb := period k
  simp only [SixRowBoards.count_eq, Nat.add_assoc, Nat.reduceAdd] at *
  simp at a b c d
  omega

/-- Common annihilator (1-z^5)^3 (1+z^5)^2 of the two contributions to
twice the class count. The width-six correction is below the tail. -/
private theorem two_tail (k : Nat)
    (period : ∀ n, palindromes (n+28) 2 - 2*palindromes (n+18) 2 +
       palindromes (n+8) 2 = 0) :
    classes (k+33) 2 - classes (k+28) 2 - 2*classes (k+23) 2 +
      2*classes (k+18) 2 + classes (k+13) 2 - classes (k+8) 2 = 0 := by
  have a := classes_twice (k+33) 2
  have b := classes_twice (k+28) 2
  have c := classes_twice (k+23) 2
  have d := classes_twice (k+18) 2
  have e := classes_twice (k+13) 2
  have f := classes_twice (k+8) 2
  have wa := word_two_tail (k+13)
  have wb := word_two_tail (k+8)
  have wc := word_two_tail (k+3)
  have pa := period (k+5)
  have pb := period k
  simp only [SixRowBoards.count_eq, Nat.add_assoc, Nat.reduceAdd] at *
  simp at a b c d e f
  omega

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem initial58 : ∀ i : Fin 23, product58 i = rhs58 i := by decide +kernel
private theorem initial59 : ∀ i : Fin 33, product59 i = rhs59 i := by decide +kernel

private theorem from_period58 (period : ∀ n, palindromes (n+18) 1 = palindromes (n+8) 1)
    (n : Nat) : product58 n = rhs58 n := by
  by_cases h : n < 23
  · exact initial58 ⟨n,h⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+23 := ⟨n-23,by omega⟩
  simpa [product58,delay,rhs58] using one_tail k period

private theorem from_period59 (period : ∀ n, palindromes (n+28) 2 -
    2*palindromes (n+18) 2 + palindromes (n+8) 2 = 0) (n : Nat) :
    product59 n = rhs59 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 33
    · exact initial59 ⟨n,small⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+33 := ⟨n-33,by omega⟩
    have previous := ih (k+28) (by omega)
    have tailEq := two_tail k period
    simp [product59,delay,rhs59] at previous ⊢
    omega

private theorem pal_orbit (n : Nat) (t : Int) : palindromes n t = palCount n t :=
  (palCount_eq n t).symm

/-- Every coefficient of (1+z^5)(1-z^5)^2 times the true one-crossing
symmetry-class series equals the corresponding numerator coefficient. -/
theorem conjecture32_from_boards (n : Nat) : product58 n = rhs58 n := by
  apply from_period58 _ n
  intro k
  simpa only [pal_orbit] using pal_one_tail k

/-- Every coefficient of (1+z^5)(1-z^5)^3 times the true two-crossing
symmetry-class series equals the corresponding numerator coefficient. -/
theorem conjecture33_from_boards (n : Nat) : product59 n = rhs59 n := by
  apply from_period59 _ n
  intro k
  simpa only [pal_orbit] using pal_two_tail k

#print axioms conjecture32_from_boards
#print axioms conjecture33_from_boards

end SixRowCrossingClasses
