import Std

/-! The exact four-corner test over the finite ring of residues modulo 25.
    All finite quantifiers are evaluated by Lean's kernel. -/
namespace FourCornerResidues

private def squareResidue (n : Nat) : Bool :=
  (List.range 25).any (fun t => t * t % 25 == n % 25)

private def corner (x y : Nat) : Bool :=
  squareResidue (x * x + y * y)

-- (26 - x) is congruent to (1 - x) for a representative x between 0 and 24.
private def test (x y : Fin 25) : Bool :=
  corner x y && corner (26 - x.val) y &&
  corner x (26 - y.val) && corner (26 - x.val) (26 - y.val)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem four_pairs : ∀ x y : Fin 25,
    test x y = true ↔
      (x = 10 ∧ y = 13) ∨ (x = 16 ∧ y = 13) ∨
      (x = 13 ∧ y = 10) ∨ (x = 13 ∧ y = 16) := by decide

end FourCornerResidues
