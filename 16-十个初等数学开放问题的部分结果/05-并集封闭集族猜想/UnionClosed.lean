import Std

namespace UnionClosedAttempt

/-- Which of the four extensions of one fixed external part are present? -/
structure Fiber where
  neither : Bool
  onlyA : Bool
  onlyB : Bool
  both : Bool
  fills : neither = true → both = true

private def num (b : Bool) : Nat := if b then 1 else 0

def Fiber.size (f : Fiber) := num f.neither + num f.onlyA + num f.onlyB + num f.both
def Fiber.hitsA (f : Fiber) := num f.onlyA + num f.both
def Fiber.hitsB (f : Fiber) := num f.onlyB + num f.both

private theorem bound_one (f : Fiber) : f.size ≤ f.hitsA + f.hitsB := by
  have filled : num f.neither ≤ num f.both := by
    rcases f with ⟨n, a, b, t, h⟩
    cases n <;> cases t <;> simp_all [num]
  unfold Fiber.size Fiber.hitsA Fiber.hitsB
  omega

theorem pair_frequency (groups : List Fiber) :
    (groups.map Fiber.size).sum ≤ 2 * (groups.map Fiber.hitsA).sum ∨
    (groups.map Fiber.size).sum ≤ 2 * (groups.map Fiber.hitsB).sum := by
  suffices (groups.map Fiber.size).sum ≤
      (groups.map Fiber.hitsA).sum + (groups.map Fiber.hitsB).sum by omega
  induction groups with
  | nil => decide
  | cons f fs ih =>
    have h := bound_one f
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Low three bits encode a,b,c. High three bits encode p,q,r.
    Each block is one row of the table in the accompanying proof. -/
def exampleFamily : List Nat :=
  [0, 7, 48, 49, 55, 40, 42, 47, 24, 28, 31,
   56, 57, 58, 59, 60, 61, 62, 63]

theorem example_distinct : exampleFamily.Nodup := by decide
theorem example_closed :
    exampleFamily.all (fun x => exampleFamily.all (fun y =>
      exampleFamily.contains (x ||| y))) = true := by decide

def countBit (k : Nat) : Nat :=
  (exampleFamily.filter (fun mask => mask.testBit k)).length

theorem example_counts :
    exampleFamily.length = 19 ∧ exampleFamily.contains 7 = true ∧
    [0, 1, 2, 3, 4, 5].map countBit = [9, 9, 9, 14, 14, 14] := by decide

end UnionClosedAttempt
