import Mathlib.Data.Nat.Basic

/-! The eight listed codewords have pairwise edit distance at least six.
Edits may occur at an arbitrary position. All costs are ordinary unit costs. -/
namespace TernaryEdit

abbrev Letter := Fin 3
abbrev Word := List Letter
def mismatch (a b : Letter) : ℕ := if a = b then 0 else 1

/-- A single insertion, deletion or substitution after any common prefix. -/
inductive Edit : Word → Word → Prop
  | insert (a : Letter) (u : Word) : Edit u (a::u)
  | delete (a : Letter) (u : Word) : Edit (a::u) u
  | replace (a b : Letter) (u : Word) : Edit (a::u) (b::u)
  | keep (a : Letter) {u v} : Edit u v → Edit (a::u) (a::v)

inductive Script : ℕ → Word → Word → Prop
  | done (w) : Script 0 w w
  | step {k u v w} : Edit u v → Script k v w → Script (k+1) u w

/-- An order-preserving alignment, indexed by its exact cost. -/
inductive Align : Word → Word → ℕ → Prop
  | nil : Align [] [] 0
  | del (a) {u v k} : Align u v k → Align (a::u) v (k+1)
  | ins (b) {u v k} : Align u v k → Align u (b::v) (k+1)
  | pair (a b) {u v k} : Align u v k → Align (a::u) (b::v) (k + mismatch a b)

private theorem absorb {v w k} (A : Align v w k) {u} (E : Edit u v) :
    ∃ j, j ≤ k+1 ∧ Align u w j := by
  induction A generalizing u with
  | nil =>
    cases E with
    | delete a _ => exact ⟨1,by omega,Align.del a Align.nil⟩
  | del b B ih =>
    cases E with
    | insert _ _ => exact ⟨_,by omega,B⟩
    | delete a _ => exact ⟨_,by omega,Align.del a (Align.del b B)⟩
    | replace a _ _ => exact ⟨_,by omega,Align.del a B⟩
    | keep _ e =>
      obtain ⟨j,hj,h⟩ := ih e
      exact ⟨_,by omega,Align.del b h⟩
  | ins b B ih =>
    obtain ⟨j,hj,h⟩ := ih E
    exact ⟨_,by omega,Align.ins b h⟩
  | pair b c B ih =>
    cases E with
    | insert _ _ => exact ⟨_,by omega,Align.ins c B⟩
    | delete a _ => exact ⟨_,by omega,Align.del a (Align.pair b c B)⟩
    | replace a _ _ =>
      exact ⟨_,by unfold mismatch; split <;> split <;> omega,Align.pair a c B⟩
    | keep _ e =>
      obtain ⟨j,hj,h⟩ := ih e
      exact ⟨_,by omega,Align.pair b c h⟩

private theorem align_refl (w : Word) : Align w w 0 := by
  induction w with
  | nil => exact Align.nil
  | cons a u ih => simpa [mismatch] using Align.pair a a ih

private theorem script_align {k x y} (s : Script k x y) : ∃ j, j ≤ k ∧ Align x y j := by
  induction s with
  | done w => exact ⟨0,by omega,align_refl w⟩
  | step e _ ih =>
    obtain ⟨j,hj,a⟩ := ih
    obtain ⟨r,hr,b⟩ := absorb a e
    exact ⟨r,by omega,b⟩

private def row (prev : Word → ℕ) (empty : ℕ) (a : Letter) : Word → ℕ
  | [] => empty
  | b::v => min (prev (b::v)+1) (min (row prev empty a v+1) (prev v + mismatch a b))

/-- Standard edit-distance recurrence, reading suffixes of the two words. -/
def distance : Word → Word → ℕ
  | [] => List.length
  | a::u => row (distance u) (u.length+1) a

private theorem dist_empty (u : Word) : distance u [] = u.length := by
  cases u <;> rfl

private theorem dist_le_align {k u v} (A : Align u v k) : distance u v ≤ k := by
  induction A with
  | nil => decide
  | del a h ih =>
    rename_i u v k
    cases v with
    | nil => simpa [dist_empty] using ih
    | cons b v => exact le_trans (min_le_left _ _) (Nat.succ_le_succ ih)
  | ins b h ih =>
    rename_i u v k
    cases u with
    | nil => exact Nat.succ_le_succ ih
    | cons a u => exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Nat.succ_le_succ ih))
  | pair a b h ih =>
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Nat.add_le_add_right ih _))

theorem distance_le_script {k u v} (s : Script k u v) : distance u v ≤ k := by
  obtain ⟨j,hj,h⟩ := script_align s
  exact Nat.le_trans (dist_le_align h) hj

def code : Fin 8 → Word
  | 0 => []
  | 1 => [0,0,0,0,0,0]
  | 2 => [2,2,2,2,2,2,0,0]
  | 3 => [2,2,0,0,1,1,1,1]
  | 4 => [2,2,1,1,0,0,2,2]
  | 5 => [1,1,1,1,1,1,0,0]
  | 6 => [1,0,2,0,2,1,2,2]
  | 7 => [0,1,2,1,2,0,1,1]

theorem code_length (i : Fin 8) : (code i).length ≤ 8 := by decide +revert

private theorem code_dist (i j : Fin 8) (h : i ≠ j) : 6 ≤ distance (code i) (code j) := by
  decide +revert

/-- In particular, every edit script between distinct codewords takes ≥6 steps. -/
theorem code_separation (i j : Fin 8) (h : i ≠ j) {k} (s : Script k (code i) (code j)) :
    6 ≤ k := Nat.le_trans (code_dist i j h) (distance_le_script s)

theorem code_injective : Function.Injective code := by
  intro i j e
  by_contra h
  have s : Script 0 (code i) (code j) := by rw [e]; exact Script.done _
  have z := code_separation i j h s
  omega

#print axioms code_separation
#print axioms code_injective
end TernaryEdit
