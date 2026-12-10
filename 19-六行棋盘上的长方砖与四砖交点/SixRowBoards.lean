import ColumnTilings
import SixRowWords

namespace SixRowBoards

open ColumnTilings SixRowWords
open SixRowWords.Slab

def bit : SixRowWords.Slab → Bool | A => true | B => false
def letter : Bool → SixRowWords.Slab | true => A | false => B
def board (w : Word) := encode sixSlab (w.map bit)
def legal (p : Board) := Tiled (List.replicate 6 0) (List.replicate 6 0) p

theorem width_of_board (w : Word) : (board w).length = width w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change ((sixSlab (bit x)).columns ++ board w).length = _
    rw [List.length_append,ih]
    cases x <;> rfl

private theorem board_injective {x y} (e : board x = board y) : x = y := by
  have h := congrArg (List.map letter) (six_encode_injective e)
  have inv : ∀ x, letter (bit x) = x := by intro x; cases x <;> rfl
  simpa [List.map_map,Function.comp_def, inv] using h

/-- The summands record actual top and bottom row coordinates at one end
of each new non-overlapping rectangle. A marker 1 means continuation.
The filter selects both possible widths, or just those ending 2/3 columns later. -/
def corners (selectedWidth top : Nat) : Column → List Nat
  | [] => []
  | h::rest =>
    let relevant := (h == 2 || h == 3) && (selectedWidth == 0 || selectedWidth == 5-h)
    (if relevant then [top,top+h] else []) ++ corners selectedWidth (top+h) rest

/-- Right vertical edges already scheduled at this and the next two boundaries.
Each occurrence is a physical tile corner, with repetition at shared row heights. -/
structure Ends where
  now : List Nat
  next : List Nat
  later : List Nat
deriving DecidableEq

def step (e : Ends) (c : Column) : Nat × Ends :=
  let atBoundary := e.now ++ corners 0 0 c
  let four := (List.range 5).countP fun r => atBoundary.count (r+1) == 4
  (four, ⟨e.next, e.later ++ corners 2 0 c, corners 3 0 c⟩)

def sweep (e : Ends) : Board → Nat × Ends
  | [] => (0,e)
  | c::cs =>
    let (count,f) := step e c
    let (remaining,last) := sweep f cs
    (count+remaining,last)

private theorem sweep_append (e : Ends) (p q : Board) :
    sweep e (p++q) =
      ((sweep e p).1 + (sweep (sweep e p).2 q).1, (sweep (sweep e p).2 q).2) := by
  induction p generalizing e with
  | nil => simp [sweep]
  | cons c cs ih =>
    simp only [List.cons_append,sweep,ih,Nat.add_assoc]

def boundary : Option SixRowWords.Slab → Ends
  | none => ⟨[],[],[]⟩
  | some x => ⟨corners 0 0 (sixSlab (bit x)).first,[],[]⟩

private theorem single_slab (prev : Option SixRowWords.Slab) (x : SixRowWords.Slab) :
    sweep (boundary prev) (sixSlab (bit x)).columns =
      ((weight prev x).toNat,boundary (some x)) := by
  cases prev with
  | none => cases x <;> decide
  | some y => cases y <;> cases x <;> decide

/-- On entire boards, counting geometrical four-corner meetings agrees with
the adjacent-letter statistic. The far right edge has no new rectangles. -/
theorem board_crossings (prev : Option SixRowWords.Slab) (w : Word) :
    ((sweep (boundary prev) (board w)).1 : Int) = score prev w := by
  induction w generalizing prev with
  | nil => rfl
  | cons x w ih =>
    change ((sweep (boundary prev) ((sixSlab (bit x)).columns ++ board w)).1 : Int) = _
    rw [sweep_append,single_slab]
    simp only [Int.natCast_add,ih,score]
    have h : 0 ≤ weight prev x := by
      cases prev with
      | none => cases x <;> decide
      | some y => cases y <;> cases x <;> decide
    rw [Int.toNat_of_nonneg h]

def boards (n : Nat) := (words n).map board

theorem boards_spec (n : Nat) (p : Board) : p ∈ boards n ↔ legal p ∧ p.length = n := by
  constructor
  · intro hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    refine ⟨(six_row_factorization _).mpr ⟨w.map bit,rfl,?_⟩,?_⟩
    · intro ys hy; exact six_encode_injective hy
    · exact (width_of_board w).trans ((words_spec n w).mp hw)
  · rintro ⟨hp,hl⟩
    obtain ⟨ys,hy,_⟩ := (six_row_factorization p).mp hp
    have hb : board (ys.map letter) = p := by
      have e : ∀ x, bit (letter x) = x := by decide
      simpa [board, List.map_map, Function.comp_def, e] using hy
    apply List.mem_map.mpr
    exact ⟨_,(words_spec _ _).mpr ((width_of_board _).symm.trans ((congrArg List.length hb).trans hl)),hb⟩

theorem boards_nodup (n : Nat) : (boards n).Nodup := by
  exact (words_nodup n).map (f := board) (fun _ _ hne e => hne (board_injective e))

def countBoards (n : Nat) (t : Int) : Int :=
  ((boards n).countP fun p => decide (((sweep (boundary none) p).1 : Int) = t) : Nat)

theorem count_eq (n : Nat) (t : Int) : countBoards n t = oriented n t := by
  simp [countBoards,boards,List.countP_map,oriented,count,Function.comp_def,board_crossings]

def delay (t : Int) (k n : Nat) := if k ≤ n then countBoards (n-k) t else 0

theorem one_crossing (n : Nat) :
    countBoards n 1 - 2*delay 1 5 n + delay 1 10 n = numerator_one n := by
  simpa [delay,delayed,count_eq] using conjecture21_from_words n

theorem two_crossings (n : Nat) :
    countBoards n 2 - 3*delay 2 5 n + 3*delay 2 10 n - delay 2 15 n = numerator_two n := by
  simpa [delay,delayed,count_eq] using conjecture22_from_words n

end SixRowBoards
