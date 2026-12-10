import SixRowBoards
import SixRowPal

/-! Congruence classes of six-row boards. Words list full-height slabs.
Reversing their order reflects the whole board from left to right. At width
six the two orientations of the uniform square tiling are quarter-turns. -/
namespace SixRowOrbits
open SixRowWords SixRowBoards
open SixRowWords.Slab
open ColumnTilings (Board Column sixSlab)

private theorem board_inj {x y : Word} (h : board x = board y) : x = y := by
  have h' := congrArg (List.map letter) (ColumnTilings.six_encode_injective h)
  have e : ∀ x, letter (bit x) = x := by intro x; cases x <;> rfl
  simpa [List.map_map, Function.comp_def, e] using h'

/-- At width six the two oriented boards have the same score, 2. -/
theorem square_words (w : Word) : width w = 6 ↔ w = [A,A,A] ∨ w = [B,B] := by
  rw [← words_spec]
  have hs : words 6 = [[A,A,A],[B,B]] := by decide
  simp [hs]

/-- The column code 1 is a carry. A code 2 or 3 marks the top-left corner of a
tile with that height. Reading it advances the row by exactly the code. -/
private def startsAt : Column → Nat → Nat → Bool
  | [], _, _ => false
  | a :: rest, y, h =>
    if y = 0 then a == h else if y < a then false else startsAt rest (y-a) h

private def height (tall : Bool) : Nat := if tall then 3 else 2
private def lengthOfTile (tall : Bool) : Nat := if tall then 2 else 3

def hasTile (p : Board) (x y : Nat) (tall : Bool) : Bool :=
  startsAt (p.getD x []) y (height tall)

private def band (a : SixRowWords.Slab) : Board := (sixSlab (bit a)).columns
private def span (a : SixRowWords.Slab) : Nat := match a with | A => 2 | B => 3

private theorem band_width (a) : (band a).length = span a := by cases a <;> rfl

private theorem width_cons (a : SixRowWords.Slab) (w : Word) :
    width (a::w) = span a + width w := by cases a <;> rfl

private theorem append_board (w v : Word) : board (w++v) = board w ++ board v := by
  simp [board,ColumnTilings.encode,List.flatMap_append]

private theorem in_band (ls rs : Word) (a : SixRowWords.Slab) (x y : Nat)
    (hx : x < span a) (tall : Bool) :
    hasTile (board (ls++a::rs)) (width ls+x) y tall = hasTile (band a) x y tall := by
  rw [append_board]
  change startsAt (((board ls)++(band a++board rs)).getD _ []) _ _ = _
  simp only [hasTile,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [width_of_board]; omega),width_of_board]
  rw [show width ls+x-width ls = x by omega,List.getElem?_append_left (by rwa [band_width])]

private theorem local_reflections (a : SixRowWords.Slab) (tall : Bool) :
    ∀ (x : Fin (span a)) (y : Fin 6), hasTile (band a) x y tall = true →
      x.val = 0 ∧ lengthOfTile tall = span a ∧
      hasTile (band a) x (6-y.val-height tall) tall = true := by
  cases a <;> cases tall <;> decide +kernel

/-- On every anchor in any chosen slab, reflection in the vertical axis
gives the reversed word, while reflection in the horizontal axis fixes the
board. This checks the physical coordinates of each tile from its scan code. -/
theorem reflect_anchor (ls rs : Word) (a : SixRowWords.Slab) (tall : Bool)
    (x : Fin (span a)) (y : Fin 6) :
    let w := ls++a::rs
    let X := width ls+x.val
    hasTile (board w) X y tall = true →
      hasTile (board w.reverse) ((board w).length-X-lengthOfTile tall) y tall = true ∧
      hasTile (board w) X (6-y.val-height tall) tall = true := by
  dsimp only
  rw [in_band ls rs a _ _ x.isLt]
  intro h
  obtain ⟨hx,hw,hv⟩ := local_reflections a tall x y h
  constructor
  · rw [width_of_board,append_width,width_cons]
    have he : width ls+(span a+width rs)-(width ls+x.val)-lengthOfTile tall =
       width rs.reverse+x.val := by rw [reverse_width]; omega
    rw [he,List.reverse_append,List.reverse_cons,List.append_assoc]
    change hasTile (board (rs.reverse++a::ls.reverse)) _ _ _ = true
    rwa [in_band _ _ a _ _ x.isLt]
  · rwa [in_band ls rs a _ _ x.isLt]

/-- A clockwise quarter turn sends a tile anchor (x,y) to (6-y-height,x)
and exchanges height 2 with height 3. This checks all in-bounds anchors in the
two square boards, including the absence of a tile at all other anchors. -/
theorem square_quarter_turn (tall : Bool) :
    ∀ (x : Fin (7-lengthOfTile tall)) (y : Fin (7-height tall)),
      hasTile (board [A,A,A]) x y tall =
      hasTile (board [B,B]) (6-y.val-height tall) x (!tall) := by
  cases tall <;> decide +kernel

def Related (w v : Word) : Prop :=
  v = w ∨ v = w.reverse ∨ (width w = 6 ∧ width v = 6)

def InBoardOrbit (p q : Board) : Prop :=
  ∃ w v : Word, board w = p ∧ board v = q ∧ Related w v

def canonical (n : Nat) (w : Word) : Bool :=
  if n = 6 then decide (w = [A,A,A]) else keeps w

/-- Each emitted board is a genuine layout in the prescribed width and score. -/
def classBoards (n : Nat) (t : Int) : List Board :=
  ((selected n t).filter (canonical n)).map board

def classes (n : Nat) (t : Int) : Int := (classBoards n t).length

def palindromes (n : Nat) (t : Int) : Int := (selected n t).countP fixed

theorem classBoards_nodup (n : Nat) (t : Int) : (classBoards n t).Nodup := by
  exact (((words_nodup n).filter _).filter _).map (f := board) (fun _ _ h e => h (board_inj e))

private theorem mem_class {n : Nat} {t : Int} {r : Word} :
    board r ∈ classBoards n t ↔ width r = n ∧ score none r = t ∧ canonical n r := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp h
    have e := board_inj he
    subst r
    simpa [selected, words_spec, and_assoc, and_left_comm, and_comm] using hs
  · rintro ⟨hw,hs,hc⟩
    apply List.mem_map.mpr
    exact ⟨r,by simp [selected,words_spec,hw,hs,hc],rfl⟩

private theorem board_orbit {w v : Word} : InBoardOrbit (board w) (board v) ↔ Related w v := by
  constructor
  · rintro ⟨s,r,hs,hr,h⟩
    simpa [board_inj hs,board_inj hr] using h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

private theorem selected_representative {n : Nat} {t : Int} (w : Word)
    (hw : width w = n) (hs : score none w = t) :
    ∃ r, Related w r ∧ board r ∈ classBoards n t ∧
      ∀ v, Related w v → board v ∈ classBoards n t → v = r := by
  by_cases hn : n = 6
  · rw [hn] at hw ⊢
    have ht : t = 2 := by
      rcases (square_words w).mp hw with rfl | rfl <;> exact hs.symm
    rw [ht]
    refine ⟨[A,A,A], Or.inr (Or.inr ⟨hw,rfl⟩), mem_class.mpr ⟨rfl,rfl,by decide⟩, ?_⟩
    intro v _ hv
    simpa [canonical] using (mem_class.mp hv).2.2
  · obtain ⟨r,hr,hk,uniq⟩ := unique_representative w
    have hv₁ : width r = n := by rcases hr with rfl | rfl <;> simp_all [reverse_width]
    have hv₂ : score none r = t := by rcases hr with rfl | rfl <;> simp_all [reverse_score]
    refine ⟨r,hr.elim Or.inl (fun e => Or.inr (Or.inl e)),
      mem_class.mpr ⟨hv₁,hv₂,by simpa [canonical,hn] using hk⟩, ?_⟩
    intro v hv hc
    have hk' : keeps v := by simpa [canonical,hn] using (mem_class.mp hc).2.2
    apply uniq v _ hk'
    rcases hv with h | h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · omega

/-- Every legal board occurs in the symmetry class of exactly one listed board,
at its own geometric crossing count. -/
theorem one_per_board_orbit {p : Board} (hp : legal p) :
    let n := p.length
    let t : Int := (sweep (boundary none) p).1
    ∃ r, InBoardOrbit p r ∧ r ∈ classBoards n t ∧
      ∀ q, InBoardOrbit p q → q ∈ classBoards n t → q = r := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ((boards_spec p.length p).mpr ⟨hp,rfl⟩)
  dsimp only
  rw [width_of_board,board_crossings]
  obtain ⟨r,hr,hmem,hu⟩ := selected_representative w rfl rfl
  refine ⟨board r,board_orbit.mpr hr,hmem,?_⟩
  rintro q ⟨s,v,he,rfl,hsv⟩ hq
  exact congrArg board (hu v (by simpa [board_inj he] using hsv) hq)

/-- Twice the number of actual classes equals oriented plus palindrome counts,
with one paired pair of square orientations subtracted at (6,2). -/
theorem classes_twice (n : Nat) (t : Int) :
    2*classes n t = SixRowBoards.countBoards n t + palindromes n t -
      (if n = 6 ∧ t = 2 then 2 else 0) := by
  rw [count_eq]
  by_cases hn : n = 6
  · subst n
    by_cases ht : t = 2
    · subst t; decide
    · have ha : score none [A,A,A] = 2 := rfl
      have hb : score none [B,B] = 2 := rfl
      have hw : words 6 = [[A,A,A],[B,B]] := by decide
      simp [classes,classBoards,palindromes,selected,oriented,count,hw,ha,hb,Ne.symm ht,ht]
  · have hc : canonical n = keeps := by funext w; simp [canonical, hn]
    have h := reversal_orbits n t
    have he : (selected n t).length = (words n).countP (fun w => decide (score none w = t)) := by
      simp [selected,List.countP_eq_length_filter]
    rw [he] at h
    simp only [classes,classBoards,List.length_map, hc, if_neg hn, palindromes,
      oriented,count, hn, false_and, if_false, Int.sub_zero, ← List.countP_eq_length_filter]
    omega

end SixRowOrbits
