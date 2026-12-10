import ColumnTilings
import SevenRows

/-! Connect the column-by-column exact-cover model to the rectangle orbit sum.
The two actions below operate on boards. Inside a six-column slab we also check
the top-left corner of every possible rectangle under both coordinate reflections. -/
namespace SevenRowBoards

open SevenRows
open ColumnTilings (Board Column Tiled sevenSlab encode)

def index : SevenRows.Slab → Fin 3
  | .top => 0 | .middle => 1 | .bottom => 2

private def letter (i : Fin 3) : SevenRows.Slab :=
  if i = 0 then .top else if i = 1 then .middle else .bottom

private theorem index_letter : ∀ i, index (letter i) = i := by decide
private theorem letter_index (a : SevenRows.Slab) : letter (index a) = a := by cases a <;> rfl

/-- The column placements, read from a word in the orbit calculation. -/
def render (w : Word) : Board := encode sevenSlab ((toList w).map index)

def legal (p : Board) := Tiled (List.replicate 7 0) (List.replicate 7 0) p

theorem render_injective {w v : Word} (h : render w = render v) : w = v := by
  apply toList_injective
  have he := congrArg (List.map letter) (ColumnTilings.seven_encode_injective h)
  simpa [List.map_map,Function.comp_def,letter_index] using he

theorem legal_iff (p : Board) : legal p ↔ ∃ w, render w = p := by
  rw [legal,ColumnTilings.seven_row_factorization]
  constructor
  · rintro ⟨xs,rfl,_⟩
    obtain ⟨w,hw⟩ := toList_surjective (xs.map letter)
    exact ⟨w,by simp [render,hw,List.map_map,Function.comp_def,index_letter]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,rfl,fun _ h => ColumnTilings.seven_encode_injective h⟩

theorem render_width (w : Word) : (render w).length = 6*(toList w).length := by
  simp [render, ColumnTilings.seven_width]

/-- A column word advances by its code: a carry covers one row, and a new
rectangle begins at a code matching the height of the tile. -/
private def startsAt : Column → Nat → Nat → Bool
  | [], _, _ => false
  | c :: cs, y, h =>
    if y = 0 then c == h else if y < c then false else startsAt cs (y-c) h

def tileHeight (tall : Bool) := if tall then 3 else 2
def tileWidth (tall : Bool) := if tall then 2 else 3

/-- A candidate tile anchored at its top-left corner inside a six-column slab. -/
def tileAt (b : Board) (tall : Bool)
    (x : Fin (7 - tileWidth tall)) (y : Fin (8 - tileHeight tall)) : Bool :=
  startsAt (b.getD x.val []) y.val (tileHeight tall)

private def band (a : SevenRows.Slab) := (sevenSlab (index a)).columns

/-- Horizontal reflection inside one slab preserves tile positions as a set.
Vertical reflection gives the flipped slab. Fin.rev sends an anchor x to
6 - width - x and y to 7 - height - y, respectively. -/
theorem slab_coordinate_reflections (a : SevenRows.Slab) (tall : Bool) :
    ∀ x y, tileAt (band a) tall x y = tileAt (band a) tall x.rev y ∧
      tileAt (band a) tall x y = tileAt (band (flip a)) tall x y.rev := by
  cases a <;> cases tall <;> decide +kernel

def topBottom (p : Board) : Board := p.map List.reverse

-- Slabs have six columns and are themselves left-right symmetric. A scan
-- stores tile starts in the leftmost column of each tile, so a horizontal
-- mirror reverses the slabs while preserving their internal scan codes.
private def reverseChunks : Nat → Board → Board
  | 0, _ => []
  | n+1, p => reverseChunks n (p.drop 6) ++ p.take 6

def leftRight (p : Board) : Board := reverseChunks (p.length / 6) p

private theorem rev_chunks_list (xs : List (Fin 3)) :
    reverseChunks xs.length (encode sevenSlab xs) = encode sevenSlab xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have len : (sevenSlab a).columns.length = 6 := (by decide : ∀ i, (sevenSlab i).columns.length = 6) a
    change reverseChunks xs.length (((sevenSlab a).columns ++ encode sevenSlab xs).drop 6) ++
      ((sevenSlab a).columns ++ encode sevenSlab xs).take 6 = _
    rw [← len,List.take_left,List.drop_left,ih,List.reverse_cons]
    simp [encode]

theorem render_reverse (w : Word) : leftRight (render w) = render (reverse w) := by
  simp only [leftRight,render,ColumnTilings.seven_width,toList_reverse,List.map_reverse]
  rw [show ∀ n : Nat, 6*n/6=n by intro n; omega,rev_chunks_list]

private theorem flip_list (xs : List SevenRows.Slab) :
    topBottom (encode sevenSlab (xs.map index)) = encode sevenSlab ((xs.map flip).map index) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have block : topBottom (band a) = band (flip a) := by cases a <;> decide
    change topBottom (band a ++ encode sevenSlab (xs.map index)) =
      band (flip a) ++ encode sevenSlab ((xs.map flip).map index)
    unfold topBottom at block ih ⊢
    rw [List.map_append,block,ih]

theorem render_complement (w : Word) : topBottom (render w) = render (complement w) := by
  simp only [render,toList_complement,flip_list]

/-- Test the top-left anchor of a tile in the original sequence of placed columns. -/
def hasTile (p : Board) (x y : Nat) (tall : Bool) : Bool :=
  startsAt (p.getD x []) y (tileHeight tall)

def lay (xs : List SevenRows.Slab) := encode sevenSlab (xs.map index)

/-- No placed rectangle extends across a slab boundary. -/
theorem anchors_inside_slab (a : SevenRows.Slab) (tall : Bool) :
    ∀ (x : Fin 6) (y : Fin 7), hasTile (band a) x.val y.val tall = true →
      x.val < 7-tileWidth tall ∧ y.val < 8-tileHeight tall := by
  cases a <;> cases tall <;> decide +kernel

private theorem lay_length (xs : List SevenRows.Slab) : (lay xs).length = 6*xs.length := by
  simp [lay, ColumnTilings.seven_width]

private theorem lay_append (xs ys : List SevenRows.Slab) :
    lay (xs++ys) = lay xs ++ lay ys := by simp [lay,encode,List.flatMap_append]

private theorem lay_reverse (xs : List SevenRows.Slab) : leftRight (lay xs) = lay xs.reverse := by
  simp only [leftRight,lay,ColumnTilings.seven_width,List.map_reverse]
  rw [show ∀ n : Nat, 6*n/6=n by intro n; omega,rev_chunks_list]

private theorem in_slab (ls rs : List SevenRows.Slab) (a : SevenRows.Slab) (tall : Bool)
    (x : Fin (7-tileWidth tall)) (y : Fin (8-tileHeight tall)) :
    hasTile (lay (ls++a::rs)) (6*ls.length+x.val) y.val tall = tileAt (band a) tall x y := by
  have hb : (band a).length = 6 := by cases a <;> rfl
  have hx : x.val < 6 := by have := x.isLt; cases tall <;> simp_all [tileWidth] <;> omega
  rw [lay_append]
  change startsAt (((lay ls) ++ (band a ++ lay rs)).getD _ []) _ _ = _
  simp only [tileAt,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [lay_length]; omega),lay_length]
  rw [show 6*ls.length+x.val-6*ls.length=x.val by omega]
  rw [List.getElem?_append_left (by rw [hb]; exact hx)]

/-- The global anchors are reflected in the full board, directly on its placement
codes. For an anchor (X,Y) of an h-by-w tile, the target anchors are
(boardWidth - X - w,Y) and (X,7 - Y - h). The arbitrary prefix and suffix
select any slab in a nonempty tiling. -/
theorem board_coordinate_reflections (ls rs : List SevenRows.Slab) (a : SevenRows.Slab)
    (tall : Bool) (x : Fin (7-tileWidth tall)) (y : Fin (8-tileHeight tall)) :
    let p := lay (ls ++ a :: rs)
    let X := 6*ls.length + x.val
    hasTile p X y.val tall =
      hasTile (leftRight p) (p.length-X-tileWidth tall) y.val tall ∧
    hasTile p X y.val tall =
      hasTile (topBottom p) X (7-y.val-tileHeight tall) tall := by
  dsimp only
  have hy : 7-y.val-tileHeight tall = y.rev.val := by
    have := y.isLt
    cases tall <;> simp_all [Fin.rev,tileHeight] <;> omega
  have hx : (lay (ls ++ a :: rs)).length-(6*ls.length+x.val)-tileWidth tall =
      6*rs.length+x.rev.val := by
    rw [lay_length,List.length_append,List.length_cons]
    have := x.isLt
    cases tall <;> simp_all [Fin.rev,tileWidth] <;> omega
  obtain ⟨h1,h2⟩ := slab_coordinate_reflections a tall x y
  constructor
  · rw [lay_reverse,hx,List.reverse_append,List.reverse_cons,List.append_assoc]
    change hasTile (lay (ls++a::rs)) _ _ _ =
      hasTile (lay (rs.reverse++a::ls.reverse)) _ _ _
    rw [← List.length_reverse (as := rs),in_slab,in_slab]
    exact h1
  · rw [show topBottom (lay (ls ++ a :: rs)) = lay ((ls ++ a :: rs).map flip) from flip_list _]
    rw [List.map_append,List.map_cons,hy,in_slab]
    rw [← List.length_map (f := flip) (as := ls),in_slab]
    exact h2

/-- Orbit of the actual column board under two axis reflections and their product. -/
def InBoardOrbit (p q : Board) : Prop :=
  q = p ∨ q = topBottom p ∨ q = leftRight p ∨ q = topBottom (leftRight p)

theorem orbit_correspondence (w : Word) (p : Board) :
    InBoardOrbit (render w) p ↔ ∃ v, InOrbit w v ∧ render v = p := by
  simp only [InBoardOrbit,render_reverse,render_complement,InOrbit]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl,rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)),rfl⟩
  · rintro ⟨v,(rfl | rfl | rfl | rfl),rfl⟩ <;> simp

/-- Weight of the unique chosen representative. On an illegal scan its value is zero. -/
noncomputable def boardWeight (p : Board) : Nat := by
  classical
  exact if h : ∃ w, render w = p then representative (Classical.choose h) else 0

private theorem weight_render (w : Word) : boardWeight (render w) = representative w := by
  classical
  have h : ∃ v, render v = render w := ⟨w,rfl⟩
  simp [boardWeight,h,render_injective (Classical.choose_spec h)]

theorem unique_board_representative (p : Board) (hp : legal p) :
    ∃ r, InBoardOrbit p r ∧ boardWeight r = 1 ∧
      ∀ q, InBoardOrbit p q → boardWeight q = 1 → q = r := by
  obtain ⟨w,rfl⟩ := (legal_iff p).mp hp
  obtain ⟨v,hv,hr,hu⟩ := unique_representative w
  refine ⟨render v,(orbit_correspondence w _).mpr ⟨v,hv,rfl⟩, (weight_render v).trans hr, ?_⟩
  intro q hq h1
  obtain ⟨t,ht,rfl⟩ := (orbit_correspondence w _).mp hq
  exact congrArg render (hu t ht ((weight_render t).symm.trans h1))

theorem legal_width (p : Board) (hp : legal p) : ∃ k, p.length = 6*k := by
  obtain ⟨w,rfl⟩ := (legal_iff p).mp hp
  exact ⟨_, render_width w⟩

def sumBoards (k : Nat) (weight : Board → Nat) :=
  sumWords (k%2 == 1) (k/2) (fun w => weight (render w))

/-- Every legal board of width 6k occurs once in this sum. -/
theorem board_multiplicity (k : Nat) (p : Board) (hp : legal p) :
    sumBoards k (fun q => if q = p then 1 else 0) = if p.length = 6*k then 1 else 0 := by
  obtain ⟨w,rfl⟩ := (legal_iff p).mp hp
  have inj (v : Word) : render v = render w ↔ v = w :=
    ⟨render_injective,fun h => congrArg render h⟩
  simp only [sumBoards,inj,word_multiplicity,render_width]
  have hk : 2*(k/2)+(if (k%2 == 1) then 1 else 0) = k := by split <;> simp_all <;> omega
  rw [hk]
  split <;> split <;> omega

/-- Exact count on legal boards of width 6k. The sum counts each board of
this width once, and the weight selects one board from each symmetry class. -/
theorem seven_row_board_orbits (k : Nat) :
    (∀ p, legal p → ∃ r, InBoardOrbit p r ∧ boardWeight r = 1 ∧
      ∀ q, InBoardOrbit p q → boardWeight q = 1 → q = r) ∧
    (∀ p, legal p → sumBoards k (fun q => if q = p then 1 else 0) =
      if p.length = 6*k then 1 else 0) ∧
    sumBoards k boardWeight = (3^k + 1 + 3^((k+1)/2) + 3^(k/2)) / 4 := by
  exact ⟨unique_board_representative,board_multiplicity k,by
    simpa only [sumBoards,weight_render,orbitCount] using orbit_count_by_length k⟩

/-- Equation (60) after clearing its generating-function denominator,
with the coefficients counting geometric board orbits. -/
theorem geometric_generating_function_coefficients :
    let a := fun k => sumBoards k boardWeight
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 4 ∧ a 3 = 10 ∧
      ∀ k, a (k+4) + 12*a (k+1) = 4*a (k+3) + 9*a k := by
  dsimp only
  simpa only [sumBoards,weight_render,orbitCount] using generating_function_coefficients

#print axioms board_coordinate_reflections
#print axioms seven_row_board_orbits
#print axioms geometric_generating_function_coefficients

end SevenRowBoards
