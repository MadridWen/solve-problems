import Std

/-! A350191(3n-2) = A309260(n), with radius r = n-1.
    Lists enumerate occupied cells. Reordering a list does not affect its orbit.
    Only Lean's bundled standard library is required. -/
namespace RookBoards

structure Cell where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

inductive Axis where | x | y | z
  deriving DecidableEq

def coord : Axis → Cell → Nat
  | .x => Cell.x
  | .y => Cell.y
  | .z => Cell.z

def Triangle (r : Nat) (p : Cell) : Prop := p.x + p.y + p.z = 3*r

def Hexagon (r : Nat) (p : Cell) : Prop :=
  Triangle r p ∧ ∀ a, coord a p ≤ 2*r

def Legal (board : Cell → Prop) (ps : List Cell) : Prop :=
  (∀ p ∈ ps, board p) ∧ ∀ a, (ps.map (coord a)).Nodup

private def staircase : Nat → Nat
  | 0 => 0
  | n+1 => staircase n + n

/-- A lower bound for the sum of distinct natural numbers, with its rigidity case. -/
private theorem distinct_sum (xs : List Nat) (nd : xs.Nodup) :
    staircase xs.length ≤ xs.sum ∧
    (staircase xs.length = xs.sum → ∀ x ∈ xs, x < xs.length) := by
  by_cases empty : xs = []
  · subst xs
    simp [staircase]
  let top := xs.max empty
  have in_range : xs ⊆ List.range (top + 1) := by
    intro x hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (List.le_max_of_mem hx))
  have size := nd.length_le_of_subset in_range
  simp only [List.length_range] at size
  have perm := List.perm_cons_erase (List.max_mem empty)
  let rest := xs.erase top
  have len : xs.length = rest.length + 1 := perm.length_eq
  have sum : xs.sum = top + rest.sum := perm.sum_nat
  have smaller : rest.length < xs.length := by omega
  have ih := (distinct_sum rest (List.nodup_cons.mp (perm.nodup_iff.mp nd)).2).1
  have step : staircase xs.length = staircase rest.length + rest.length := by
    rw [len, staircase]
  constructor
  · omega
  · intro h x hx
    have bound : x ≤ top := List.le_max_of_mem hx
    omega
termination_by xs.length

private theorem twice_staircase (m : Nat) : 2 * staircase m + m = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [staircase, Nat.mul_add, Nat.mul_succ, Nat.succ_mul]
    omega

private theorem coordinate_total {r : Nat} (ps : List Cell)
    (onBoard : ∀ p ∈ ps, Triangle r p) :
    (ps.map Cell.x).sum + (ps.map Cell.y).sum + (ps.map Cell.z).sum = ps.length * (3*r) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := onBoard p (by simp)
    have ht := ih (by intro q h; exact onBoard q (by simp [h]))
    unfold Triangle at hp
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

private theorem coordinate_bounds {r : Nat} {ps : List Cell} (h : Legal (Triangle r) ps) :
    3 * staircase ps.length ≤ ps.length * (3*r) := by
  have total := coordinate_total ps h.1
  have bx := (distinct_sum _ (h.2 .x)).1
  have by' := (distinct_sum _ (h.2 .y)).1
  have bz := (distinct_sum _ (h.2 .z)).1
  simp only [List.length_map, coord] at bx by' bz
  omega

/-- Every nonattacking placement on the triangle has at most 2r+1 rooks. -/
theorem size_le {r : Nat} {ps : List Cell} (h : Legal (Triangle r) ps) :
    ps.length ≤ 2*r+1 := by
  have bound := coordinate_bounds h
  have square := twice_staircase ps.length
  by_cases pos : 0 < ps.length
  · apply Nat.le_of_mul_le_mul_left (c := ps.length) _ pos
    have comm : ps.length * (3*r) = 3*(ps.length*r) := by grind
    have expand : ps.length * (2*r+1) = 2*(ps.length*r) + ps.length := by grind
    omega
  · omega

private theorem staircase_at_capacity (r : Nat) :
    staircase (2*r+1) = (2*r+1)*r := by
  have sq := twice_staircase (2*r+1)
  have expand : (2*r+1)*(2*r+1) = 2*((2*r+1)*r) + (2*r+1) := by grind
  omega

/-- At capacity, each occupied cell belongs to the central hexagon. -/
theorem confined {r : Nat} {ps : List Cell}
    (legal : Legal (Triangle r) ps) (cap : ps.length = 2*r+1) :
    ∀ p ∈ ps, Hexagon r p := by
  have total := coordinate_total ps legal.1
  have bx := distinct_sum _ (legal.2 .x)
  have by' := distinct_sum _ (legal.2 .y)
  have bz := distinct_sum _ (legal.2 .z)
  simp only [List.length_map, coord] at bx by' bz
  have exactSum : ps.length * (3*r) = 3 * staircase ps.length := by
    rw [cap, staircase_at_capacity]
    grind
  intro p hp
  refine ⟨legal.1 p hp, ?_⟩
  intro a
  cases a with
  | x =>
    have := bx.2 (by omega) p.x (List.mem_map_of_mem hp)
    simp only [coord]; omega
  | y =>
    have := by'.2 (by omega) p.y (List.mem_map_of_mem hp)
    simp only [coord]; omega
  | z =>
    have := bz.2 (by omega) p.z (List.mem_map_of_mem hp)
    simp only [coord]; omega

/-- The explicit placement uses a cyclic shift of the row numbers for the second
coordinate. Its two branches give alternating values for the third coordinate. -/
def witnessCell (r i : Nat) : Cell :=
  if i ≤ r then ⟨i, i+r, 2*r-2*i⟩ else ⟨i, i-r-1, 4*r+1-2*i⟩

def witness (r : Nat) : List Cell := (List.range (2*r+1)).map (witnessCell r)

private theorem witness_on {r i : Nat} (hi : i < 2*r+1) : Hexagon r (witnessCell r i) := by
  constructor
  · unfold Triangle witnessCell
    split <;> dsimp <;> omega
  · intro a
    cases a <;> simp only [coord, witnessCell] <;> split <;> dsimp <;> omega

private theorem witness_injective {r i j : Nat} (hi : i < 2*r+1) (hj : j < 2*r+1)
    (a : Axis) (h : coord a (witnessCell r i) = coord a (witnessCell r j)) : i = j := by
  cases a <;> simp only [coord, witnessCell] at h <;>
    (split at h <;> split at h <;> dsimp at h <;> omega)

theorem witness_attains (r : Nat) :
    (witness r).length = 2*r+1 ∧ Legal (Hexagon r) (witness r) := by
  refine ⟨by simp [witness], ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact witness_on (List.mem_range.mp hi)
  · intro a
    unfold witness
    rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne equal
    exact ne (witness_injective (List.mem_range.mp hi) (List.mem_range.mp hj) a equal)

theorem hex_to_triangle {r : Nat} {ps : List Cell} (h : Legal (Hexagon r) ps) :
    Legal (Triangle r) ps := ⟨fun p hp => (h.1 p hp).1, h.2⟩

def Maximum (board : Cell → Prop) (ps : List Cell) : Prop :=
  Legal board ps ∧ ∀ qs, Legal board qs → qs.length ≤ ps.length

theorem triangle_max_iff (r : Nat) (ps : List Cell) :
    Maximum (Triangle r) ps ↔ Legal (Triangle r) ps ∧ ps.length = 2*r+1 := by
  obtain ⟨size, legal⟩ := witness_attains r
  constructor
  · intro h
    exact ⟨h.1, Nat.le_antisymm (size_le h.1)
      (size ▸ h.2 _ (hex_to_triangle legal))⟩
  · rintro ⟨h, cap⟩
    exact ⟨h, fun _ hq => cap ▸ size_le hq⟩

theorem hexagon_max_iff (r : Nat) (ps : List Cell) :
    Maximum (Hexagon r) ps ↔ Legal (Hexagon r) ps ∧ ps.length = 2*r+1 := by
  obtain ⟨size, legal⟩ := witness_attains r
  constructor
  · intro h
    exact ⟨h.1, Nat.le_antisymm (size_le (hex_to_triangle h.1))
      (size ▸ h.2 _ legal)⟩
  · rintro ⟨h, cap⟩
    exact ⟨h, fun _ hq => cap ▸ size_le (hex_to_triangle hq)⟩

/-- Equality of maximum placements in fixed coordinates, for arbitrary radius. -/
theorem same_placements (r : Nat) (ps : List Cell) :
    Maximum (Triangle r) ps ↔ Maximum (Hexagon r) ps := by
  rw [triangle_max_iff, hexagon_max_iff]
  constructor
  · rintro ⟨h, cap⟩
    exact ⟨⟨confined h cap, h.2⟩, cap⟩
  · rintro ⟨h, cap⟩
    exact ⟨hex_to_triangle h, cap⟩

/-- Every coordinate of a maximum placement takes every value from 0 to 2r. -/
theorem fills_axis {r : Nat} {ps : List Cell} (h : Maximum (Hexagon r) ps)
    (a : Axis) (j : Nat) (hj : j ≤ 2*r) : ∃ p ∈ ps, coord a p = j := by
  obtain ⟨legal, cap⟩ := (hexagon_max_iff r ps).mp h
  apply List.mem_map.mp
  apply Classical.byContradiction
  intro absent
  have nd := List.nodup_cons.mpr ⟨absent, legal.2 a⟩
  have sub : j :: ps.map (coord a) ⊆ List.range (2*r+1) := by
    intro v hv
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hv with eq | member
    · omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
      have := (legal.1 p hp).2 a
      omega
  have count := nd.length_le_of_subset sub
  simp [cap] at count
  omega

/-! Centered signed coordinates. The grid's linear symmetries permute three
axes and optionally negate all three. Lattice translations have coordinate
sum zero. A permutation of the occupied list forgets the order of the rooks. -/
structure AxisPerm where
  apply : Axis → Axis
  inverse : Axis → Axis
  left_inv : ∀ a, inverse (apply a) = a
  right_inv : ∀ a, apply (inverse a) = a

private def centered (r : Nat) (p : Cell) (a : Axis) : Int :=
  (coord a p : Int) - (r : Int)

private def orient (flip : Bool) (v : Int) : Int := if flip then -v else v

private def imagePoint (r : Nat) (perm : AxisPerm) (flip : Bool)
    (shift : Axis → Int) (p : Cell) (a : Axis) : Int :=
  orient flip (centered r p (perm.apply a)) + shift a

private def Matches (r : Nat) (ps qs : List Cell) (perm : AxisPerm)
    (flip : Bool) (shift : Axis → Int) : Prop :=
  (ps.map (imagePoint r perm flip shift)).Perm (qs.map (centered r))

/-- Shape equivalence in the full grid, allowing the triangle outline to move. -/
def GridCongruent (r : Nat) (ps qs : List Cell) : Prop :=
  ∃ perm flip shift, shift Axis.x + shift Axis.y + shift Axis.z = 0 ∧
    Matches r ps qs perm flip shift

/-- Equivalence under the centered symmetries of the hexagonal board. -/
def HexCongruent (r : Nat) (ps qs : List Cell) : Prop :=
  ∃ perm flip, Matches r ps qs perm flip (fun _ => 0)

private theorem centered_bounded {r : Nat} {ps : List Cell}
    (h : Maximum (Hexagon r) ps) {p : Cell} (hp : p ∈ ps) (a : Axis) :
    -(r : Int) ≤ centered r p a ∧ centered r p a ≤ (r : Int) := by
  have := (h.1.1 p hp).2 a
  unfold centered
  omega

/-- Even if one allows a translation, two maximum configurations can only
match with zero translation. Both endpoints of each coordinate range occur. -/
private theorem shift_zero {r : Nat} {ps qs : List Cell} (hp : Maximum (Hexagon r) ps)
    (hq : Maximum (Hexagon r) qs) {perm : AxisPerm} {flip : Bool} {shift : Axis → Int}
    (h : Matches r ps qs perm flip shift) : ∀ a, shift a = 0 := by
  intro a
  have bounds (p : Cell) (mem : p ∈ ps) :
      -(r : Int) ≤ imagePoint r perm flip shift p a ∧
      imagePoint r perm flip shift p a ≤ (r : Int) := by
    have inTarget := h.mem_iff.mp (List.mem_map_of_mem (f := imagePoint r perm flip shift) mem)
    obtain ⟨q, hqmem, eq⟩ := List.mem_map.mp inTarget
    rw [← congrFun eq a]
    exact centered_bounded hq hqmem a
  obtain ⟨lo, hlo, eqLo⟩ := fills_axis hp (perm.apply a) 0 (Nat.zero_le _)
  obtain ⟨hi, hhi, eqHi⟩ := fills_axis hp (perm.apply a) (2*r) (Nat.le_refl _)
  have low := bounds lo hlo
  have high := bounds hi hhi
  cases flip <;> simp [imagePoint, centered, orient, eqLo, eqHi] at low high <;> omega

theorem same_symmetries {r : Nat} {ps qs : List Cell}
    (hp : Maximum (Hexagon r) ps) (hq : Maximum (Hexagon r) qs) :
    GridCongruent r ps qs ↔ HexCongruent r ps qs := by
  constructor
  · rintro ⟨perm, flip, shift, _, hmatch⟩
    have zero : shift = fun _ => 0 := funext (shift_zero hp hq hmatch)
    exact ⟨perm, flip, zero ▸ hmatch⟩
  · rintro ⟨perm, flip, hmatch⟩
    exact ⟨perm, flip, fun _ => 0, rfl, hmatch⟩

private def linear (perm : AxisPerm) (flip : Bool) (v : Axis → Int) (a : Axis) : Int :=
  orient flip (v (perm.apply a))

private def AxisPerm.id : AxisPerm := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

private def AxisPerm.reverse (p : AxisPerm) : AxisPerm :=
  ⟨p.inverse, p.apply, p.right_inv, p.left_inv⟩

private def AxisPerm.combine (p q : AxisPerm) : AxisPerm :=
  ⟨p.apply ∘ q.apply, q.inverse ∘ p.inverse,
   fun a => by simp [p.left_inv, q.left_inv],
   fun a => by simp [p.right_inv, q.right_inv]⟩

private theorem centered_match (r : Nat) (ps qs : List Cell) (perm : AxisPerm) (flip : Bool) :
    Matches r ps qs perm flip (fun _ => 0) ↔
    ((ps.map (centered r)).map (linear perm flip)).Perm (qs.map (centered r)) := by
  have equal : imagePoint r perm flip (fun _ => 0) = linear perm flip ∘ centered r := by
    funext p a
    simp [imagePoint, linear]
  simp [Matches, List.map_map, equal]

/-- The geometric relation used in the hexagon quotient is already an
equivalence (composition, inverse, and reordering do not enlarge its orbits). -/
theorem hex_equivalence (r : Nat) : Equivalence (HexCongruent r) := by
  constructor
  · intro ps
    refine ⟨AxisPerm.id, false, (centered_match ..).mpr ?_⟩
    have unit : linear AxisPerm.id false = id := by funext v a; rfl
    simp [unit]
  · rintro ps qs ⟨perm, flip, h⟩
    refine ⟨perm.reverse, flip, (centered_match ..).mpr ?_⟩
    have paired := ((centered_match ..).mp h).symm.map (linear perm.reverse flip)
    have cancel (v : Axis → Int) : linear perm.reverse flip (linear perm flip v) = v := by
      funext a
      cases flip <;> simp [linear, orient, AxisPerm.reverse, perm.right_inv]
    simpa only [List.map_map, Function.comp_def, cancel] using paired
  · rintro ps qs us ⟨p, f, h⟩ ⟨q, g, h'⟩
    refine ⟨p.combine q, f.xor g, (centered_match ..).mpr ?_⟩
    have paired := (((centered_match ..).mp h).map (linear q g)).trans ((centered_match ..).mp h')
    have compose (v : Axis → Int) :
        linear q g (linear p f v) = linear (p.combine q) (f.xor g) v := by
      funext a
      cases f <;> cases g <;> simp [linear, orient, AxisPerm.combine]
    simpa only [List.map_map, Function.comp_def, compose] using paired

/-- Quotients forget rook ordering and identify configurations under the
specified geometric transformations. -/
def Classes (valid : List Cell → Prop) (rel : List Cell → List Cell → Prop) :=
  Quot (fun p q : {ps // valid ps} => rel p.val q.val)

abbrev TriangleClasses (r : Nat) := Classes (Maximum (Triangle r)) (GridCongruent r)
abbrev HexagonClasses (r : Nat) := Classes (Maximum (Hexagon r)) (HexCongruent r)

/-- The two types of symmetry classes are equal for every radius r. -/
theorem same_classes (r : Nat) : TriangleClasses r = HexagonClasses r := by
  have boards : Maximum (Triangle r) = Maximum (Hexagon r) :=
    funext fun ps => propext (same_placements r ps)
  unfold TriangleClasses HexagonClasses Classes
  rw [boards]
  apply congrArg Quot
  funext p q
  exact propext (same_symmetries p.property q.property)

/-- Having exactly k elements means having mutually inverse maps to Fin k. -/
def HasCount (α : Type) (k : Nat) : Prop :=
  ∃ (encode : α → Fin k) (decode : Fin k → α),
    (∀ x, decode (encode x) = x) ∧ ∀ i, encode (decode i) = i

/-- A350191(3r+1) and A309260(r+1) have the same count under their stated
symmetry conventions. The proof is uniform, including the single cell r=0. -/
theorem oeis_count_iff (r k : Nat) :
    HasCount (TriangleClasses r) k ↔ HasCount (HexagonClasses r) k := by
  rw [same_classes]

/-! Finiteness is established independently of equality of the quotient types.
The covering lists below are mathematical witnesses and need not be evaluated. -/
private def cells (r : Nat) : List Cell :=
  let rows := List.range (2*r+1)
  rows.flatMap fun x => rows.flatMap fun y => rows.map fun z => ⟨x,y,z⟩

private theorem covers_cell {r : Nat} {p : Cell} (hp : Hexagon r p) : p ∈ cells r := by
  have hx := hp.2 .x
  have hy := hp.2 .y
  have hz := hp.2 .z
  simp only [coord] at hx hy hz
  exact List.mem_flatMap.mpr ⟨p.x, List.mem_range.mpr (by omega), List.mem_flatMap.mpr
    ⟨p.y, List.mem_range.mpr (by omega), List.mem_map.mpr
      ⟨p.z, List.mem_range.mpr (by omega), rfl⟩⟩⟩

private def words (alphabet : List Cell) : Nat → List (List Cell)
  | 0 => [[]]
  | m+1 => alphabet.flatMap fun p => (words alphabet m).map (p :: ·)

private theorem covers_word (xs alphabet : List Cell) (h : xs ⊆ alphabet) :
    xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons p ps ih =>
    apply List.mem_flatMap.mpr
    refine ⟨p, h (by simp), List.mem_map.mpr ⟨ps, ih ?_, rfl⟩⟩
    intro q hq
    exact h (by simp [hq])

private theorem distinct_cover {α : Type} (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ a, a ∈ xs ↔ a ∈ ys := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, same⟩ := ih
    by_cases present : x ∈ ys
    · exact ⟨ys, nd, fun a => by simp only [List.mem_cons, same]; grind⟩
    · exact ⟨x::ys, List.nodup_cons.mpr ⟨present, nd⟩, fun a => by simp [same]⟩

private theorem count_of_cover {α : Type} (xs : List α) (covers : ∀ a, a ∈ xs) :
    ∃ k, HasCount α k := by
  classical
  obtain ⟨ys, nd, same⟩ := distinct_cover xs
  let encode (a : α) : Fin ys.length :=
    ⟨ys.idxOf a, List.idxOf_lt_length_iff.mpr ((same a).mp (covers a))⟩
  refine ⟨ys.length, encode, fun i => ys[i.val], ?_, ?_⟩
  · intro a
    exact List.getElem_idxOf (encode a).isLt
  · intro i
    exact Fin.ext (nd.idxOf_getElem i.val i.isLt)

private theorem hex_count_exists (r : Nat) : ∃ k, HasCount (HexagonClasses r) k := by
  classical
  let toClass (ps : List Cell) : Option (HexagonClasses r) :=
    if h : Maximum (Hexagon r) ps then some (Quot.mk _ ⟨ps, h⟩) else none
  let candidates := words (cells r) (2*r+1)
  apply count_of_cover (candidates.filterMap toClass)
  intro q
  obtain ⟨⟨ps, hp⟩, rfl⟩ := Quot.exists_rep q
  obtain ⟨legal, cap⟩ := (hexagon_max_iff r ps).mp hp
  apply List.mem_filterMap.mpr
  refine ⟨ps, ?_, by simp [toClass, hp]⟩
  change ps ∈ words (cells r) (2*r+1)
  rw [← cap]
  exact covers_word ps _ (fun p h => covers_cell (legal.1 p h))

/-- Both OEIS class counts exist as finite natural numbers and agree. -/
theorem common_finite_count (r : Nat) :
    ∃ k, HasCount (TriangleClasses r) k ∧ HasCount (HexagonClasses r) k := by
  obtain ⟨k, h⟩ := hex_count_exists r
  exact ⟨k, (oeis_count_iff r k).mpr h, h⟩

end RookBoards
