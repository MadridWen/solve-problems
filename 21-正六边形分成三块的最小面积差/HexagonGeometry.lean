import Std

/-!
Integer lattice geometry for the two pentagons in a T-cut. The two coordinate
vectors are unit vectors at 60 degrees. On a grid line a primitive step is a
signed copy of (1,0), (0,1), or (1,-1).
-/
namespace HexagonGeometry

abbrev Point := Int × Int

/-- Hexagonal grid norm of the displacement. On grid lines this counts unit steps. -/
def edgeLength (p q : Point) : Int :=
  let u := q.1 - p.1
  let v := q.2 - p.2
  max (max (max u (-u)) (max v (-v))) (max (u+v) (-(u+v)))

def onGridLine (p q : Point) : Bool :=
  p.1 == q.1 || p.2 == q.2 || p.1 + p.2 == q.1 + q.2

/-- Every displacement of k steps in one of the six grid directions has length k. -/
theorem grid_units (x y k : Int) (hk : 0 ≤ k) :
    [(x+k,y), (x-k,y), (x,y+k), (x,y-k), (x+k,y-k), (x-k,y+k)].map
        (edgeLength (x,y)) = List.replicate 6 k := by
  simp [edgeLength, List.replicate_succ]
  omega

def cyclicEdges {α : Type} (f : Point → Point → α) : List Point → List α
  | [] => []
  | p :: ps => List.zipWith f (p :: ps) (ps ++ [p])

def rightVertices (n m w : Int) : List Point :=
  [(w, -n), (n, -n), (n, 0), (m, n-m), (w, n-m)]

def leftVertices (n m w : Int) : List Point :=
  [(w, n-m), (w, -n), (0, -n), (-n, 0), (-n, n-m)]

def roundedWidth (m : Int) : Int := (m + 2) / 4

theorem rounded_admissible {m : Int} (hm : 2 ≤ m) :
    1 ≤ roundedWidth m ∧ roundedWidth m < m := by
  unfold roundedWidth
  omega

/-- Ties are rounded upwards, including the case m = 2. -/
theorem rounded_nearest (m z : Int) :
    (m - 4 * roundedWidth m).natAbs ≤ (m - 4*z).natAbs := by
  unfold roundedWidth
  omega

/-- Two candidate chords x = a, a+1 leave between 2 and n-1 layers.
The hypotheses enclose the nonnegative square root between a and a+1. -/
theorem chord_bounds {n a : Int} (hn : 4 ≤ n) (ha : 0 ≤ a)
    (hlo : a^2 ≤ 3*n^2) (hhi : 3*n^2 < (a+1)^2) :
    3*n ≤ 2*a ∧ a+1 < 2*n := by
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_le_mul_of_nonneg_right hn hn0
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add,
    Int.mul_one] at hlo hhi
  constructor
  · apply Classical.byContradiction
    intro h
    have hle : (a+1)+(a+1) ≤ (n+n+n)+1 := by omega
    have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at hsq
    omega
  · apply Classical.byContradiction
    intro h
    have hle : n+n-1 ≤ a := by omega
    have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul,
      Int.mul_one] at hsq
    omega

theorem candidate_layers {n a x : Int} (hn : 4 ≤ n) (ha : 0 ≤ a)
    (hlo : a^2 ≤ 3*n^2) (hhi : 3*n^2 < (a+1)^2) (hx : x = a ∨ x = a+1) :
    2 ≤ x-n ∧ x-n < n := by
  have h := chord_bounds hn ha hlo hhi
  omega

theorem grid_edges (n m w : Int) :
    cyclicEdges onGridLine (rightVertices n m w) = List.replicate 5 true ∧
    cyclicEdges onGridLine (leftVertices n m w) = List.replicate 5 true := by
  simp [cyclicEdges, rightVertices, leftVertices, onGridLine, List.zipWith,
    List.replicate_succ]
  omega

theorem right_lengths {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    cyclicEdges edgeLength (rightVertices n m w) =
      [n-w, n, n-m, m-w, n+(n-m)] := by
  simp [cyclicEdges, rightVertices, edgeLength, List.zipWith]
  omega

theorem left_lengths {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    cyclicEdges edgeLength (leftVertices n m w) =
      [n+(n-m), w, n, n-m, n+w] := by
  simp [cyclicEdges, leftVertices, edgeLength, List.zipWith]
  omega

theorem edge_signature {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    let right := cyclicEdges edgeLength (rightVertices n m w)
    let left := cyclicEdges edgeLength (leftVertices n m w)
    (∀ t ∈ right ++ left, 0 < t) ∧
    right.countP (fun t => decide (n < t)) = 1 ∧
    left.countP (fun t => decide (n < t)) = 2 := by
  dsimp only
  rw [right_lengths hm hw hwm, left_lengths hm hw hwm]
  have h1 : ¬n < n-w := by omega
  have h2 : ¬n < n-m := by omega
  have h3 : ¬n < m-w := by omega
  have h4 : n < n+(n-m) := by omega
  have h5 : ¬n < w := by omega
  have h6 : n < n+w := by omega
  simp [List.countP_cons, h1, h2, h3, h4, h5, h6] <;> omega


theorem length_lists_not_perm {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    ¬List.Perm (cyclicEdges edgeLength (rightVertices n m w))
      (cyclicEdges edgeLength (leftVertices n m w)) := by
  intro h
  have equalCounts := h.countP_eq (fun t => decide (n < t))
  obtain ⟨_, hr, hl⟩ := edge_signature hm hw hwm
  omega

def capVertices (n m : Int) : List Point :=
  [(-n, n-m), (m, n-m), (0, n), (-n, n)]

/-- Signed shoelace sum. Its absolute value is area in unit lattice triangles. -/
def shoelace (vertices : List Point) : Int :=
  (cyclicEdges (fun p q => p.1*q.2 - p.2*q.1) vertices).sum

theorem signed_areas (n m w : Int) :
    shoelace (capVertices n m) = (n+m)^2 - n^2 ∧
    shoelace (rightVertices n m w) = 3*(n*n) - m*m - 4*(n*w) + 2*(m*w) ∧
    -shoelace (leftVertices n m w) = 3*(n*n) - 2*(n*m) + 4*(n*w) - 2*(m*w) := by
  simp [shoelace, cyclicEdges, capVertices, leftVertices, rightVertices,
    List.zipWith, Int.pow_succ, Int.add_mul, Int.mul_add, Int.sub_mul,
    Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_comm] <;> omega

theorem area_difference (n m w : Int) :
    shoelace (rightVertices n m w) + shoelace (leftVertices n m w) =
      (2*n-m)*(m-4*w) := by
  obtain ⟨_, hr, hl⟩ := signed_areas n m w
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm m 4 w, Int.mul_left_comm n 4 w]
  omega


/-- A corner of a region bounded by lines of the three lattice directions:
the point lies in all three closed strips and on two nonparallel boundary lines. -/
def stripCorner (loU hiU loV hiV loS hiS : Int) (p : Point) : Prop :=
  let u := p.1
  let v := p.2
  let s := u+v
  let onU := u = loU ∨ u = hiU
  let onV := v = loV ∨ v = hiV
  let onS := s = loS ∨ s = hiS
  loU ≤ u ∧ u ≤ hiU ∧ loV ≤ v ∧ v ≤ hiV ∧ loS ≤ s ∧ s ≤ hiS ∧
    ((onU ∧ onV) ∨ (onU ∧ onS) ∨ (onV ∧ onS))

theorem right_corners {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m)
    (u v : Int) :
    stripCorner w n (-n) (n-m) (-n) n (u,v) ↔ (u,v) ∈ rightVertices n m w := by
  simp [stripCorner, rightVertices, Prod.mk.injEq]
  omega

theorem left_corners {n m w : Int} (hm : m < n) (hw : 1 ≤ w) (hwm : w < m)
    (u v : Int) :
    stripCorner (-n) w (-n) (n-m) (-n) n (u,v) ↔ (u,v) ∈ leftVertices n m w := by
  simp [stripCorner, leftVertices, Prod.mk.injEq]
  omega

theorem cap_corners {n m : Int} (hm : m < n) (hm0 : 0 < m) (u v : Int) :
    stripCorner (-n) n (n-m) n (-n) n (u,v) ↔ (u,v) ∈ capVertices n m := by
  simp [stripCorner, capVertices, Prod.mk.injEq]
  omega


theorem rounded_residue (m : Int) :
    max (m-4*roundedWidth m) (-(m-4*roundedWidth m)) =
      min (m % 4) (4-m % 4) := by
  unfold roundedWidth
  omega

private theorem abs_product {k : Int} (hk : 0 ≤ k) (s : Int) :
    max (k*s) (-(k*s)) = k * max s (-s) := by
  by_cases hs : 0 ≤ s
  · have hp := Int.mul_nonneg hk hs
    rw [Int.max_eq_left (show -s ≤ s by omega), Int.max_eq_left (by omega)]
  · have hs' : 0 ≤ -s := by omega
    have hp := Int.mul_nonneg hk hs'
    rw [Int.mul_neg] at hp
    rw [Int.max_eq_right (show s ≤ -s by omega), Int.max_eq_right (by omega), Int.mul_neg]

private theorem spread_identity (p q r mean : Int) (total : p+q+r = 3*mean) :
    2 * (max (max p q) r - min (min p q) r) =
      max (2 * max (q-r) (r-q)) (3 * max (p-mean) (mean-p) + max (q-r) (r-q)) := by
  omega

/-- The doubled area spread of the explicit rounded T-cut, computed directly
from the three vertex lists, equals the proposed closed formula. -/
theorem rounded_spread {n m : Int} (hm : 2 ≤ m) (hmn : m < n) :
    let w := roundedWidth m
    let p := shoelace (capVertices n m)
    let q := shoelace (rightVertices n m w)
    let r := -shoelace (leftVertices n m w)
    let e := (n+m)^2-3*(n*n)
    let b := (2*n-m)*min (m%4) (4-m%4)
    2*(max (max p q) r - min (min p q) r) = max (2*b) (3*max e (-e) + b) := by
  dsimp only
  let w := roundedWidth m
  let p := shoelace (capVertices n m)
  let q := shoelace (rightVertices n m w)
  let r := -shoelace (leftVertices n m w)
  let e := (n+m)^2-3*(n*n)
  let b := (2*n-m)*min (m%4) (4-m%4)
  change 2*(max (max p q) r - min (min p q) r) = max (2*b) (3*max e (-e) + b)
  obtain ⟨hp, hq, hr⟩ := signed_areas n m w
  have hsum : p+q+r = 3*(2*(n*n)) := by
    dsimp only [p,q,r]
    rw [hp,hq,hr]
    simp [Int.pow_succ, Int.add_mul, Int.mul_add, Int.mul_comm] <;> omega
  have he : p-2*(n*n) = e := by
    dsimp only [p,e]; rw [hp]; simp [Int.pow_succ]; omega
  have hd : q-r = (2*n-m)*(m-4*w) := by
    simpa [q,r] using area_difference n m w
  have hb : max (q-r) (r-q) = b := by
    rw [show r-q = -(q-r) by omega, hd, abs_product (by omega),
      show max (m-4*w) (-(m-4*w)) = _ from rounded_residue m]
  rw [spread_identity p q r (2*(n*n)) hsum, hb, he]
  have : 2*(n*n)-p = -e := by omega
  rw [this]

end HexagonGeometry
