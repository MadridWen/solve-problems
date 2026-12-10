import Hexagon

/-! Coordinates, individual cells, side signatures and areas for the
parallel-chord construction in Roldán's Proposition 5.3. The two lines are
v = n-m and v = l-n. The areas are in elementary-triangle units. -/
namespace HexagonParallel
open HexagonGeometry HexagonOptimization

def bottomVertices (n l : Int) : List Point :=
  [(n,l-n), (-l,l-n), (0,-n), (n,-n)]

def middleVertices (n m l : Int) : List Point :=
  [(n,0), (m,n-m), (-n,n-m), (-n,0), (-l,l-n), (n,l-n)]

/-- The lower cap and middle region are intersections of the axial strips.
The upper cap uses HexagonGeometry.cap_corners. -/
theorem bottom_corners {n l : Int} (h₁ : 0 < l) (h₂ : l < n) (u v : Int) :
    stripCorner (-n) n (-n) (l-n) (-n) n (u,v) ↔ (u,v) ∈ bottomVertices n l := by
  simp [stripCorner, bottomVertices, Prod.mk.injEq]
  omega

theorem middle_corners {n m l : Int} (hm : 0 < m) (hl : 0 < l)
    (hmn : m < n) (hln : l < n) (u v : Int) :
    stripCorner (-n) n (l-n) (n-m) (-n) n (u,v) ↔ (u,v) ∈ middleVertices n m l := by
  simp [stripCorner, middleVertices, Prod.mk.injEq]
  omega

/- The (u,v)-unit parallelogram is cut into two elementary triangles.
Their centroids have ordinate v+1/3 and v+2/3, never on an integer cut. -/
def centroid3 (cell : Point) (upper : Bool) : Point :=
  let r : Int := if upper then 2 else 1
  (3*cell.1+r, 3*cell.2+r)

def inStrips3 (n lo hi : Int) (q : Point) : Prop :=
  -3*n ≤ q.1 ∧ q.1 ≤ 3*n ∧ 3*lo ≤ q.2 ∧ q.2 ≤ 3*hi ∧
  -3*n ≤ q.1+q.2 ∧ q.1+q.2 ≤ 3*n

/-- Each elementary triangle of the hexagon belongs to exactly one member of
the cut into three closed strips. Positions outside the hexagon belong to none. -/
theorem partition_cells {n m l : Int} (hm : 0 < m) (hl : 0 < l)
    (hmn : m < n) (hln : l < n) (cell : Point) (upper : Bool) :
    let q := centroid3 cell upper
    let top := inStrips3 n (n-m) n q
    let bottom := inStrips3 n (-n) (l-n) q
    let middle := inStrips3 n (l-n) (n-m) q
    (inStrips3 n (-n) n q ↔ top ∨ bottom ∨ middle) ∧
      ¬(top ∧ bottom) ∧ ¬(top ∧ middle) ∧ ¬(bottom ∧ middle) := by
  cases upper <;> simp [centroid3, inStrips3] <;> omega

theorem grid_edges (n m l : Int) :
    cyclicEdges onGridLine (capVertices n m) = List.replicate 4 true ∧
    cyclicEdges onGridLine (bottomVertices n l) = List.replicate 4 true ∧
    cyclicEdges onGridLine (middleVertices n m l) = List.replicate 6 true := by
  simp [cyclicEdges, capVertices, bottomVertices, middleVertices, onGridLine,
    List.zipWith, List.replicate_succ] <;> omega

theorem edge_lengths {n m l : Int} (hm : 0 < m) (hl : 0 < l) (hmn : m < n)
    (hln : l < n) :
    cyclicEdges edgeLength (capVertices n m) = [n+m,m,n,m] ∧
    cyclicEdges edgeLength (bottomVertices n l) = [n+l,l,n,l] ∧
    cyclicEdges edgeLength (middleVertices n m l) =
      [n-m,n+m,n-m,n-l,n+l,n-l] := by
  simp [cyclicEdges, capVertices, bottomVertices, middleVertices, edgeLength,
    List.zipWith] <;> omega

/-- No two cyclic side-length lists are permutations of each other. The caps
have different longest edges and the middle polygon has six genuine edges. -/
theorem separate_shapes {n m l : Int} (hm : 0 < m) (hml : m < l) (hln : l < n) :
    let top := cyclicEdges edgeLength (capVertices n m)
    let bottom := cyclicEdges edgeLength (bottomVertices n l)
    let middle := cyclicEdges edgeLength (middleVertices n m l)
    (∀ z ∈ top ++ bottom ++ middle, 0 < z) ∧
      ¬top.Perm bottom ∧ ¬top.Perm middle ∧ ¬bottom.Perm middle := by
  dsimp only
  obtain ⟨ht,hb,hc⟩ := edge_lengths hm (show 0<l by omega) (show m<n by omega) hln
  rw [ht,hb,hc]
  constructor
  · simp <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro perm
    have mem : n+l ∈ [n+m,m,n,m] := perm.mem_iff.mpr (by simp)
    simp at mem; omega
  · intro perm
    have h := perm.length_eq
    simp at h
  · intro perm
    have h := perm.length_eq
    simp at h

theorem signed_areas (n m l : Int) :
    shoelace (capVertices n m) = (n+m)*(n+m)-n*n ∧
    shoelace (bottomVertices n l) = (n+l)*(n+l)-n*n ∧
    shoelace (middleVertices n m l) = 8*(n*n)-(n+m)*(n+m)-(n+l)*(n+l) := by
  simp [shoelace, cyclicEdges, capVertices, bottomVertices, middleVertices,
    List.zipWith, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

/-- Match the doubled spread from coordinates with the candidate in Hexagon. -/
theorem parallel_value (n m l : Int) :
    spread2 (shoelace (capVertices n m)) (shoelace (bottomVertices n l))
      (shoelace (middleVertices n m l)) = full2 n (n+m) (n+l) := by
  obtain ⟨ht,hb,hc⟩ := signed_areas n m l
  rw [ht,hb,hc]
  unfold full2 spread2 deviation
  omega

/-- Every n ≥ 4 has explicit strip counts whose three polygons attain the
full-chord candidate at the two neighboring lengths. The preceding proofs
apply to these strip counts to give the exact corners, cell partition and
different side signatures. -/
theorem candidate_attained (n : Nat) (hn : 4 ≤ n) :
    ∃ m l : Int, 0 < m ∧ m < l ∧ l < (n : Int) ∧
      spread2 (shoelace (capVertices n m)) (shoelace (bottomVertices n l))
        (shoelace (middleVertices n m l)) = full2 n (sideRoot n) (sideRoot n+1) := by
  obtain ⟨hlo,hhi⟩ := side_width hn
  let m := sideRoot n - (n : Int)
  let l := m+1
  have h₁ : (n:Int)+m = sideRoot n := by dsimp [m]; omega
  have h₂ : (n:Int)+l = sideRoot n+1 := by dsimp [l,m]; omega
  refine ⟨m,l,?_,?_,?_,?_⟩
  · dsimp [m]; omega
  · dsimp [l]; omega
  · dsimp [l,m]; omega
  · simpa only [h₁,h₂] using parallel_value (n:Int) m l

end HexagonParallel
