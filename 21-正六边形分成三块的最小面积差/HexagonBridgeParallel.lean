import HexagonModel
namespace HexagonBridgeParallel
open HexagonGeometry HexagonParallel HexagonOptimization HexagonModel

private theorem sq_lt {s t : Int} (hs : 0 < s) (h : s < t) : s*s < t*t := by
  have h₁ := Int.mul_lt_mul_of_pos_right h hs
  have h₂ := Int.mul_lt_mul_of_pos_left h (show 0 < t by omega)
  omega

theorem areas_positive {n m l : Int} (hm : 0 < m) (hml : m < l) (hln : l < n) :
    0 < shoelace (capVertices n m) ∧ 0 < shoelace (bottomVertices n l) ∧
      0 < shoelace (middleVertices n m l) := by
  obtain ⟨ht,hb,hc⟩ := HexagonParallel.signed_areas n m l
  have ha := sq_lt (s := n) (t := n+m) (by omega) (by omega)
  have hd := sq_lt (s := n) (t := n+l) (by omega) (by omega)
  have he := sq_lt (s := n+m) (t := n+n) (by omega) (by omega)
  have hf := sq_lt (s := n+l) (t := n+n) (by omega) (by omega)
  simp only [Int.add_mul, Int.mul_add] at he hf
  simp only [Int.add_mul, Int.mul_add] at ht hb hc ha hd
  omega

/-- The three closed horizontal strips cut out the upper cap, lower cap,
and middle hexagon, respectively. -/
private def top (n m : Int) : Piece :=
  ⟨-n, n, n-m, n, -n, n, capVertices n m⟩

private def bottom (n l : Int) : Piece :=
  ⟨-n, n, -n, l-n, -n, n, bottomVertices n l⟩

private def middle (n m l : Int) : Piece :=
  ⟨-n, n, l-n, n-m, -n, n, middleVertices n m l⟩

private theorem valid_top {n m : Int} (hm : 0 < m) (hmn : m < n) : (top n m).Valid := by
  refine ⟨cap_corners hmn hm, ?_, by simp [top, capVertices], ?_⟩
  · simp [top, capVertices, List.nodup_cons, Prod.mk.injEq] <;> omega
  · simp [top, capVertices, cyclicEdges, commonFace, List.zipWith] <;> omega

private theorem valid_bottom {n l : Int} (hl : 0 < l) (hln : l < n) :
    (bottom n l).Valid := by
  refine ⟨bottom_corners hl hln, ?_, by simp [bottom, bottomVertices], ?_⟩
  · simp [bottom, bottomVertices, List.nodup_cons, Prod.mk.injEq] <;> omega
  · simp [bottom, bottomVertices, cyclicEdges, commonFace, List.zipWith] <;> omega

private theorem valid_middle {n m l : Int} (hm : 0 < m) (hl : 0 < l)
    (hmn : m < n) (hln : l < n) : (middle n m l).Valid := by
  refine ⟨middle_corners hm hl hmn hln, ?_, by simp [middle, middleVertices], ?_⟩
  · simp [middle, middleVertices, List.nodup_cons, Prod.mk.injEq] <;> omega
  · simp [middle, middleVertices, cyclicEdges, commonFace, List.zipWith] <;> omega

/-- The two parallel chords with consecutive lengths give a feasible partition
in the strip/cell model for every side length at least four. -/
theorem parallelCut {n : Nat} (hn : 4 ≤ n) :
    Feasible n (full2 n (sideRoot n) (sideRoot n+1)) := by
  obtain ⟨m,l,hm,hml,hln,value⟩ := candidate_attained n hn
  have hl : 0 < l := by omega
  have hmn : m < (n:Int) := by omega
  obtain ⟨_,h₁,h₂,h₃⟩ := separate_shapes hm hml hln
  obtain ⟨ta,ba,ma⟩ := areas_positive hm hml hln
  refine ⟨top n m, bottom n l, middle n m l, valid_top hm hmn, valid_bottom hl hln,
    valid_middle hm hl hmn hln, ?_, ?_, ?_, ?_, ?_⟩
  · intro cell up
    simpa only [top, bottom, middle, Piece.cell, inStrips3, Int.mul_neg, Int.neg_mul] using partition_cells hm hl hmn hln cell up
  · exact fun h => h₁ (HexagonCongruence.lengths_of_congruent h)
  · exact fun h => h₂ (HexagonCongruence.lengths_of_congruent h)
  · exact fun h => h₃ (HexagonCongruence.lengths_of_congruent h)
  · simpa only [Piece.area, top, bottom, middle, magnitude,
      Int.max_eq_left (show -shoelace (capVertices n m) ≤ shoelace (capVertices n m) by omega),
      Int.max_eq_left (show -shoelace (bottomVertices n l) ≤ shoelace (bottomVertices n l) by omega),
      Int.max_eq_left (show -shoelace (middleVertices n m l) ≤ shoelace (middleVertices n m l) by omega)]
      using value.symm

end HexagonBridgeParallel
