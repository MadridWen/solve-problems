import HexagonModel

/-! Explicit witnesses for the rounded T-cut, including the boundary sizes. -/
namespace HexagonBridgeT
open HexagonGeometry HexagonOptimization HexagonModel

private theorem sign_areas {n m w : Int} (hm : 0 < m) (hmn : m < n) (hw : 0 ≤ w)
    (hwm : w < m) :
    0 ≤ shoelace (capVertices n m) ∧ 0 ≤ shoelace (rightVertices n m w) ∧
    shoelace (leftVertices n m w) ≤ 0 := by
  obtain ⟨ha,hb,hc⟩ := HexagonGeometry.signed_areas n m w
  have h₁ := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 2*n+m by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ m-w by omega) (show 0 ≤ 2*n-m by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ n-w by omega) (show 0 ≤ 2*n-m by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-m by omega)
  have h₅ := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ 3*n-2*m by omega)
  have h₆ := Int.mul_nonneg hw (show 0 ≤ 2*n-m by omega)
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one] at ha
  simp only [show (4:Int) = (1+1)+(1+1) by decide, show (3:Int) = (1+1)+1 by decide,
    show (2:Int) = 1+1 by decide, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.one_mul, Int.mul_one, Int.mul_comm] at *
  omega


private def cap (n m : Int) : Piece :=
  ⟨-n,n,n-m,n,-n,n,capVertices n m⟩

private def right (n m w : Int) : Piece :=
  ⟨w,n,-n,n-m,-n,n,rightVertices n m w⟩

private def left (n m w : Int) : Piece :=
  ⟨-n,w,-n,n-m,-n,n,leftVertices n m w⟩

private theorem cap_valid {n m : Int} (hm : 0 < m) (hmn : m < n) :
    (cap n m).Valid := by
  refine ⟨cap_corners hmn hm, ?_, (by decide : 3 ≤ 4), ?_⟩
  · simp [cap,capVertices,Prod.mk.injEq] <;> omega
  · simp [commonFace,cap,capVertices,cyclicEdges,List.zipWith] <;> omega

private theorem right_valid {n m w : Int} (hmn : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    (right n m w).Valid := by
  refine ⟨right_corners hmn hw hwm, ?_, (by decide : 3 ≤ 5), ?_⟩
  · simp [right,rightVertices,Prod.mk.injEq] <;> omega
  · simp [commonFace,right,rightVertices,cyclicEdges,List.zipWith] <;> omega

private theorem left_valid {n m w : Int} (hmn : m < n) (hw : 1 ≤ w) (hwm : w < m) :
    (left n m w).Valid := by
  refine ⟨left_corners hmn hw hwm, ?_, (by decide : 3 ≤ 5), ?_⟩
  · simp [left,leftVertices,Prod.mk.injEq] <;> omega
  · simp [commonFace,left,leftVertices,cyclicEdges,List.zipWith] <;> omega

private theorem tee_covers (n m w : Int) (hm : 0 ≤ m) (hmn : m ≤ n) (hw : -n ≤ w) (hwn : w ≤ n) :
    Covers n (cap n m) (right n m w) (left n m w) := by
  intro cell upper
  rcases cell with ⟨u,v⟩
  cases upper <;>
    simp [Piece.cell, cap, right, left, HexagonParallel.centroid3, HexagonParallel.inStrips3] <;> omega

private theorem different_number {P Q : List Point}
    (h : (cyclicEdges edgeLength P).length ≠ (cyclicEdges edgeLength Q).length) :
    ¬HexagonCongruence.Congruent P Q := fun hc => h (HexagonCongruence.lengths_of_congruent hc).length_eq

/-- All T candidates with 2 ≤ m < n are attainable by three concrete strips. -/
theorem feasible_tee {n m : Int} (hm : 2 ≤ m) (hmn : m < n) :
    Feasible n (tee2 n (n+m)) := by
  let w := roundedWidth m
  obtain ⟨hw,hwm⟩ := rounded_admissible hm
  change 1 ≤ w at hw
  change w < m at hwm
  refine ⟨cap n m, right n m w, left n m w, cap_valid (by omega) hmn,
    right_valid hmn hw hwm, left_valid hmn hw hwm, tee_covers n m w (by omega)
    (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · exact different_number (by decide : (4:Nat) ≠ 5)
  · exact different_number (by decide : (4:Nat) ≠ 5)
  · intro hc
    exact length_lists_not_perm hmn hw hwm (HexagonCongruence.lengths_of_congruent hc)
  · obtain ⟨h₁,h₂,h₃⟩ := sign_areas (show 0 < m by omega) hmn (show 0 ≤ w by omega) hwm
    change tee2 n (n+m) = spread2 (magnitude (shoelace (capVertices n m)))
      (magnitude (shoelace (rightVertices n m w))) (magnitude (shoelace (leftVertices n m w)))
    simp only [magnitude, Int.max_eq_left (show -shoelace (capVertices n m) ≤ shoelace (capVertices n m) by omega),
      Int.max_eq_left (show -shoelace (rightVertices n m w) ≤ shoelace (rightVertices n m w) by omega),
      Int.max_eq_right (show shoelace (leftVertices n m w) ≤ -shoelace (leftVertices n m w) by omega)]
    exact (rounded_T_value hm hmn).symm

/-- The w=0 cut at side 2 has one quadrilateral with a collapsed would-be
fifth corner. List each of its four genuine corners exactly once. -/
private def boundaryLeft : Piece :=
  ⟨-2,0,-2,1,-2,2,[(0,1),(0,-2),(-2,0),(-2,1)]⟩

private theorem boundary_two : Feasible 2 (tee2 2 (sideRoot 2)) := by
  refine ⟨cap 2 1, right 2 1 0, boundaryLeft, cap_valid (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by decide, by decide, by decide⟩
    intro u v
    simp [right,rightVertices,stripCorner,Prod.mk.injEq] <;> omega
  · refine ⟨?_, by decide, by decide, by decide⟩
    intro u v
    simp [boundaryLeft,stripCorner,Prod.mk.injEq] <;> omega
  · exact tee_covers 2 1 0 (by decide) (by decide) (by decide) (by decide)
  · exact different_number (by decide : (4:Nat) ≠ 5)
  · intro hc
    have h := (HexagonCongruence.lengths_of_congruent hc).countP_eq (fun t => decide (t = 2))
    exact (by decide : (1:Nat) ≠ 2) h
  · exact different_number (by decide : (5:Nat) ≠ 4)
  · decide

theorem leftT {n : Nat} (hn : 2 ≤ n) : Feasible n (tee2 n (sideRoot n)) := by
  by_cases h : 4 ≤ n
  · obtain ⟨hlo,hhi⟩ := side_width h
    have h₁ : 2 ≤ sideRoot n - (n:Int) := by omega
    have h₂ : sideRoot n - (n:Int) < n := by omega
    have ans := feasible_tee h₁ h₂
    simpa only [show (n:Int)+(sideRoot n-n)=sideRoot n by omega] using ans
  · have small : n=2 ∨ n=3 := by omega
    rcases small with hh | hh <;> subst n
    · exact boundary_two
    · rw [boundary_values.2.2.1]
      exact feasible_tee (n:=3) (m:=2) (by decide) (by decide)

theorem rightT {n : Nat} (hn : 4 ≤ n) : Feasible n (tee2 n (sideRoot n+1)) := by
  obtain ⟨hlo,hhi⟩ := side_width hn
  have h₁ : 2 ≤ sideRoot n + 1 - (n:Int) := by omega
  have h₂ : sideRoot n + 1 - (n:Int) < n := by omega
  have ans := feasible_tee h₁ h₂
  simpa only [show (n:Int)+(sideRoot n+1-n)=sideRoot n+1 by omega] using ans

#print axioms leftT
#print axioms rightT

end HexagonBridgeT
