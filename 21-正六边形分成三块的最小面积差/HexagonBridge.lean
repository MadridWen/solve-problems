import HexagonBridgeParallel
import HexagonBridgeT

/-! Integrated statement for the explicit axial-strip polygon model. Only
the lower-bound classification from Roldán's source remains a hypothesis.
The three upper-bound constructions are actual geometric witnesses. -/
namespace HexagonBridge
open HexagonModel HexagonOptimization

/-- The candidate value is attained by three actual pairwise noncongruent
pieces, without any hypothesis about the other possible partitions. -/
theorem realized_formula (n : Nat) (hn : 2 ≤ n) : Feasible n (formula2 n) := by
  have ht := HexagonBridgeT.leftT hn
  by_cases h : n < 4
  · simpa only [formula2, if_pos h] using ht
  have hn4 : 4 ≤ n := by omega
  have hr := HexagonBridgeT.rightT hn4
  have hp := HexagonBridgeParallel.parallelCut hn4
  simp only [formula2, if_neg h, candidate2, Int.min_def]
  split <;> split <;> assumption

/-- The uniform upper bound on an actual three-piece partition. The number
d in this statement is twice the gap measured in elementary triangles. -/
theorem small_gap_partition (n : Nat) (hn : 2 ≤ n) :
    ∃ d, Feasible n d ∧ d ≤ 2*(2*sideRoot n+1) :=
  ⟨formula2 n, realized_formula n hn, formula_upper n hn⟩

/-- Exact optimality for the original geometric model, conditional only on
the cut classification and its published lower bounds. 'classify' contains
no assertion that any candidate construction is attainable. -/
theorem minimum (n : Nat) (hn : 2 ≤ n)
    (classify : ∀ d, Feasible n d → CutCase n d) :
    Feasible n (formula2 n) ∧ ∀ d, Feasible n d → formula2 n ≤ d := by
  exact minimum_all n hn (Feasible n) classify (HexagonBridgeT.leftT hn)
    (fun h => ⟨HexagonBridgeT.rightT h, HexagonBridgeParallel.parallelCut h⟩)

end HexagonBridge
