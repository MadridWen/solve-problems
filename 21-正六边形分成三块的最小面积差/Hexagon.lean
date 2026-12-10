import HexagonGeometry

/-!
Integer part of Roldán's Conjecture 6.3. All candidate values below are
TWICE the area gap, avoiding division by two. The final theorem takes a
predicate of geometrically attainable doubled gaps and lists its geometric
hypotheses explicitly. No polygon-classification theorem is assumed globally.
-/
namespace HexagonOptimization

def deviation (n x : Int) : Int := x * x - 3 * (n * n)
def magnitude (z : Int) : Int := max z (-z)

/-- Distance of an integer to the nearest multiple of four. -/
def modDistance (m : Int) : Int := min (m % 4) (4 - m % 4)

def imbalance (n x : Int) : Int := (3 * n - x) * modDistance (x - n)

/-- Twice the optimal T-cut gap before the congruence test (source Lemma 6.4). -/
def tee2 (n x : Int) : Int :=
  max (2 * imbalance n x) (3 * magnitude (deviation n x) + imbalance n x)

def spread2 (p q r : Int) : Int :=
  2 * (max (max p q) r - min (min p q) r)

/-- Twice the gap of two full chords cutting off small trapezoids. -/
def full2 (n x y : Int) : Int :=
  spread2 (deviation n x) (deviation n y) (-deviation n x - deviation n y)

def candidate2 (n a : Int) : Int :=
  min (min (tee2 n a) (tee2 n (a + 1))) (full2 n a (a + 1))

private theorem square_mono {s t : Int} (hs : 0 ≤ s) (hst : s ≤ t) :
    s*s ≤ t*t := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hst hs
  have h₂ := Int.mul_le_mul_of_nonneg_left hst (show 0 ≤ t by omega)
  omega

private theorem square_successor (x : Int) : (x+1)*(x+1) = x*x+2*x+1 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

private theorem square_predecessor (x : Int) : (x-1)*(x-1) = x*x-2*x+1 := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

private theorem imbalance_bound {n x : Int} (hx : x ≤ 3*n) :
    imbalance n x ≤ 2*(3*n-x) := by
  have h : modDistance (x-n) ≤ 2 := by unfold modDistance; omega
  have t := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 3*n-x by omega)
  unfold imbalance
  rw [Int.mul_comm 2]
  exact t

/-- The explicit vertex-list construction has precisely the T candidate's
doubled gap. The left polygon is traversed with the opposite orientation. -/
theorem rounded_T_value {n m : Int} (hm : 2 ≤ m) (hmn : m < n) :
    let w := HexagonGeometry.roundedWidth m
    spread2 (HexagonGeometry.shoelace (HexagonGeometry.capVertices n m))
      (HexagonGeometry.shoelace (HexagonGeometry.rightVertices n m w))
      (-HexagonGeometry.shoelace (HexagonGeometry.leftVertices n m w)) = tee2 n (n+m) := by
  have h := HexagonGeometry.rounded_spread hm hmn
  dsimp only at h ⊢
  unfold spread2 tee2 magnitude deviation imbalance modDistance
  rw [show n+m-n = m by omega, show 3*n-(n+m) = 2*n-m by omega]
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h

/-- Valid even when the lower neighboring square equals the target. -/
theorem candidate_upper {n a : Int}
    (hhalf : 3*n ≤ 2*a) (hsize : a+1 ≤ 3*n)
    (hlo : a*a ≤ 3*(n*n)) (hhi : 3*(n*n) < (a+1)*(a+1)) :
    candidate2 n a ≤ 2*(2*a+1) := by
  have hs := square_successor a
  have il := imbalance_bound (n := n) (x := a) (by omega)
  have ih := imbalance_bound hsize
  have gap : deviation n (a+1) - deviation n a = 2*a+1 := by
    unfold deviation; omega
  have lo : deviation n a ≤ 0 := by unfold deviation; omega
  have hi : 0 < deviation n (a+1) := by unfold deviation; omega
  by_cases h₁ : 3*(-deviation n a) < 2*a+1
  · have ht : tee2 n a ≤ 2*(2*a+1) := by unfold tee2 magnitude; omega
    unfold candidate2; omega
  by_cases h₂ : 3*deviation n (a+1) < 2*a+1
  · have ht : tee2 n (a+1) ≤ 2*(2*a+1) := by unfold tee2 magnitude; omega
    unfold candidate2; omega
  have hp : full2 n a (a+1) = 2*(2*a+1) := by
    unfold full2 spread2; omega
  unfold candidate2; omega

/-- A short cap of any other length cannot occur in a gap at most 2a+1. -/
theorem near_of_small_deviation {n a x : Int} (ha : 4 ≤ a) (hx : 0 ≤ x)
    (hlo : a*a ≤ 3*(n*n)) (hhi : 3*(n*n) < (a+1)*(a+1))
    (hsmall : 3*magnitude (deviation n x) ≤ 2*(2*a+1)) :
    x = a ∨ x = a+1 := by
  by_cases h₁ : x < a
  · have h := square_mono hx (show x ≤ a-1 by omega)
    have hs := square_predecessor a
    unfold magnitude deviation at hsmall
    omega
  by_cases h₂ : a+1 < x
  · have h := square_mono (show 0 ≤ a+1+1 by omega) (show a+1+1 ≤ x by omega)
    have hs := square_successor (a+1)
    unfold magnitude deviation at hsmall
    omega
  omega

private theorem full_bounds (n x y : Int) :
    3*magnitude (deviation n x) ≤ full2 n x y ∧
    3*magnitude (deviation n y) ≤ full2 n x y := by
  unfold full2 spread2 magnitude
  constructor <;> omega

private theorem full_swap (n x y : Int) : full2 n x y = full2 n y x := by
  unfold full2 spread2
  omega

/-- The source's classification and lower bounds, stated as alternative
descriptions of an admissible partition. In the full-chord case equal small
caps are geometrically congruent, hence the explicit inequality of lengths. -/
inductive CutCase (n d : Int) : Prop where
  | yJunction (bound : 2*(12*n-5) ≤ d)
  | largeCap (bound : 3*(n*n) ≤ d)
  | tCut (x : Int) (hx : 0 ≤ x) (cap : 3*magnitude (deviation n x) ≤ d)
      (best : tee2 n x ≤ d)
  | fullChords (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (distinct : x ≠ y)
      (value : d = full2 n x y)

/-- Given the cited geometric classification and admissible constructions,
the minimum is exactly the conjectured expression for all specified n,a. -/
theorem optimal_of_geometry {n a : Int} (hn : 4 ≤ n) (hhalf : 3*n ≤ 2*a)
    (hwidth : a+1 < 2*n) (hlo : a*a ≤ 3*(n*n)) (hhi : 3*(n*n) < (a+1)*(a+1))
    (feasible : Int → Prop) (classify : ∀ d, feasible d → CutCase n d)
    (leftT : feasible (tee2 n a)) (rightT : feasible (tee2 n (a+1)))
    (parallelCuts : feasible (full2 n a (a+1))) :
    feasible (candidate2 n a) ∧ ∀ d, feasible d → candidate2 n a ≤ d := by
  have upper := candidate_upper hhalf (show a+1 ≤ 3*n by omega) hlo hhi
  constructor
  · unfold candidate2
    simp only [Int.min_def]
    split
    · split <;> assumption
    · split <;> assumption
  intro d hd
  by_cases habove : candidate2 n a ≤ d
  · exact habove
  have dsmall : d < 2*(2*a+1) := by omega
  cases classify d hd with
  | yJunction hb => omega
  | largeCap hb =>
    have hn2 := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
    omega
  | tCut x hx hcap hbest =>
    have hits := near_of_small_deviation (by omega) hx hlo hhi (by omega)
    rcases hits with h | h <;> subst x <;> unfold candidate2 <;> omega
  | fullChords x y hx hy hneq hval =>
    have caps := full_bounds n x y
    have hitx := near_of_small_deviation (by omega) hx hlo hhi (by omega)
    have hity := near_of_small_deviation (by omega) hy hlo hhi (by omega)
    rcases hitx with h | h <;> subst x <;> rcases hity with h | h <;> subst y
    · contradiction
    · unfold candidate2; omega
    · have hswap := full_swap n (a+1) a
      unfold candidate2; omega
    · contradiction

/-- Incremental integer square root for the nonnegative integer input.
Its correctness is proved below without using real square roots. -/
def floorRoot : Nat → Int
  | 0 => 0
  | k+1 =>
    let r := floorRoot k
    if (r+1)*(r+1) ≤ (k+1 : Nat) then r+1 else r

theorem floorRoot_spec (k : Nat) :
    0 ≤ floorRoot k ∧ floorRoot k * floorRoot k ≤ k ∧
    (k : Int) < (floorRoot k+1)*(floorRoot k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hr, hl, hh⟩
    have hs := square_successor (floorRoot k + 1)
    simp only [floorRoot]
    split <;> omega

def sideRoot (n : Nat) : Int := floorRoot (3*(n*n))

private theorem side_spec (n : Nat) :
    0 ≤ sideRoot n ∧ sideRoot n * sideRoot n ≤ 3*((n:Int)*n) ∧
      3*((n:Int)*n) < (sideRoot n+1)*(sideRoot n+1) := by
  have h := floorRoot_spec (3*(n*n))
  simp only [Int.natCast_mul] at h
  exact h

/-- Twice the full conjectured expression, including the boundary convention. -/
def formula2 (n : Nat) : Int :=
  if n < 4 then tee2 n (sideRoot n) else candidate2 n (sideRoot n)

theorem side_width {n : Nat} (hn : 4 ≤ n) :
    3*(n:Int) ≤ 2*sideRoot n ∧ sideRoot n+1 < 2*(n:Int) := by
  have hs := side_spec n
  apply HexagonGeometry.chord_bounds (by omega) hs.1
  · simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hs.2.1
  · simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hs.2.2

/-- The numerical expression obeys the paper's observed upper bound at
every n ≥ 2, with no geometric or square-root assumptions. -/
theorem formula_upper (n : Nat) (hn : 2 ≤ n) :
    formula2 n ≤ 2*(2*sideRoot n+1) := by
  by_cases h : n < 4
  · have small : n = 2 ∨ n = 3 := by omega
    rcases small with he | he <;> subst n <;> decide
  · simp only [formula2, if_neg h]
    have hw := side_width (n := n) (by omega)
    have hs := side_spec n
    exact candidate_upper hw.1 (by omega) hs.2.1 hs.2.2

/-- Reduction to the unformalized geometric sources. The four hypotheses
state the necessary classification and feasibility assertions at this n. -/
theorem minimum_from_cuts (n : Nat) (hn : 4 ≤ n)
    (feasible : Int → Prop) (classify : ∀ d, feasible d → CutCase n d)
    (leftT : feasible (tee2 n (sideRoot n)))
    (rightT : feasible (tee2 n (sideRoot n+1)))
    (parallelCuts : feasible (full2 n (sideRoot n) (sideRoot n+1))) :
    feasible (formula2 n) ∧ ∀ d, feasible d → formula2 n ≤ d := by
  simp only [formula2, if_neg (show ¬ n < 4 by omega)]
  have hw := side_width hn
  have hs := side_spec n
  exact optimal_of_geometry (by omega) hw.1 hw.2 hs.2.1 hs.2.2
    feasible classify leftT rightT parallelCuts

theorem boundary_values : sideRoot 2 = 3 ∧ formula2 2 = 12 ∧
    sideRoot 3 = 5 ∧ formula2 3 = 16 := by decide

private theorem boundary_near {n : Nat} (hn : n = 2 ∨ n = 3) {x : Int}
    (hx : 0 ≤ x) (hc : 3*magnitude (deviation n x) < formula2 n) :
    x = sideRoot n := by
  rcases boundary_values with ⟨ha, hb, hc', hd⟩
  rcases hn with h | h
  · subst n
    rw [hb] at hc
    rw [ha]
    by_cases below : x ≤ 2
    · have hsq := square_mono hx below
      unfold magnitude deviation at hc; omega
    by_cases above : 4 ≤ x
    · have hsq := square_mono (show (0:Int) ≤ 4 by decide) above
      unfold magnitude deviation at hc; omega
    omega
  · subst n
    rw [hd] at hc
    rw [hc']
    by_cases below : x ≤ 4
    · have hsq := square_mono hx below
      unfold magnitude deviation at hc; omega
    by_cases above : 6 ≤ x
    · have hsq := square_mono (show (0:Int) ≤ 6 by decide) above
      unfold magnitude deviation at hc; omega
    omega

/-- All sides n ≥ 2. Boundary instances only require the left T witness. -/
theorem minimum_all (n : Nat) (hn : 2 ≤ n)
    (feasible : Int → Prop) (classify : ∀ d, feasible d → CutCase n d)
    (leftT : feasible (tee2 n (sideRoot n)))
    (otherCuts : 4 ≤ n →
      feasible (tee2 n (sideRoot n+1)) ∧
      feasible (full2 n (sideRoot n) (sideRoot n+1))) :
    feasible (formula2 n) ∧ ∀ d, feasible d → formula2 n ≤ d := by
  by_cases large : 4 ≤ n
  · have extra := otherCuts large
    exact minimum_from_cuts n large feasible classify leftT extra.1 extra.2
  have small : n = 2 ∨ n = 3 := by omega
  have hval : formula2 n = tee2 n (sideRoot n) := by
    simp only [formula2, if_pos (show n < 4 by omega)]
  constructor
  · rw [hval]; exact leftT
  intro d hd
  by_cases h : formula2 n ≤ d
  · exact h
  cases classify d hd with
  | yJunction hb =>
    rcases small with e | e <;> subst n <;> have v := boundary_values <;> omega
  | largeCap hb =>
    rcases small with e | e <;> subst n <;> have v := boundary_values <;> omega
  | tCut x hx hcap best =>
    have he := boundary_near small hx (by omega)
    rw [he] at best
    omega
  | fullChords x y hx hy distinct value =>
    have caps := full_bounds n x y
    have ex := boundary_near small hx (by omega)
    have ey := boundary_near small hy (by omega)
    omega

end HexagonOptimization
