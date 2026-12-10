import Std

/-!
A finite-window theorem for Node-Kayles with a growing path. The tree-specific
enumeration and mex tables for the branching cores are external inputs.
The proof below does not use the finite-window theorem as an assumption.
-/

namespace NodeKayles

def IsMex (options : Nat → Prop) (m : Nat) : Prop :=
  ¬options m ∧ ∀ j, j < m → options j

theorem mex_unique {o₁ o₂ : Nat → Prop} {m₁ m₂ : Nat}
    (same : ∀ x, o₁ x ↔ o₂ x) (a : IsMex o₁ m₁) (b : IsMex o₂ m₂) :
    m₁ = m₂ := by
  by_cases h : m₁ < m₂
  · exact False.elim (a.1 ((same m₁).mpr (b.2 m₁ h)))
  by_cases k : m₂ < m₁
  · exact False.elim (b.1 ((same m₂).mp (a.2 m₂ k)))
  omega

/-- Option values for a handle with at least two vertices.
A boundary move loses the root and zero, one, or two handle vertices.
A root-preserving core move descends to a smaller state and releases a forest.
The final alternatives are the far endpoint and all interior handle moves. -/
def Options {S : Type} (path : Nat → Nat) (value : S → Nat → Nat)
    (boundary : S → Nat → Nat → Prop) (keep : S → S → Nat → Prop)
    (s : S) (h x : Nat) : Prop :=
  (∃ cut k, boundary s cut k ∧ x = k ^^^ path (h - cut)) ∨
  (∃ t k, keep s t k ∧ x = k ^^^ value t h) ∨
  x = value s (h - 2) ∨
  (∃ a b, a + b + 3 = h ∧ x = value s a ^^^ path b)

/-- Shift an interior cut in either direction, keeping its nim-sum.
Here `h` denotes the shorter handle. -/
theorem split_shift {path v : Nat → Nat} {B h x : Nat}
    (large : B + 88 ≤ h)
    (pp : ∀ n, 52 ≤ n → path (n + 34) = path n)
    (before : ∀ n, n < h → B ≤ n → v (n + 34) = v n) :
    (∃ a b, a + b + 3 = h + 34 ∧ x = v a ^^^ path b) ↔
    (∃ a b, a + b + 3 = h ∧ x = v a ^^^ path b) := by
  constructor
  · rintro ⟨a, b, total, hx⟩
    by_cases long : 86 ≤ b
    · have hb := pp (b - 34) (by omega)
      have beq : b - 34 + 34 = b := by omega
      rw [beq] at hb
      exact ⟨a, b - 34, by omega, by rw [← hb]; exact hx⟩
    · have ha := before (a - 34) (by omega) (by omega)
      have aeq : a - 34 + 34 = a := by omega
      rw [aeq] at ha
      exact ⟨a - 34, b, by omega, by rw [← ha]; exact hx⟩
  · rintro ⟨a, b, total, hx⟩
    by_cases long : 52 ≤ b
    · exact ⟨a, b + 34, by omega, by rw [pp b long]; exact hx⟩
    · exact ⟨a + 34, b, by omega, by rw [before a (by omega) (by omega)]; exact hx⟩

/-- Ground truth candidate for the ordinary path. Only its first 86 values
are stored. The following proofs check the table and its periodic extension. -/
-- Least significant digit first. In decimal, the first 86 values are
-- 0,1,1,2,0,3,1,1,0,3,3,2,2,4,0,5,2,2,3,3,0,1,1,3,0,2,1,1,0,4,5,2,7,4,
-- 0,1,1,2,0,3,1,1,0,3,3,2,2,4,4,5,5,2,3,3,0,1,1,3,0,2,1,1,0,4,5,3,7,4,
-- 8,1,1,2,0,3,1,1,0,3,3,2,2,4,4,5,5,9.
private def pathDigits : Nat :=
  20903696445491725224962765013987947805802626605020777121004804284625358892637673811901676840147213099280

-- Base-16 digit i stores the value at i. This encoding allows fast kernel reduction.
def pathValue (n : Nat) : Nat :=
  let i := if n < 52 then n else 52 + (n - 52) % 34
  (pathDigits >>> (4 * i)) % 16

theorem path_period (n : Nat) (large : 52 ≤ n) :
    pathValue (n + 34) = pathValue n := by
  unfold pathValue
  have eq : (n + 34 - 52) % 34 = (n - 52) % 34 := by omega
  rw [if_neg (show ¬ n + 34 < 52 by omega), if_neg (show ¬ n < 52 by omega), eq]

/-- On a nonempty path an endpoint leaves one shorter path. An interior move
leaves two paths whose lengths sum to n-3; either remaining length can be zero. -/
def PathOptions (p : Nat → Nat) (n x : Nat) : Prop :=
  0 < n ∧ (x = p (n - 2) ∨ ∃ a b, a + b + 3 = n ∧ x = p a ^^^ p b)

private def pathList (n : Nat) : List Nat :=
  if n = 0 then [] else
    pathValue (n - 2) :: (List.range (n - 2)).map
      (fun a => pathValue a ^^^ pathValue (n - 3 - a))

private theorem pathList_correct (n x : Nat) : x ∈ pathList n ↔ PathOptions pathValue n x := by
  unfold pathList PathOptions
  split
  · subst n
    simp
  · rename_i ne
    have pos : 0 < n := by omega
    simp only [pos, true_and, List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (endpoint | ⟨a, ha, hx⟩)
      · exact Or.inl endpoint
      · exact Or.inr ⟨a, n - 3 - a, by omega, hx.symm⟩
    · rintro (endpoint | ⟨a, b, h, hx⟩)
      · exact Or.inl endpoint
      · have e : n - 3 - a = b := by omega
        exact Or.inr ⟨a, by omega, by rw [e, hx]⟩

private def certifiesMex (n : Nat) : Bool :=
  let opts := pathList n
  !(opts.contains (pathValue n)) &&
    (List.range (pathValue n)).all (fun x => opts.contains x)

-- Kernel reduction only; no compiler oracle.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem first_174 : (List.range 174).all certifiesMex = true := by decide +kernel

private theorem first_rule (n : Nat) (hn : n < 174) :
    IsMex (PathOptions pathValue n) (pathValue n) := by
  have ok := List.all_eq_true.mp first_174 n (List.mem_range.mpr hn)
  simp [certifiesMex, List.all_eq_true] at ok
  constructor
  · intro bad
    exact ok.1 ((pathList_correct n _).mpr bad)
  · intro j hj
    exact (pathList_correct n j).mp (ok.2 j hj)

theorem path_rule (n : Nat) : IsMex (PathOptions pathValue n) (pathValue n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < 174
    · exact first_rule n short
    let h := n - 34
    have large : 52 + 88 ≤ h := by dsimp [h]; omega
    have eq : n = h + 34 := by dsimp [h]; omega
    have earlier := ih h (by dsimp [h]; omega)
    have same (x : Nat) : PathOptions pathValue n x ↔ PathOptions pathValue h x := by
      simp only [PathOptions, show 0 < n by omega, show 0 < h by omega, true_and]
      rw [eq]
      have ep : h + 34 - 2 = (h - 2) + 34 := by omega
      rw [ep, path_period (h - 2) (by omega)]
      exact or_congr Iff.rfl (split_shift large path_period (fun i _ hi => path_period i hi))
    have pv : pathValue n = pathValue h := eq ▸ path_period h (by omega)
    constructor
    · rw [pv]
      exact fun hx => earlier.1 ((same _).mp hx)
    · rw [pv]
      exact fun j lt => (same _).mpr (earlier.2 j lt)

/-- Any path sequence satisfying the game recurrence equals the checked table
at every length, including the empty path. -/
theorem path_unique (p : Nat → Nat) (rule : ∀ n, IsMex (PathOptions p n) (p n)) :
    ∀ n, p n = pathValue n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply mex_unique _ (rule n) (path_rule n)
    intro x
    unfold PathOptions
    apply and_congr_right
    intro positive
    rw [ih (n - 2) (by omega)]
    apply or_congr Iff.rfl
    constructor <;> rintro ⟨a, b, total, hx⟩
    · exact ⟨a, b, total, by rw [← ih a (by omega), ← ih b (by omega)]; exact hx⟩
    · exact ⟨a, b, total, by rw [ih a (by omega), ih b (by omega)]; exact hx⟩

/-- The 88 comparisons per state in the Python verifier imply all later
comparisons, provided the states enumerate their legal moves as specified. -/
theorem finite_window {S : Type} (rank : S → Nat) (path : Nat → Nat)
    (value : S → Nat → Nat) (boundary : S → Nat → Nat → Prop)
    (keep : S → S → Nat → Prop) (B : Nat)
    (cut_bound : ∀ s cut k, boundary s cut k → cut ≤ 2)
    (smaller : ∀ s t k, keep s t k → rank t < rank s)
    (pp : ∀ n, 52 ≤ n → path (n + 34) = path n)
    (rule : ∀ s h, 2 ≤ h → IsMex (Options path value boundary keep s h) (value s h))
    (window : ∀ s h, B ≤ h → h < B + 88 → value s (h + 34) = value s h) :
    ∀ h, B ≤ h → ∀ s, value s (h + 34) = value s h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro above
    by_cases small : h < B + 88
    · exact fun s => window s h above small
    have large : B + 88 ≤ h := by omega
    have ranks : ∀ n, ∀ s, rank s = n → value s (h + 34) = value s h := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ir =>
        intro s rs
        apply mex_unique _ (rule s (h + 34) (by omega)) (rule s h (by omega))
        intro x
        unfold Options
        have bd :
            (∃ cut k, boundary s cut k ∧ x = k ^^^ path (h + 34 - cut)) ↔
            (∃ cut k, boundary s cut k ∧ x = k ^^^ path (h - cut)) := by
          have shift : ∀ cut k, boundary s cut k → path (h + 34 - cut) = path (h - cut) := by
            intro cut k allowed
            have lim := cut_bound s cut k allowed
            have e : h + 34 - cut = (h - cut) + 34 := by omega
            rw [e, pp (h - cut) (by omega)]
          constructor <;> rintro ⟨cut, k, allowed, hx⟩
          · exact ⟨cut, k, allowed, by rw [← shift cut k allowed]; exact hx⟩
          · exact ⟨cut, k, allowed, by rw [shift cut k allowed]; exact hx⟩
        have kp :
            (∃ t k, keep s t k ∧ x = k ^^^ value t (h + 34)) ↔
            (∃ t k, keep s t k ∧ x = k ^^^ value t h) := by
          have shift : ∀ t k, keep s t k → value t (h + 34) = value t h := by
            intro t k legal
            exact ir (rank t) (rs ▸ smaller s t k legal) t rfl
          constructor <;> rintro ⟨t, k, legal, hx⟩
          · exact ⟨t, k, legal, by rw [← shift t k legal]; exact hx⟩
          · exact ⟨t, k, legal, by rw [shift t k legal]; exact hx⟩
        have farEnd : value s (h + 34 - 2) = value s (h - 2) := by
          have len : h + 34 - 2 = (h - 2) + 34 := by omega
          rw [len]
          exact ih (h - 2) (by omega) (by omega) s
        exact or_congr bd (or_congr kp (or_congr (by rw [farEnd])
          (split_shift large pp (fun i lt good => ih i lt good s))))
    exact fun s => ranks (rank s) s rfl

def Eventual (v : Nat → Nat) (k : Nat) : Prop :=
  ∃ start, ∀ n, start ≤ n → v (n + k) = v n

/-- A witness against a candidate period repeats arbitrarily late. -/
theorem least_from_window {v : Nat → Nat} {B : Nat}
    (period : ∀ n, B ≤ n → v (n + 34) = v n)
    (witness : ∀ k, 0 < k → k < 34 → ∃ n, B ≤ n ∧ v n ≠ v (n + k)) :
    Eventual v 34 ∧ ∀ k, 0 < k → k < 34 → ¬ Eventual v k := by
  have repeatAt : ∀ t n, B ≤ n → v (n + 34 * t) = v n := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro n hn
      rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih n hn]
  refine ⟨⟨B, period⟩, ?_⟩
  intro k hk small ⟨start, other⟩
  obtain ⟨n, hn, mismatch⟩ := witness k hk small
  have eq := other (n + 34 * start) (by omega)
  have move : n + 34 * start + k = (n + k) + 34 * start := by omega
  rw [move, repeatAt start (n + k) (by omega), repeatAt start n hn] at eq
  exact mismatch eq.symm

set_option maxRecDepth 10000 in
private theorem path_witnesses : (List.range 33).all (fun i =>
    (List.range 34).any (fun j => pathValue (52+j) != pathValue (52+j+(i+1)))) = true := by
  decide

theorem path_least : Eventual pathValue 34 ∧
    ∀ k, 0 < k → k < 34 → ¬ Eventual pathValue k := by
  apply least_from_window path_period
  intro k pos small
  have h := List.all_eq_true.mp path_witnesses (k-1) (List.mem_range.mpr (by omega))
  obtain ⟨j, _, diff⟩ := List.any_eq_true.mp h
  refine ⟨52 + j, by omega, ?_⟩
  have ek : k - 1 + 1 = k := by omega
  simpa [ek] using diff

/-- The all-unary, four-level core is an ordinary path with five
core vertices and h handle vertices. -/
def unaryFour (h : Nat) : Nat := pathValue (h + 5)

theorem unary_first_index (start : Nat) :
    (∀ h, start ≤ h → unaryFour (h + 34) = unaryFour h) ↔ 47 ≤ start := by
  constructor
  · intro all
    by_cases early : start ≤ 46
    · have diff : unaryFour (46 + 34) ≠ unaryFour 46 := by decide
      exact False.elim (diff (all 46 early))
    · omega
  · intro good h large
    unfold unaryFour
    rw [show h + 34 + 5 = (h + 5) + 34 by omega, path_period (h + 5) (by omega)]

theorem unary_least : Eventual unaryFour 34 ∧
    ∀ k, 0 < k → k < 34 → ¬ Eventual unaryFour k := by
  apply least_from_window ((unary_first_index 47).mpr (by decide))
  intro k pos small
  have h := List.all_eq_true.mp path_witnesses (k-1) (List.mem_range.mpr (by omega))
  obtain ⟨j, _, diff⟩ := List.any_eq_true.mp h
  refine ⟨47 + j, by omega, ?_⟩
  have ek : k - 1 + 1 = k := by omega
  have left : 47+j+5 = 52+j := by omega
  have right : 47+j+k+5 = 52+j+k := by omega
  simpa [unaryFour, left, right, ek] using diff

/-- The path option recurrence suffices in place of an assumed path period. -/
theorem finite_window_from_rules {S : Type} (rank : S → Nat) (p : Nat → Nat)
    (value : S → Nat → Nat) (boundary : S → Nat → Nat → Prop)
    (keep : S → S → Nat → Prop) (B : Nat)
    (cut_bound : ∀ s cut k, boundary s cut k → cut ≤ 2)
    (smaller : ∀ s t k, keep s t k → rank t < rank s)
    (pathRule : ∀ n, IsMex (PathOptions p n) (p n))
    (rule : ∀ s h, 2 ≤ h → IsMex (Options p value boundary keep s h) (value s h))
    (window : ∀ s h, B ≤ h → h < B + 88 → value s (h + 34) = value s h) :
    ∀ h, B ≤ h → ∀ s, value s (h + 34) = value s h := by
  apply finite_window rank p value boundary keep B cut_bound smaller _ rule window
  intro n large
  rw [path_unique p pathRule (n + 34), path_unique p pathRule n, path_period n large]

#print axioms path_unique
#print axioms unary_first_index
#print axioms unary_least
#print axioms finite_window_from_rules

end NodeKayles
