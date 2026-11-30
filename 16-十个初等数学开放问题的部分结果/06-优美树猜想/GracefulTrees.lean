import Std

namespace GracefulTreeAttempt

/-- An edge crossing the insertion gap gains one unit of length. -/
def shifted (crosses : Nat → Bool) (k : Nat) : Nat :=
  if crosses k then k + 1 else k

theorem adjacent_collision (crosses : Nat → Bool) (k : Nat) :
    shifted crosses k = shifted crosses (k+1) ↔
    crosses k = true ∧ crosses (k+1) = false := by
  cases h : crosses k <;> cases h' : crosses (k+1) <;>
    simp [shifted, h, h'] <;> omega

private theorem staysTrue (c : Nat → Bool) (m a : Nat)
    (step : ∀ k, 1 ≤ k → k < m → c k = true → c (k+1) = true)
    (ha : 1 ≤ a) (start : c a = true) :
    ∀ b, a ≤ b → b ≤ m → c b = true := by
  intro b
  induction b with
  | zero => intro hab; omega
  | succ b ih =>
    intro hab hbm
    by_cases he : a = b+1
    · rw [← he]; exact start
    · exact step b (by omega) (by omega) (ih (by omega) (by omega))

/-- If the old differences stay distinct and omit the proposed new difference t,
    their crossing pattern is forced, even for t = m+1. -/
theorem crossing_necessary (c : Nat → Bool) (m t : Nat) (ht : 1 ≤ t) (hmax : t ≤ m+1)
    (distinct : ∀ a b, 1 ≤ a → a < b → b ≤ m → shifted c a ≠ shifted c b)
    (missing : ∀ a, 1 ≤ a → a ≤ m → shifted c a ≠ t) :
    ∀ k, 1 ≤ k → k ≤ m → (c k = true ↔ t ≤ k) := by
  have step : ∀ i, 1 ≤ i → i < m → c i = true → c (i+1) = true := by
    intro i hi him ci
    cases hn : c (i+1) with
    | true => rfl
    | false =>
      exact False.elim (distinct i (i+1) hi (by omega) (by omega)
        ((adjacent_collision c i).2 ⟨ci, hn⟩))
  intro k hk hkm
  constructor
  · intro ck
    by_cases h : t ≤ k
    · exact h
    exfalso
    have before : c (t-1) = true :=
      staysTrue c m k step hk ck (t-1) (by omega) (by omega)
    have forbidden := missing (t-1) (by omega) (by omega)
    simp [shifted, before] at forbidden
    omega
  · intro htk
    have ct : c t = true := by
      cases h : c t with
      | true => rfl
      | false =>
        have contradiction := missing t ht (by omega)
        simp [shifted, h] at contradiction
    exact staysTrue c m t step ht ct k htk hkm

/-- The image of the shifted suffix on [1,m] is exactly [1,m+1] minus t. -/
theorem suffix_image (m t j : Nat) (ht : 1 ≤ t) (hm : t ≤ m+1) :
    (∃ k, 1 ≤ k ∧ k ≤ m ∧ (if t ≤ k then k + 1 else k) = j) ↔
      1 ≤ j ∧ j ≤ m+1 ∧ j ≠ t := by
  constructor
  · rintro ⟨k, hk, hkm, h⟩
    split at h <;> omega
  · rintro ⟨hj, hjm, hjt⟩
    by_cases h : j < t
    · refine ⟨j, hj, by omega, ?_⟩
      simp [show ¬t ≤ j by omega]
    · refine ⟨j-1, by omega, by omega, ?_⟩
      simp [show t ≤ j-1 by omega]
      omega

private def slide (gap old : Nat) := if gap ≤ old then old+1 else old
private def distance (a b : Nat) := (a-b)+(b-a)

def gapWeights (gap : Nat) : List Nat :=
  let s := slide gap
  [distance (s 1) (s 2), distance (s 2) (s 4),
   distance (s 4) (s 0), distance (s 0) (s 3), distance (s 2) gap]

theorem no_gap_works : ∀ g : Fin 6, ¬ (gapWeights g.val).Nodup := by decide

/-- The unused labels are lo+1,...,lo+n. The active spine vertex lies just
    outside this interval, on the side indicated by high. -/
def active (lo n : Nat) (high : Bool) := if high then lo+n+1 else lo
def picked (lo n : Nat) (high : Bool) := if high then lo+1 else lo+n
def nextLo (lo : Nat) (high : Bool) := if high then lo+1 else lo
def nextSide (high go : Bool) := if go then !high else high

/-- Each flag indicates whether we move to the newly labelled child
    (the next spine vertex) or stay at the parent (the child is a leaf). -/
def visit (lo : Nat) (high : Bool) : List Bool → List (Nat × Nat)
  | [] => []
  | go :: rest =>
    (active lo (rest.length+1) high, picked lo (rest.length+1) high) ::
      visit (nextLo lo high) (nextSide high go) rest

/-- The active label in the next state is the intended old or new vertex. -/
theorem parent_transition (lo n : Nat) (high go : Bool) :
    active (nextLo lo high) n (nextSide high go) =
      (if go then picked lo (n+1) high else active lo (n+1) high) := by
  cases high <;> cases go <;> simp [active, picked, nextLo, nextSide] <;> omega

theorem child_labels (lo : Nat) (high : Bool) (moves : List Bool) (x : Nat) :
    x ∈ (visit lo high moves).map Prod.snd ↔ lo < x ∧ x ≤ lo+moves.length := by
  induction moves generalizing lo high with
  | nil => simp [visit]
  | cons go rest ih =>
    simp only [visit, List.map_cons, List.mem_cons, List.length_cons]
    rw [ih]
    cases high <;> simp [picked, nextLo] <;> omega

theorem child_labels_distinct (lo : Nat) (high : Bool) (moves : List Bool) :
    ((visit lo high moves).map Prod.snd).Nodup := by
  induction moves generalizing lo high with
  | nil => simp [visit]
  | cons go rest ih =>
    simp only [visit, List.map_cons, List.nodup_cons]
    constructor
    · intro h
      rw [child_labels] at h
      cases high <;> simp [picked, nextLo] at h <;> omega
    · apply ih

def countdown : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: countdown n

theorem caterpillar_differences (lo : Nat) (high : Bool) (moves : List Bool) :
    (visit lo high moves).map (fun e => distance e.1 e.2) = countdown moves.length := by
  induction moves generalizing lo high with
  | nil => rfl
  | cons go rest ih =>
    simp only [visit, List.map_cons, List.length_cons, countdown]
    rw [ih]
    cases high <;> simp [active, picked, distance] <;> omega

end GracefulTreeAttempt
