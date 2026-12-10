import NodeKayles

/-! A fork with two one-vertex leaves and an arbitrarily long third arm.
Vertices have integer coordinates -2 and -1 (short leaves), 0 (hub), and
1,...,h (long arm). -/
namespace NodeKaylesFork
open NodeKayles

def vertex (h x : Int) : Prop := -2 ≤ x ∧ x ≤ h

def adjacent (x y : Int) : Prop :=
  ((x = -2 ∨ x = -1) ∧ y = 0) ∨ ((y = -2 ∨ y = -1) ∧ x = 0) ∨
  (0 ≤ x ∧ 0 ≤ y ∧ (x + 1 = y ∨ y + 1 = x))

def survives (h z x : Int) : Prop := vertex h x ∧ x ≠ z ∧ ¬adjacent z x

def survivesEdge (h z x y : Int) : Prop :=
  survives h z x ∧ survives h z y ∧ adjacent x y

private def interval (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

private def intervalEdge (lo hi x y : Int) : Prop :=
  interval lo hi x ∧ interval lo hi y ∧ (x+1 = y ∨ y+1 = x)

def residualVertices (h z x : Int) : Prop :=
  if z = -2 then x = -1 ∨ interval 1 h x
  else if z = -1 then x = -2 ∨ interval 1 h x
  else if z = 0 then interval 2 h x
  else if z = 1 then (x = -2 ∨ x = -1) ∨ interval 3 h x
  else vertex (z-2) x ∨ interval (z+2) h x

def residualEdges (h z x y : Int) : Prop :=
  if z = -2 ∨ z = -1 then intervalEdge 1 h x y
  else if z = 0 then intervalEdge 2 h x y
  else if z = 1 then intervalEdge 3 h x y
  else (vertex (z-2) x ∧ vertex (z-2) y ∧ adjacent x y) ∨ intervalEdge (z+2) h x y

/-- Case by case, deleting a vertex and all its neighbors leaves exactly the
specified isolated leaves, ordinary path, and (for z≥2) shorter fork.
Both the vertex sets and the surviving edges are characterized. -/
theorem closed_neighborhood (h z : Int) (height : 0 ≤ h) (legal : vertex h z) :
    (∀ x, survives h z x ↔ residualVertices h z x) ∧
    (∀ x y, survivesEdge h z x y ↔ residualEdges h z x y) := by
  simp only [vertex] at legal
  constructor
  · intro x
    simp only [survives, residualVertices, vertex, adjacent, interval]
    repeat' split
    all_goals omega
  · intro x y
    simp only [survivesEdge, survives, residualEdges, intervalEdge, interval, vertex, adjacent]
    repeat' split
    all_goals omega

/-- The first two options are the hub and a short leaf. Playing the first
vertex of the long arm leaves two isolated leaves, which cancel under XOR.
A move at its far end, or strictly inside, leaves the indicated shorter fork. -/
def ForkOptions (v : Nat → Nat) (h x : Nat) : Prop :=
  x = pathValue (h-1) ∨ x = 1 ^^^ pathValue h ∨
  (0 < h ∧ x = pathValue (h-2)) ∨ (2 ≤ h ∧ x = v (h-2)) ∨
  ∃ a b, a+b+3 = h ∧ x = v a ^^^ pathValue b

private def digits : Nat := 0xef392809968c495842d58421804d5e44918f392809968c495842250421804d5e449180392809968c495842210421804d5e449180392809968c495842210421804d5e449180392809968c495842210421804d5e449180312009968c495842210021804d5e449180312009968c495842210021804958449180312001968746584221002130495824918031200126374653422100213007564471003120012233425332210021300115041100312

/-- The first 345 entries occupy consecutive base-16 digits, least significant
first. The candidate extends the final block of length 34 periodically. -/
def value (h : Nat) : Nat :=
  let i := if h < 311 then h else 311 + (h-311)%34
  (digits >>> (4*i))%16

theorem periodic (h : Nat) (late : 311 ≤ h) : value (h+34) = value h := by
  unfold value
  have e : (h+34-311)%34 = (h-311)%34 := by omega
  rw [if_neg (show ¬h+34<311 by omega), if_neg (show ¬h<311 by omega), e]

private def optionsList (h : Nat) : List Nat :=
  [pathValue (h-1), 1 ^^^ pathValue h] ++
    (if 0<h then [pathValue (h-2)] else []) ++
    (if 2≤h then [value (h-2)] else []) ++
    (List.range (h-2)).map (fun a => value a ^^^ pathValue (h-3-a))

private theorem list_correct (h x : Nat) : x ∈ optionsList h ↔ ForkOptions value h x := by
  have interior : (∃ a, a < h-2 ∧ value a ^^^ pathValue (h-3-a) = x) ↔
      ∃ a b, a+b+3 = h ∧ x = value a ^^^ pathValue b := by
    constructor
    · rintro ⟨a, lt, hx⟩
      exact ⟨a,h-3-a,by omega,hx.symm⟩
    · rintro ⟨a,b,e,hx⟩
      exact ⟨a,by omega,by rw [show h-3-a = b by omega,hx]⟩
  by_cases one : 0<h <;> by_cases two : 2≤h <;>
    simp [ForkOptions, optionsList, one, two, interior, or_assoc]

private def valid (h : Nat) : Bool :=
  let opts := optionsList h
  !(opts.contains (value h)) && (List.range (value h)).all (fun x => opts.contains x)

private def block (i : Nat) : Bool := (List.range 34).all (fun k => valid (34*i+k))

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem ok0 : block 0 = true := by decide +kernel
private theorem ok1 : block 1 = true := by decide +kernel
private theorem ok2 : block 2 = true := by decide +kernel
private theorem ok3 : block 3 = true := by decide +kernel
private theorem ok4 : block 4 = true := by decide +kernel
private theorem ok5 : block 5 = true := by decide +kernel
private theorem ok6 : block 6 = true := by decide +kernel
private theorem ok7 : block 7 = true := by decide +kernel
private theorem ok8 : block 8 = true := by decide +kernel
private theorem ok9 : block 9 = true := by decide +kernel
private theorem ok10 : block 10 = true := by decide +kernel
private theorem ok11 : block 11 = true := by decide +kernel
private theorem ok12 : block 12 = true := by decide +kernel

private theorem blocks (i : Fin 13) : block i.val = true := by
  rcases i with ⟨n, lt⟩
  match n with
  | 0 => exact ok0
  | 1 => exact ok1
  | 2 => exact ok2
  | 3 => exact ok3
  | 4 => exact ok4
  | 5 => exact ok5
  | 6 => exact ok6
  | 7 => exact ok7
  | 8 => exact ok8
  | 9 => exact ok9
  | 10 => exact ok10
  | 11 => exact ok11
  | 12 => exact ok12
  | _+13 => omega

private theorem finite_rule (h : Nat) (lt : h < 433) :
    IsMex (ForkOptions value h) (value h) := by
  let i : Fin 13 := ⟨h/34,by omega⟩
  have check := List.all_eq_true.mp (blocks i) (h%34) (List.mem_range.mpr (by omega))
  have repr : 34*i.val+h%34=h := by dsimp [i]; omega
  rw [repr] at check
  simp [valid, List.all_eq_true] at check
  exact ⟨fun hyp => check.1 ((list_correct h _).mpr hyp),
         fun n hn => (list_correct h n).mp (check.2 n hn)⟩

/-- At every arm length, the displayed integer is the mex of exactly the legal
move values. The induction moves each long interior cut by 34 on one side. -/
theorem game_rule (n : Nat) : IsMex (ForkOptions value n) (value n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < 433
    · exact finite_rule n short
    let h := n-34
    have large : 311+88≤h := by dsimp [h]; omega
    have e : n = h+34 := by dsimp [h]; omega
    have prev := ih h (by dsimp [h]; omega)
    have same (x : Nat) : ForkOptions value n x ↔ ForkOptions value h x := by
      simp only [ForkOptions, show 0<n by omega, show 0<h by omega,
                 show 2≤n by omega, show 2≤h by omega, true_and]
      rw [e, show h+34-1 = (h-1)+34 by omega, show h+34-2=(h-2)+34 by omega,
          path_period (h-1) (by omega), path_period h (by omega), path_period (h-2) (by omega),
          periodic (h-2) (by omega)]
      exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
        (split_shift large path_period (fun i _ hi => periodic i hi)))))
    have vn : value n = value h := e ▸ periodic h (by omega)
    constructor
    · rw [vn]
      exact fun hx => prev.1 ((same _).mp hx)
    · rw [vn]
      exact fun j hj => (same _).mpr (prev.2 j hj)

/-- The mex recurrence determines the values uniquely, so the checked candidate
agrees at every length with the sequence obtained by actually playing the game. -/
theorem unique (f : Nat → Nat) (rule : ∀ n, IsMex (ForkOptions f n) (f n)) :
    ∀ n, f n = value n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply mex_unique _ (rule n) (game_rule n)
    intro x
    unfold ForkOptions
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    apply or_congr
    · apply and_congr_right
      intro hn
      rw [ih (n-2) (by omega)]
    · constructor <;> rintro ⟨a,b,total,hx⟩
      · exact ⟨a,b,total,by rw [← ih a (by omega)]; exact hx⟩
      · exact ⟨a,b,total,by rw [ih a (by omega)]; exact hx⟩

private theorem witnesses : (List.range 33).all (fun k => (List.range 34).any
    (fun j => value (311+j) != value (311+j+(k+1)))) = true := by decide +kernel

/-- For the four-level suffix (1,1,1,2) the handle counted in the report is
three edges shorter than the long arm counted here. -/
def fourLevel (h : Nat) := value (h+3)

theorem first_index (start : Nat) :
    (∀ h, start ≤ h → fourLevel (h+34) = fourLevel h) ↔ 308 ≤ start := by
  constructor
  · intro all
    by_cases small : start ≤ 307
    · have diff : fourLevel (307+34) ≠ fourLevel 307 := by decide
      exact False.elim (diff (all 307 small))
    · omega
  · intro good h late
    unfold fourLevel
    rw [show h+34+3=(h+3)+34 by omega, periodic _ (by omega)]

theorem least_period : Eventual fourLevel 34 ∧ ∀ k, 0<k → k<34 → ¬Eventual fourLevel k := by
  apply least_from_window ((first_index 308).mpr (by decide))
  intro k pos small
  have h := List.all_eq_true.mp witnesses (k-1) (List.mem_range.mpr (by omega))
  obtain ⟨j,_,diff⟩ := List.any_eq_true.mp h
  refine ⟨308+j,by omega,?_⟩
  have a : 308+j+3=311+j := by omega
  have b : 308+j+k+3=311+j+k := by omega
  have c : k-1+1=k := by omega
  simpa [fourLevel,a,b,c] using diff

#print axioms closed_neighborhood
#print axioms unique
#print axioms first_index
#print axioms least_period
end NodeKaylesFork
