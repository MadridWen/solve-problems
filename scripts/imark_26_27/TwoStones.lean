import Init

/-!
Sharp convergence for i-Mark({2},{2,3}) and i-Mark({2},{3,4}).
Lean 4.36.0. The two games share the same mex recursion and reset lemma.
-/
namespace TwoStones
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

-- 9 means "no move". There are at most three followers, so mex is at most 3.
def mex (x y z : Nat) : Nat :=
  if 0 ∉ [x,y,z] then 0 else if 1 ∉ [x,y,z] then 1 else
    if 2 ∉ [x,y,z] then 2 else 3

theorem mex_spec (x y z : Nat) :
    mex x y z ∉ [x,y,z] ∧ ∀ i, i < mex x y z → i ∈ [x,y,z] := by
  unfold mex
  simp only [List.mem_cons, List.not_mem_nil]
  split <;> try split <;> try split
  all_goals grind

def game (d n : Nat) : Nat :=
  mex (if 2 ≤ n then game d (n-2) else 9)
    (if 0 < n ∧ n%3 = 0 then game d (n/3) else 9)
    (if 0 < n ∧ 1 < d ∧ n%d = 0 then game d (n/d) else 9)
termination_by n
decreasing_by
  all_goals first | omega | apply Nat.div_lt_self <;> omega

def divVal (d n : Nat) (g : Nat → Nat) :=
  if 0 < n ∧ 1 < d ∧ n%d = 0 then g (n/d) else 9

def step (d n x : Nat) := mex x (divVal 3 n (game d)) (divVal d n (game d))

def flag (d n : Nat) : Prop :=
  (n%3 = 0 ∧ game d (n/3) = 0) ∨ (n%d = 0 ∧ game d (n/d) = 0)

variable {d n : Nat}

theorem zero_step (hd : 1 < d) (hn : 0 < n) (x : Nat) :
    step d n x = 0 ↔ x ≠ 0 ∧ ¬ flag d n := by
  unfold step mex divVal flag
  simp [hn, hd]
  split <;> split <;> simp_all <;> grind

theorem lose (hd : 1 < d) (hn : 2 ≤ n) :
    game d n = 0 ↔ game d (n-2) ≠ 0 ∧ ¬ flag d n := by
  rw [show game d n = step d n (game d (n-2)) by
    rw [game]; simp [step, divVal, hn]]
  exact zero_step hd (by omega) _

theorem odd (hd : d = 2 ∨ d = 4) (hn : n%2 = 1) :
    game d n = 0 ↔ n%4 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2
    · have e : n = 1 := by omega
      subst n; rcases hd with rfl | rfl <;> decide +kernel
    rw [lose (by omega) (by omega), flag]
    have sub := ih (n-2) (by omega) (by omega)
    have nd : n%d ≠ 0 := by rcases hd with rfl | rfl <;> omega
    by_cases h : n%3 = 0
    · have div := ih (n/3) (by omega) (by omega)
      omega
    · omega

-- A trial may start with any two naturals, even outside the legal seed range.
def trial (d start a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | j+2 => step d (start+j+2) (trial d start a b j)

def Legal (d start a b : Nat) : Prop :=
  let count := fun n : Nat => (if 2 ≤ n then 1 else 0) +
    (if n > 0 ∧ n%3 = 0 then 1 else 0) + (if n > 0 ∧ n%d = 0 then 1 else 0)
  a ≤ count start ∧ b ≤ count (start+1)

-- If two runs still differ, a flag cannot drop anywhere on this stride.
theorem persistent (hd : 1 < d) (s a b c e j : Nat)
    (diff : trial d s a b (j+2) ≠ trial d s c e (j+2)) :
    ∀ x, s+2 ≤ x → x ≤ s+j+2 → x%2 = (s+j+2)%2 →
      flag d x → flag d (s+j+2) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro x lo hi par hx
    by_cases eq : x = s+j+2
    · exact eq ▸ hx
    have hj : 2 ≤ j := by omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    have prev : trial d s a b (i+2) ≠ trial d s c e (i+2) := by
      intro h; exact diff (congrArg (step d (s+(i+2)+2)) h)
    have old := ih i (by omega) prev x lo (by omega) (by omega) hx
    have nz (u v : Nat) : trial d s u v (i+2) ≠ 0 := by
      rw [trial, Ne, zero_step hd (by omega)]
      exact fun h => h.2 old
    apply Classical.byContradiction
    intro off
    apply diff
    simp only [trial]
    exact ((zero_step hd (by omega) _).mpr ⟨nz a b,off⟩).trans
      ((zero_step hd (by omega) _).mpr ⟨nz c e,off⟩).symm

def Rising (d l r : Nat) : Prop :=
  ∀ x y, l ≤ x → x ≤ y → y ≤ r → x%2 = l%2 → y%2 = l%2 → flag d x → flag d y

theorem rise_of_diff (hd : 1 < d) (s a b c e j : Nat)
    (diff : trial d s a b (j+2) ≠ trial d s c e (j+2)) :
    ∀ l, s+2 ≤ l → l%2 = (s+j+2)%2 → Rising d l (s+j+2) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l lo par x y h1 h2 h3 h4 h5 hx
    by_cases eq : y = s+j+2
    · subst y
      exact persistent hd s a b c e j diff x (by omega) (by omega) (by omega) hx
    obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    have prev : trial d s a b (i+2) ≠ trial d s c e (i+2) := by
      intro h; exact diff (congrArg (step d (s+(i+2)+2)) h)
    exact ih i (by omega) prev l lo (by omega) x y h1 h2 (by omega) h4 h5 hx

theorem odd_drop (hd : d = 2 ∨ d = 4) (l : Nat) (hl : l%2 = 1) :
    ¬ Rising d l (l+12) := by
  intro rise
  let p := l + ((15 - l%12)%12)
  have hp : l ≤ p ∧ p ≤ l+10 ∧ p%12 = 3 := by
    unfold p; omega
  have f : flag d p := Or.inl ⟨by omega, (odd hd (by omega)).mpr (by omega)⟩
  have h := rise p (p+2) (by omega) (by omega) (by omega) (by omega) (by omega) f
  unfold flag at h
  rcases hd with rfl | rfl <;> omega

theorem even_two (l : Nat) (hl : l%2 = 0) : ¬ Rising 2 l (l+12) := by
  intro rise
  let p := l + ((10 - l%8)%8)
  have hp : l ≤ p ∧ p ≤ l+6 ∧ p%8 = 2 := by
    unfold p; omega
  have f : flag 2 p := Or.inr ⟨by omega, (odd (Or.inl rfl) (by omega)).mpr (by omega)⟩
  have up (i : Nat) (a : i ≤ 6) (b : i%2 = 0) : flag 2 (p+i) :=
    rise p (p+i) (by omega) (by omega) (by omega) (by omega) (by omega) f
  have f2 := up 2 (by decide) (by decide)
  have f4 := up 4 (by decide) (by decide)
  have f6 := up 6 (by decide) (by decide)
  have mid := odd (d := 2) (n := (p+4)/2) (Or.inl rfl) (by omega)
  unfold flag at f2 f4 f6
  have h : (p+4)%3 = 0 := by omega
  have z : game 2 ((p+6)/2) = 0 := by omega
  have a := ((lose (by decide) (by omega)).mp z).1
  rw [show (p+6)/2-2 = (p+2)/2 by omega] at a
  omega

-- If 12t+10 is winning, its smaller companion 4t+2 must be losing.
theorem companion (t : Nat) (w : game 4 (12*t+10) ≠ 0) :
    game 4 (4*t+2) = 0 := by
  have prev := lose (d := 4) (n := 12*t+10) (by decide) (by omega)
  simp only [flag, show 12*t+10-2 = 12*t+8 by omega] at prev
  have z8 : game 4 (12*t+8) = 0 := by omega
  have a := (lose (by decide) (by omega)).mp z8
  unfold flag at a
  rw [show (12*t+8)/4 = 3*t+2 by omega, show 12*t+8-2 = 12*t+6 by omega] at a
  apply Classical.byContradiction
  intro nonzero
  have six := lose (d := 4) (n := 12*t+6) (by decide) (by omega)
  rw [flag, show (12*t+6)/3 = 4*t+2 by omega, show 12*t+6-2 = 12*t+4 by omega] at six
  have z4 : game 4 (12*t+4) = 0 := by omega
  have b := (lose (by decide) (by omega)).mp z4
  rw [flag, show (12*t+4)/4 = 3*t+1 by omega, show 12*t+4-2 = 12*t+2 by omega] at b
  have two := lose (d := 4) (n := 12*t+2) (by decide) (by omega)
  rw [flag, show 12*t+2-2 = 12*t by omega] at two
  have z0 : game 4 (12*t) = 0 := by omega
  have forbid (x : Nat) (hx : game 4 x ≠ 0) : x%4 ≠ 1 :=
    fun e => hx ((odd (Or.inr rfl) (by omega)).mpr e)
  have f1 := forbid (3*t+1) (by omega)
  have f2 := forbid (3*t+2) (by omega)
  have ht : 0 < t := by omega
  have c := (lose (by decide) (by omega)).mp z0
  rw [flag, show 12*t/4 = 3*t by omega] at c
  have f0 := forbid (3*t) (by omega)
  have eq : t%4 = 2 := by
    have h0 : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rcases h0 with h | h | h | h <;> omega
  have z := (odd (d := 4) (n := 3*t-1) (Or.inr rfl) (by omega)).mpr (by omega)
  have pre := lose (d := 4) (n := 12*t-2) (by decide) (by omega)
  rw [flag, show 12*t-2-2 = 12*t-4 by omega] at pre
  have pre' := lose (d := 4) (n := 12*t-4) (by decide) (by omega)
  rw [flag, show (12*t-4)/4 = 3*t-1 by omega] at pre'
  omega

theorem triple (t : Nat) (a : game 4 (12*t+10) ≠ 0)
    (b : game 4 (16*t+14) ≠ 0) (c : game 4 (16*t+16) ≠ 0) : False := by
  have z := companion t a
  have n4 := lose (d := 4) (n := 4*t+4) (by decide) (by omega)
  rw [show 4*t+4-2 = 4*t+2 by omega] at n4
  have n16 := lose (d := 4) (n := 16*t+16) (by decide) (by omega)
  rw [flag, show (16*t+16)/4 = 4*t+4 by omega, show 16*t+16-2 = 16*t+14 by omega] at n16
  have m : (16*t+16)%3 = 0 := by omega
  have q : game 4 ((16*t+16)/3) = 0 := by omega
  have r := (lose (by decide) (by omega)).mp q
  rw [show (16*t+16)/3-2 = (16*t+10)/3 by omega] at r
  have n14 := lose (d := 4) (n := 16*t+14) (by decide) (by omega)
  rw [flag, show 16*t+14-2 = 16*t+12 by omega] at n14
  have z12 : game 4 (16*t+12) = 0 := by omega
  have n10 := (lose (by decide) (by omega)).mp z12
  rw [show 16*t+12-2 = 16*t+10 by omega] at n10
  have v := lose (d := 4) (n := 16*t+10) (by decide) (by omega)
  rw [flag, show 16*t+10-2 = 16*t+8 by omega] at v
  have z8 : game 4 (16*t+8) = 0 := by omega
  have last := (lose (by decide) (by omega)).mp z8
  rw [flag, show (16*t+8)/4 = 4*t+2 by omega] at last
  omega

theorem even_four (l : Nat) (hl : l%2 = 0) : ¬ Rising 4 l (l+16) := by
  intro rise
  let p := l + ((20 - l%16)%16)
  have hp : l ≤ p ∧ p ≤ l+14 ∧ p%16 = 4 := by unfold p; omega
  have f : flag 4 p := Or.inr ⟨by omega, (odd (Or.inr rfl) (by omega)).mpr (by omega)⟩
  have f2 := rise p (p+2) (by omega) (by omega) (by omega) (by omega) (by omega) f
  unfold flag at f2
  have h : (p+2)%3 = 0 := by omega
  have lower : l+12 ≤ p := by
    by_cases e : l+12 ≤ p
    · exact e
    have f6 := rise p (p+6) (by omega) (by omega) (by omega) (by omega) (by omega) f
    unfold flag at f6
    omega
  obtain ⟨t,ht⟩ : ∃ t, p = 48*t+52 := ⟨(p-52)/48, by omega⟩
  have off (x : Nat) (a : l ≤ x) (b : x ≤ p-2) (c : x%2 = 0) : ¬ flag 4 x := by
    intro hx
    have e := rise x (p-2) a b (by omega) (by omega) (by omega) hx
    unfold flag at e
    omega
  have a := off (48*t+40) (by omega) (by omega) (by omega)
  have b := off (48*t+42) (by omega) (by omega) (by omega)
  have c := off (48*t+48) (by omega) (by omega) (by omega)
  rw [flag, show (48*t+40)/4 = 12*t+10 by omega] at a
  rw [flag, show (48*t+42)/3 = 16*t+14 by omega] at b
  rw [flag, show (48*t+48)/3 = 16*t+16 by omega] at c
  exact triple t (by omega) (by omega) (by omega)

def Agreement (d bound : Nat) : Prop :=
  ∀ s a b c e i, bound ≤ i → trial d s a b i = trial d s c e i

theorem upper14 : Agreement 2 14 := by
  intro s a b c e i hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  apply Classical.byContradiction
  intro h
  let l := s+j+2-12
  have r := rise_of_diff (by decide) s a b c e j h l (by unfold l; omega) (by unfold l; omega)
  rw [show s+j+2 = l+12 by unfold l; omega] at r
  by_cases p : l%2 = 0
  · exact even_two l p r
  exact odd_drop (Or.inl rfl) l (by omega) r

theorem upper18 : Agreement 4 18 := by
  intro s a b c e i hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  apply Classical.byContradiction
  intro h
  let l := s+j+2-16
  have r := rise_of_diff (by decide) s a b c e j h l (by unfold l; omega) (by unfold l; omega)
  rw [show s+j+2 = l+16 by unfold l; omega] at r
  by_cases p : l%2 = 0
  · exact even_four l p r
  apply odd_drop (d := 4) (Or.inr rfl) l (by omega)
  intro x y a' b' c' d' e'
  exact r x y a' b' (by omega) d' e'

-- With the correct first two values the recurrence reproduces the game.
theorem replay (d s i : Nat) :
    trial d s (game d s) (game d (s+1)) i = game d (s+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | j+2 =>
      rw [trial, ih j (by omega)]
      conv => rhs; rw [game]
      have a : 2 ≤ s+(j+2) := by omega
      have b : s+(j+2)-2 = s+j := by omega
      simp [step, divVal, a, b, Nat.add_assoc]

theorem correct {d bound : Nat} (h : Agreement d bound)
    (s a b i : Nat) (hi : bound ≤ i) : trial d s a b i = game d (s+i) :=
  (h s a b (game d s) (game d (s+1)) i hi).trans (replay d s i)

theorem lower14 : Legal 2 2 0 0 ∧ Legal 2 2 0 1 ∧
    trial 2 2 0 0 13 = 2 ∧ trial 2 2 0 1 13 = 1 := by
  unfold Legal
  decide +kernel

theorem lower18 : Legal 4 3 0 0 ∧ Legal 4 3 0 1 ∧
    trial 4 3 0 0 17 = 2 ∧ trial 4 3 0 1 17 = 1 := by
  unfold Legal
  decide +kernel

#print axioms mex_spec
#print axioms correct
#print axioms upper14
#print axioms upper18
#print axioms lower14
#print axioms lower18
end TwoStones
