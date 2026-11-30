import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Init

/-! Prefix reversals on any alphabet. A split with a prefix of length zero
or one is an idle move; such moves never improve a shortest path. -/
namespace PrefixReversal
variable {α : Type*}

/-- An explicit path with exactly k prefix reversals. -/
inductive Path : Nat → List α → List α → Prop
  | nil (w) : Path 0 w w
  | step (p q) {k v} : Path k (p.reverse ++ q) v → Path (k+1) (p ++ q) v

theorem Path.join {i j : Nat} {x y z : List α} (h : Path i x y) (g : Path j y z) :
    Path (i+j) x z := by
  induction h with
  | nil => simpa using g
  | step p q h ih => simpa [Nat.succ_add] using step p q (ih g)

theorem Path.flip (p q : List α) : Path 1 (p ++ q) (p.reverse ++ q) :=
  Path.step p q (Path.nil _)

theorem Path.symm {k : Nat} {w v : List α} (h : Path k w v) : Path k v w := by
  induction h with
  | nil => exact Path.nil _
  | step p q h ih => simpa using ih.join (Path.flip p.reverse q)

theorem Path.suffix {k : Nat} {w v : List α} (h : Path k w v) (z : List α) :
    Path k (w ++ z) (v ++ z) := by
  induction h with
  | nil => exact Path.nil _
  | step p q h ih => simpa [List.append_assoc] using Path.step p (q ++ z) (by simpa [List.append_assoc] using ih)

theorem Path.perm {k : Nat} {w v : List α} (h : Path k w v) : w.Perm v := by
  induction h with
  | nil => exact List.Perm.refl _
  | step p q h ih => exact ((List.reverse_perm p).symm.append_right q).trans ih

/-- Joining two end paths after matching a suffix; the middle path only
flips prefixes of the unmatched portions. -/
theorem common_suffix {s t a b tail : List α} {i j k : Nat}
    (hs : Path i s (a ++ tail)) (ht : Path j t (b ++ tail)) (hm : Path k a b) :
    Path (i+k+j) s t := (hs.join (hm.suffix tail)).join ht.symm

private theorem bring_last (p q : List α) (b : α) :
    Path 2 (p ++ b :: q) ((q.reverse ++ p) ++ [b]) := by
  have h₁ := Path.flip (p ++ [b]) q
  have h₂ := Path.flip ((p ++ [b]).reverse ++ q) []
  simpa [List.append_assoc] using h₁.join (by simpa using h₂)

/-- Count cards of colors other than the distinguished color A. -/
def others [DecidableEq α] (A : α) (w : List α) : Nat := w.countP (· != A)

private theorem split_last (w : List α) (h : w ≠ []) : ∃ l a, w = l ++ [a] := by
  cases hr : w.reverse with
  | nil => simp_all
  | cons a v =>
    exact ⟨v.reverse, a, by simpa using congrArg List.reverse hr⟩

/-- The constructive upper bound of two reversals per non-A card works for
all rearrangements, with no majority assumption. -/
theorem frequency_upper [DecidableEq α] (A : α) {s t : List α} (hp : s.Perm t) :
    ∃ k, k ≤ 2 * others A s ∧ Path k s t := by
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    by_cases hs : s = []
    · subst s
      have := hp.length_eq
      obtain rfl : t = [] := List.length_eq_zero_iff.mp (by simpa using this.symm)
      exact ⟨0, Nat.zero_le _, Path.nil _⟩
    have ht : t ≠ [] := by
      intro h
      subst t
      exact hs (List.length_eq_zero_iff.mp hp.length_eq)
    obtain ⟨s', a, rfl⟩ := split_last s hs
    obtain ⟨t', b, rfl⟩ := split_last t ht
    have one_side (v w : List α) (c : α) (hc : c ≠ A) (hlen : v.length = n)
        (hp' : v.Perm (w ++ [c])) : ∃ k, k ≤ 2 * others A v ∧ Path k v (w ++ [c]) := by
      have hmem : c ∈ v := hp'.mem_iff.mpr (by simp)
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hmem
      have hmove := bring_last l r c
      have hperm := (List.perm_append_right_iff [c]).mp (hmove.perm.symm.trans hp')
      have hshort : (r.reverse ++ l).length < n := by simp at hlen ⊢; omega
      obtain ⟨k,hk,pk⟩ := ih _ hshort hperm rfl
      have hc' : others A (l ++ c :: r) = others A (r.reverse ++ l) + 1 := by
        simp [others, List.countP_append, hc, Nat.add_comm, Nat.add_left_comm]
      exact ⟨2+k, by omega, hmove.join (pk.suffix [c])⟩
    by_cases hab : a = b
    · subst b
      have hp' := (List.perm_append_right_iff [a]).mp hp
      obtain ⟨k,hk,pk⟩ := ih _ (show s'.length < n by simp at hn; omega) hp' rfl
      exact ⟨k, Nat.le_trans hk (by simp [others, List.countP_append]; omega), pk.suffix [a]⟩
    by_cases hb : b = A
    · have ha : a ≠ A := fun h => hab (h.trans hb.symm)
      have hl := hp.length_eq
      obtain ⟨k,hk,pk⟩ := one_side (t' ++ [b]) s' a ha (by omega) hp.symm
      exact ⟨k, by simpa only [others, hp.countP_eq (· != A)] using hk, pk.symm⟩
    · exact one_side (s' ++ [a]) t' b hb hn hp

private def change (a b : Bool) : Nat := if a = b then 0 else 1
private theorem change_comm (a b : Bool) : change a b = change b a := by cases a <;> cases b <;> rfl

/-- Travel from a given color along the list, counting all changes. -/
private def travel (a : Bool) : List Bool → Nat
  | [] => 0
  | x::xs => change a x + travel x xs

private def closed (a b : Bool) : List Bool → Nat
  | [] => change a b
  | x::xs => change a x + closed x b xs

private theorem closed_snoc (a b c : Bool) (w : List Bool) :
    closed a b (w ++ [c]) = closed a c w + change c b := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih => simp [closed, ih, Nat.add_assoc]

private theorem closed_reverse (a b : Bool) (w : List Bool) : closed a b w.reverse = closed b a w := by
  induction w generalizing a b with
  | nil => exact change_comm _ _
  | cons x xs ih => simp [closed_snoc, closed, ih, change_comm x b, Nat.add_comm]

private theorem closed_near (a b : Bool) (w : List Bool) :
    travel a w ≤ closed a b w ∧ closed a b w ≤ travel a w + 1 := by
  induction w generalizing a with
  | nil => cases a <;> cases b <;> decide
  | cons x xs ih => have := ih x; simp only [travel, closed]; omega

private theorem rev_at_end (a : Bool) (p q : List Bool) :
    travel a (p ++ q.reverse) ≤ travel a (p ++ q) + 1 := by
  induction p generalizing a with
  | nil =>
    simp only [List.nil_append]
    have h₁ := (closed_near a a q.reverse).1
    rw [closed_reverse] at h₁
    exact Nat.le_trans h₁ (closed_near a a q).2
  | cons x xs ih => have := ih x; simp only [List.cons_append, travel]; omega

/-- Count changes from a fixed black sentinel at the right end, going back
toward the first card; true represents a non-A card. -/
def potential [DecidableEq α] (A : α) (w : List α) : Nat :=
  travel true (w.reverse.map (· != A))

theorem path_lower [DecidableEq α] (A : α) {w v : List α} {k : Nat} (h : Path k w v) :
    potential A v ≤ potential A w + k := by
  induction h with
  | nil => simp
  | step p q h ih =>
    have hb := rev_at_end true (q.reverse.map (· != A)) (p.reverse.map (· != A))
    have hp : potential A (p.reverse ++ q) ≤ potential A (p ++ q) + 1 := by
      simpa [potential, ← List.map_reverse] using hb
    omega

/-- Interleave each non-A card with a following A. -/
private def inter (A : α) (xs : List α) : List α := xs.flatMap fun x => [x,A]

private theorem white_run (a : Bool) (k : Nat) :
    travel a (List.replicate (k+1) false) = change a false := by
  induction k generalizing a with
  | zero => simp [travel]
  | succ k ih =>
    rw [List.replicate_succ, travel, ih]
    simp [change]

/-- In the following two witness words, e+1 is the number of excess A cards. -/
def startWord (A : α) (e : Nat) (xs : List α) : List α :=
  List.replicate (e+1+xs.length) A ++ xs

def targetWord (A : α) (e : Nat) (xs : List α) : List α :=
  List.replicate (e+1) A ++ inter A xs

private theorem inter_perm (A : α) (xs : List α) :
    (inter A xs).Perm (List.replicate xs.length A ++ xs) := by
  induction xs with
  | nil => simp [inter]
  | cons b bs ih =>
    have hh := (List.Perm.refl [b,A]).append ih
    simp only [inter, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, List.replicate_succ] at hh ⊢
    apply hh.trans
    exact (List.Perm.swap A b _).trans ((List.perm_middle.symm).cons A)

private theorem inter_travel [DecidableEq α] (A : α) (xs : List α) (h : A ∉ xs) (zs : List Bool) :
    travel true (((inter A xs).reverse.map (· != A)) ++ zs) =
      2 * xs.length + travel true zs := by
  induction xs generalizing zs with
  | nil => simp [inter]
  | cons x rest ih =>
    have hx : x ≠ A := fun hh => h (by simp [hh])
    have hrest : A ∉ rest := fun hh => h (by simp [hh])
    simp only [inter, List.flatMap_cons, List.reverse_append, List.map_append, List.append_assoc]
    specialize ih hrest ([false,true] ++ zs)
    have hxb := bne_iff_ne.mpr hx
    simp [inter, hxb, travel, change, Nat.mul_succ] at ih ⊢
    omega

private theorem black_travel [DecidableEq α] (A : α) (xs : List α) (h : A ∉ xs) (zs : List Bool) :
    travel true (xs.map (· != A) ++ zs) = travel true zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ A := fun hh => h (by simp [hh])
    have hr : A ∉ xs := fun hh => h (by simp [hh])
    simpa [bne_iff_ne.mpr hx, travel, change] using ih hr

theorem sharp_family [DecidableEq α] (A : α) (e : Nat) (xs : List α) (h : A ∉ xs) :
    (startWord A e xs).Perm (targetWord A e xs) ∧
    Path (2*xs.length) (startWord A e xs) (targetWord A e xs) ∧
    (∀ k, Path k (startWord A e xs) (targetWord A e xs) → 2*xs.length ≤ k) := by
  have hp : (startWord A e xs).Perm (targetWord A e xs) := by
    simpa [startWord, targetWord, ← List.append_assoc, List.replicate_append_replicate] using
      (inter_perm A xs).symm.append_left (List.replicate (e+1) A)
  have hm (k) (hk : Path k (startWord A e xs) (targetWord A e xs)) : 2*xs.length ≤ k := by
    have hb := path_lower A hk
    have hw : potential A (startWord A e xs) = 1 := by
      simp only [potential, startWord, List.reverse_append, List.reverse_replicate, List.map_append,
        List.map_replicate, bne_self_eq_false]
      rw [black_travel A xs.reverse (by simpa using h), show e+1+xs.length = (e+xs.length)+1 by omega,
        white_run]
      rfl
    have ht : potential A (targetWord A e xs) = 2*xs.length+1 := by
      simp only [potential, targetWord, List.reverse_append, List.reverse_replicate, List.map_append,
        List.map_replicate, bne_self_eq_false]
      rw [inter_travel A xs h, white_run]
      rfl
    omega
  have hn : others A (startWord A e xs) = xs.length := by
    simp only [others, startWord, List.countP_append, List.countP_replicate, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact List.countP_eq_length.mpr fun a ha => bne_iff_ne.mpr fun h' => h (h' ▸ ha)
  obtain ⟨k, hle, hk⟩ := frequency_upper A hp
  rw [hn] at hle
  exact ⟨hp, (Nat.le_antisymm hle (hm k hk)) ▸ hk, hm⟩

/-- Paths in the graph with admissible flip lengths 2 through the deck length. -/
inductive LegalPath : Nat → List α → List α → Prop
  | nil (w) : LegalPath 0 w w
  | step (p q) {k v} : 2 ≤ p.length → LegalPath k (p.reverse ++ q) v →
      LegalPath (k+1) (p ++ q) v

theorem LegalPath.forget {k : Nat} {w v : List α} (h : LegalPath k w v) : Path k w v := by
  induction h with
  | nil => exact Path.nil _
  | step p q _ _ ih => exact Path.step p q ih

theorem Path.remove_idle {k : Nat} {w v : List α} (h : Path k w v) :
    ∃ j ≤ k, LegalPath j w v := by
  induction h with
  | nil => exact ⟨0,by omega,LegalPath.nil _⟩
  | step p q h ih =>
    obtain ⟨j,hj,hl⟩ := ih
    by_cases hp : 2 ≤ p.length
    · exact ⟨j+1,by omega,LegalPath.step p q hp hl⟩
    · have hrev : p.reverse = p := by
        cases p with
        | nil => rfl
        | cons a t =>
          cases t with
          | nil => rfl
          | cons b u => simp at hp
      exact ⟨j,by omega,by simpa only [hrev] using hl⟩

/-- Diameter on the rearrangements of a fixed multiset of cards, expressed
by a universal bound and a pair for which every path takes that many steps. -/
def HasDiameter (deck : List α) (d : Nat) : Prop :=
  (∀ u v, deck.Perm u → deck.Perm v → ∃ k, k ≤ d ∧ LegalPath k u v) ∧
    ∃ u v, deck.Perm u ∧ deck.Perm v ∧ ∀ k, LegalPath k u v → d ≤ k

private def flipLength (w : List α) (j : Nat) := (w.take j).reverse ++ w.drop j
private def playback (w : List α) : List Nat → List α
  | [] => w
  | j :: js => playback (flipLength w j) js

private theorem replay_path (w : List α) (js : List Nat) : Path js.length w (playback w js) := by
  induction js generalizing w with
  | nil => exact Path.nil _
  | cons j js ih =>
    have h := Path.step (w.take j) (w.drop j) (ih (flipLength w j))
    simpa only [List.take_append_drop, playback, List.length_cons] using h

private theorem replay_example (s t : String) (js : List Nat) (d : Nat)
    (h : playback s.toList js = t.toList) (hd : js.length = d) : Path d s.toList t.toList :=
  hd ▸ h ▸ replay_path s.toList js

/-- The three published paths, checked by replaying the actual prefix reversals. -/
theorem finite_paths :
    Path 13 "01212121212121".toList "01111111222222".toList ∧
    Path 14 "201010101010101".toList "000000011111112".toList ∧
    Path 15 "0121212121212121".toList "0111111112222222".toList := by
  exact ⟨replay_example _ _ [2,3,4,5,6,7,8,9,10,11,14,2,9] _ (by decide) rfl,
    replay_example _ _ [2,3,4,5,6,7,8,9,10,13,2,8,15,8] _ (by decide) rfl,
    replay_example _ _ [2,3,4,5,6,7,8,9,10,11,12,13,16,2,10] _ (by decide) rfl⟩

/-- For *every* fixed deck with a strict majority of color A, the diameter
of its permutation class is twice the number of cards of other colors. -/
theorem strict_majority_diameter [DecidableEq α] (A : α) (deck : List α)
    (hmaj : others A deck < deck.count A) : HasDiameter deck (2*others A deck) := by
  let xs := deck.filter (· != A)
  have hlen : xs.length = others A deck := by simp [xs, others, List.countP_eq_length_filter]
  let e := deck.count A - xs.length - 1
  have hcount : e+1+xs.length = deck.count A := by dsimp [e]; omega
  have hx : A ∉ xs := by simp [xs]
  have hs : deck.Perm (startWord A e xs) := by
    rw [startWord, hcount, ← List.filter_beq A]
    simpa only [xs, bne] using
      (List.filter_append_perm (· == A) deck).symm
  obtain ⟨hst,_,hsharp⟩ := sharp_family A e xs hx
  constructor
  · intro u v hu hv
    obtain ⟨k,hk,pk⟩ := frequency_upper A (hu.symm.trans hv)
    obtain ⟨j,hj,hl⟩ := pk.remove_idle
    exact ⟨j, Nat.le_trans hj (by simpa only [others, hu.countP_eq (· != A)] using hk), hl⟩
  · exact ⟨_,_,hs,hs.trans hst, fun k hk => by simpa only [hlen] using hsharp k hk.forget⟩

#print axioms strict_majority_diameter
#print axioms common_suffix
#print axioms finite_paths
end PrefixReversal
