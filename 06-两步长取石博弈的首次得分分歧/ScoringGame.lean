import Mathlib.Data.Nat.Basic

/-! Two-size scoring subtraction. A score pair lists the player to move first.
The two Boolean preferences are swapped at every recursive move. -/
namespace ScoringGame

abbrev Score := ℕ × ℕ

def take (s : ℕ) (z : Score) : Score := (s + z.2, z.1)

def choose (friendly : Bool) (A B : Score) : Score :=
  if A.1 < B.1 then B else if B.1 < A.1 then A
  else if friendly then (A.1, max A.2 B.2) else (A.1, min A.2 B.2)

def play (a b h : ℕ) (p o : Bool) : Score :=
  if _ha : 0 < a ∧ a ≤ h then
    let A := take a (play a b (h-a) o p)
    if _hb : 0 < b ∧ b ≤ h then choose p A (take b (play a b (h-b) o p))
    else A
  else (0,0)
termination_by h
decreasing_by all_goals omega

private theorem choose_common (p : Bool) (i j k : ℕ) :
    choose p (i,k) (j,k) = (max i j,k) := by
  unfold choose
  split_ifs <;> simp_all <;> omega

/-- Maximum attainable bonus in the even block. Subtraction is truncated at 0. -/
def bonus (a d : ℕ) : ℕ → ℕ → ℕ
  | 0, r => if a ≤ r then a else 0
  | q+1, r => if a ≤ r then a else bonus a d q (r+d) - d

private theorem bonus_top (a d q r : ℕ) (h : a ≤ r) : bonus a d q r = a := by
  cases q <;> simp [bonus,h]

private theorem bonus_le (a d q r : ℕ) : bonus a d q r ≤ r := by
  induction q generalizing r with
  | zero => simp only [bonus]; split <;> omega
  | succ q ih =>
    have := ih (r+d)
    simp only [bonus]; split <;> omega

private theorem bonus_mono (a d q r : ℕ) : bonus a d q r ≤ bonus a d (q+1) r := by
  induction q generalizing r with
  | zero => simp only [bonus]; split <;> omega
  | succ q ih =>
    have h := Nat.sub_le_sub_right (ih (r+d)) d
    change (if a ≤ r then a else bonus a d q (r+d)-d) ≤
      (if a ≤ r then a else bonus a d (q+1) (r+d)-d)
    split <;> omega

private theorem bonus_term (a d q r : ℕ) (h : 0 < bonus a d q r) :
    ∃ j ≤ q, a = bonus a d q r + j*d := by
  induction q generalizing r with
  | zero =>
    by_cases ha : a ≤ r
    · exact ⟨0,by simp,by simp [bonus,ha]⟩
    · simp [bonus,ha] at h
  | succ q ih =>
    by_cases ha : a ≤ r
    · exact ⟨0, by omega, by simp [bonus,ha]⟩
    · simp [bonus,ha] at h ⊢
      obtain ⟨j,hj,he⟩ := ih (r+d) (by omega)
      exact ⟨j+1, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩

private theorem bonus_exact (r d q : ℕ) (hd : 0 < d) :
    bonus (r+q*d) d q r = r := by
  induction q generalizing r with
  | zero => simp [bonus]
  | succ q ih =>
    have ha : r < r + (q+1)*d := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hr : r + (q+1)*d = (r+d) + q*d := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [bonus, ite_eq_right (by omega), hr, ih]
    omega

private theorem small_bonus {a d n t q x : ℕ} (ha : a = n*d+t) (ht : t < d)
    (hx : x < d) (h : 0 < bonus a d q x) :
    n ≤ q ∧ bonus a d q x = t := by
  obtain ⟨j,hj,he⟩ := bonus_term a d q x h
  have hbound := bonus_le a d q x
  have unm : j = n := by
    rcases lt_trichotomy j n with hlt | heq | hgt
    · have hmul := Nat.mul_le_mul_right d (show j+1 ≤ n by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact heq
    · have hmul := Nat.mul_le_mul_right d (show n+1 ≤ j by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  subst j
  omega

private def heap (b q r : ℕ) (odd : Bool) : ℕ := 2*(q*b) + (if odd then b else 0) + r
private def prediction (a b d q r : ℕ) (odd : Bool) : Score :=
  if odd then (q*b+b, q*b+bonus a d q r) else (q*b+bonus a d q r, q*b)

private theorem before_model (a b d n t : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hab : b = a+d) (hda : d ≤ a) (ha' : a = n*d+t) (ht : t < d)
    (h : ℕ) : ∀ q r odd p o, r < b → h = heap b q r odd →
    (t=0 ∨ h < 2*(n*b)+a+t) → play a b h p o = prediction a b d q r odd := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro q r odd p o hr hh before
    have hb : 0 < b := by omega
    have child (s : ℕ) (hs : 0 < s) (hs' : s ≤ h) (q' r' : ℕ) (e' : Bool)
        (hr' : r' < b) (he : h-s = heap b q' r' e') :
        play a b (h-s) o p = prediction a b d q' r' e' :=
      ih (h-s) (by omega) q' r' e' o p hr' he (by omega)
    cases odd with
    | true =>
      simp only [heap, ↓reduceIte] at hh
      have ba : a ≤ h := by omega
      have bb : b ≤ h := by omega
      have cb := child b hb bb q r false hr (by simp [heap]; omega)
      rw [play, dite_eq_left ⟨ha,ba⟩, dite_eq_left ⟨hb,bb⟩, cb]
      by_cases ra : r < a
      · have ca := child a ha ba q (r+d) false (by omega) (by simp [heap]; omega)
        rw [ca]
        simp only [take, prediction, Bool.false_eq_true, ↓reduceIte, choose]
        split_ifs <;> simp_all
        omega
      · have ca := child a ha ba q (r-a) true (by omega) (by simp [heap]; omega)
        rw [ca]
        have hl := bonus_le a d q (r-a)
        simp only [take, prediction, Bool.false_eq_true, ↓reduceIte, choose]
        split_ifs <;> simp_all <;> omega
    | false =>
      simp only [heap, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hh
      cases q with
      | zero =>
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at hh
        subst h
        by_cases ra : a ≤ r
        · have hh' : ¬ (0 < a ∧ a ≤ r-a) := by omega
          rw [play, dite_eq_left ⟨ha,ra⟩, dite_eq_right (by omega), play, dite_eq_right hh']
          simp [take,prediction,bonus,ra]
        · rw [play, dite_eq_right (by omega)]
          simp [prediction,bonus,ra]
      | succ q =>
        rw [Nat.succ_mul q b] at hh
        have ba : a ≤ h := by omega
        have bb : b ≤ h := by omega
        have cb := child b hb bb q r true hr (by simp [heap]; omega)
        rw [play, dite_eq_left ⟨ha,ba⟩, dite_eq_left ⟨hb,bb⟩, cb]
        by_cases ra : r < a
        · have ca := child a ha ba q (r+d) true (by omega) (by simp [heap]; omega)
          rw [ca]
          have hm := bonus_mono a d q r
          simp only [bonus, ite_eq_right (show ¬ a ≤ r by omega)] at hm
          simp only [prediction, Bool.false_eq_true, ↓reduceIte, take, Nat.succ_mul]
          rw [choose_common, bonus, ite_eq_right (by omega)]
          congr 1
          omega
        · have ca := child a ha ba (q+1) (r-a) false (by omega)
            (by simp [heap, Nat.succ_mul q b]; omega)
          have ht0 : bonus a d (q+1) (r-a) = 0 := by
            by_contra hn
            obtain ⟨hqn,hv⟩ := small_bonus ha' ht (show r-a < d by omega) (by omega : 0 < bonus a d (q+1) (r-a))
            have hmul := Nat.mul_le_mul_right b hqn
            rw [Nat.succ_mul q b] at hmul
            have hrb := bonus_le a d (q+1) (r-a)
            omega
          rw [ca]
          simp only [prediction, Bool.false_eq_true, ↓reduceIte, take, bonus_top a d q r (by omega),
            bonus_top a d (q+1) r (by omega), ht0, Nat.succ_mul, Nat.add_zero]
          rw [show a + (q*b+b) = b+(q*b+a) by omega, choose_common]
          simp [Nat.add_comm, Nat.add_left_comm]

private theorem block_exists (b h : ℕ) (hb : 0 < b) :
    ∃ q r odd, r < b ∧ h = heap b q r odd := by
  let k := h / b
  let r := h % b
  have hrep : k*b+r = h := by simpa [k,r,Nat.mul_comm] using Nat.div_add_mod h b
  have hsmall : r < b := Nat.mod_lt _ hb
  have he : (k/2*2 + k%2)*b + r = h := by
    simpa [Nat.div_add_mod', k] using hrep
  rw [Nat.add_mul, Nat.mul_right_comm (k/2) 2 b, Nat.mul_comm (k/2*b) 2] at he
  by_cases even : k%2 = 0
  · exact ⟨k/2,r,false,hsmall,by simpa [heap,even] using he.symm⟩
  · exact ⟨k/2,r,true,hsmall,by simpa [heap, show k%2=1 by omega] using he.symm⟩

private theorem at_boundary (a b d n t : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hab : b = a+d) (hda : d ≤ a) (ha' : a = n*d+t) (ht : t < d) (hpos : 0 < t)
    (p o : Bool) : play a b (2*(n*b)+a+t) p o =
      (n*b+a, if p then n*b+t else n*b) := by
  have hn : 0 < n := by
    by_contra hc
    have : n=0 := by omega
    simp [this] at ha'
    omega
  have hq : (n-1)*b+b = n*b := by
    rw [← Nat.succ_mul, show (n-1).succ=n by omega]
  let H := 2*(n*b)+a+t
  have hH : H = 2*(n*b)+a+t := rfl
  change play a b H p o = _
  have bpos : 0 < b := by omega
  have ba : a ≤ H := by omega
  have bb : b ≤ H := by omega
  have ca := before_model a b d n t ha hd hab hda ha' ht (H-a) n t false o p
    (by omega) (by simp [heap]; omega) (by omega)
  have cb := before_model a b d n t ha hd hab hda ha' ht (H-b) (n-1) (a+t) true o p
    (by omega) (by simp [heap]; omega) (by omega)
  have hbonus : bonus a d n t = t := by
    rw [show a=t+n*d by omega, bonus_exact _ _ _ hd]
  rw [play, dite_eq_left ⟨ha,ba⟩, dite_eq_left ⟨bpos,bb⟩, ca, cb]
  simp only [prediction, Bool.false_eq_true, ↓reduceIte, hbonus,
    bonus_top a d (n-1) (a+t) (by omega), take]
  rw [show b + ((n-1)*b+a) = a+n*b by omega, hq]
  cases p <;> simp [choose] <;> omega

/-- The first possible divergence heap. -/
def cutoff (a b : ℕ) := 2*((a/(b-a))*b) + a + a%(b-a)

/-- All four tie-breaking combinations agree at every heap in the divisible
case, and below the cutoff in the nondivisible case. At the cutoff the first
player's tie preference changes the second player's score by the remainder. -/
theorem classification (a b : ℕ) (ha : 0 < a) (hb : a < b) (hle : b ≤ 2*a) :
    (∀ h, a%(b-a) = 0 ∨ h < cutoff a b → ∀ p o p' o',
      play a b h p o = play a b h p' o') ∧
    (0 < a%(b-a) → ∀ p o, play a b (cutoff a b) p o =
      ((a/(b-a))*b+a, if p then (a/(b-a))*b+a%(b-a) else (a/(b-a))*b)) := by
  let d := b-a
  let n := a/d
  let t := a%d
  have hd : 0 < d := by dsimp [d]; omega
  have hab : b=a+d := by dsimp [d]; omega
  have hda : d ≤ a := by omega
  have ha' : a = n*d+t := by simpa [n,t,Nat.mul_comm] using (Nat.div_add_mod a d).symm
  have ht : t < d := Nat.mod_lt _ hd
  constructor
  · intro h hcond p o p' o'
    obtain ⟨q,r,e,hr,hh⟩ := block_exists b h (by omega)
    have F := before_model a b d n t ha hd hab hda ha' ht h q r e
    exact (F p o hr hh hcond).trans (F p' o' hr hh hcond).symm
  · exact at_boundary a b d n t ha hd hab hda ha' ht

/-- An explicit least-discrepancy statement for all-friendly vs all-hostile play. -/
theorem first_disagreement (a b : ℕ) (ha : 0 < a) (hb : a < b) (hle : b ≤ 2*a)
    (ht : 0 < a%(b-a)) :
    (∀ h < cutoff a b, play a b h true true = play a b h false false) ∧
    play a b (cutoff a b) true true ≠ play a b (cutoff a b) false false := by
  obtain ⟨lower,boundary⟩ := classification a b ha hb hle
  refine ⟨fun h hh => lower h (Or.inr hh) _ _ _ _, ?_⟩
  rw [boundary ht, boundary ht]
  intro hz
  have he := congrArg Prod.snd hz
  simp at he
  omega

#print axioms classification
#print axioms first_disagreement
end ScoringGame
