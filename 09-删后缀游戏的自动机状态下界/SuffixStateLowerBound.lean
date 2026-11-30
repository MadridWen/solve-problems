import Mathlib.Data.Fintype.BigOperators

/-! Binary suffix deletion. The length-i input consists of positions 1,...,i
of a Boolean tape. A legal move deletes exactly n bits, the last bit must be
zero, and at most one bit in the block may be one. This describes the n rules
in the written proof without enumerating words. -/

namespace SuffixGame

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

def Legal (n : ℕ) (w : ℕ → Bool) (i : ℕ) : Prop :=
  n ≤ i ∧ w i = false ∧ ∀ a b : ℕ, i-n < a → a ≤ i → i-n < b → b ≤ i →
    w a = true → w b = true → a = b

/-- Rule index n-1 names the all-zero block. Every other index names the
block with its only one at that nonfinal position. -/
def rule {n : ℕ} (r j : Fin n) : Bool := decide (r = j ∧ j.val + 1 < n)

theorem rule_injective (n : ℕ) : Function.Injective (rule (n := n)) := by
  intro r s eq
  by_contra h
  by_cases hr : r.val+1 < n
  · have he := congrFun eq r
    simp [rule, hr, Ne.symm h] at he
  · have hs : s.val+1 < n := by
      by_contra hl
      exact h (Fin.ext (by omega))
    have he := congrFun eq s
    simp [rule,hs,h] at he

/-- Exactly n distinct rules, and each has length n by its domain Fin n. -/
theorem rule_count (n : ℕ) :
    (Finset.univ.image (rule (n := n))).card = n := by
  rw [Finset.card_image_of_injective _ (rule_injective n)]
  simp

/-- The legal block test is exactly membership in this rule family. -/
theorem legal_iff_rule {n : ℕ} (hn : 0 < n) (w : ℕ → Bool) (i : ℕ) :
    Legal n w i ↔ n ≤ i ∧ ∃ r : Fin n, ∀ j : Fin n,
      w (i-n+1+j.val) = rule r j := by
  let last : Fin n := ⟨n-1, by omega⟩
  have lastval : last.val = n-1 := rfl
  constructor
  · rintro ⟨hi, hzero, hunique⟩
    refine ⟨hi,?_⟩
    by_cases h1 : ∃ r : Fin n, w (i-n+1+r.val) = true
    · obtain ⟨r,hr⟩ := h1
      refine ⟨r,?_⟩
      have hr' : r.val+1 < n := by
        by_contra hx
        rw [show i-n+1+r.val=i by omega, hzero] at hr
        cases hr
      intro j
      by_cases he : r = j
      · subst j; simp [rule,hr,hr']
      · have hj : w (i-n+1+j.val) = false := by
          apply Bool.eq_false_iff.mpr
          intro h'
          have H := hunique _ _ (by omega) (by omega) (by omega) (by omega) hr h'
          exact he (Fin.ext (by omega))
        simp [rule,hj,he]
    · refine ⟨last,?_⟩
      intro j
      have hh : w (i-n+1+j.val) = false := Bool.eq_false_iff.mpr (fun h => h1 ⟨j,h⟩)
      have hz : ¬ (last=j ∧ j.val+1<n) := by rintro ⟨rfl,h⟩; omega
      simp [rule,hh,hz]
  · rintro ⟨hi,r,hr⟩
    have hlast := hr last
    have hz : ¬ last.val+1<n := by omega
    rw [show i-n+1+last.val=i by omega] at hlast
    refine ⟨hi, by simpa [rule,hz] using hlast, ?_⟩
    intro a b ha ha' hb hb' hwa hwb
    let j : Fin n := ⟨a-(i-n+1), by omega⟩
    let k : Fin n := ⟨b-(i-n+1), by omega⟩
    have ja : i-n+1+j.val = a := by dsimp [j]; omega
    have kb : i-n+1+k.val = b := by dsimp [k]; omega
    have hA := hr j
    have hB := hr k
    rw [ja,hwa] at hA
    rw [kb,hwb] at hB
    have e1 : r=j := (of_decide_eq_true hA.symm).1
    have e2 : r=k := (of_decide_eq_true hB.symm).1
    rw [← e1] at ja
    rw [← e2] at kb
    omega

noncomputable def wins (n : ℕ) (hn : 0 < n) (w : ℕ → Bool) (i : ℕ) : Bool :=
  if _h : Legal n w i then !wins n hn w (i-n) else false
termination_by i
decreasing_by
  have hi : n ≤ i := _h.1
  omega

def Sparse (n : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ a b, a < b → w a = true → w b = true → a+n ≤ b

private theorem sparse_rule {n i : ℕ} {w : ℕ → Bool} (hs : Sparse n w) :
    Legal n w i ↔ n ≤ i ∧ w i = false := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩, ?_⟩
  rintro ⟨hi, h0⟩
  refine ⟨hi,h0,?_⟩
  intro a b ha ha' hb hb' hwa hwb
  rcases lt_trichotomy a b with h | h | h
  · have := hs a b h hwa hwb; omega
  · exact h
  · have := hs b a h hwb hwa; omega

private def mark (n r : ℕ) := (2*r+1)*n+r

noncomputable def tape {n : ℕ} (x : Fin n → Bool) (p : ℕ) : Bool :=
  decide (∃ r : Fin n, p = mark n r ∧ x r = true)

private theorem mark_gap (n : ℕ) {i j : ℕ} (h : i < j) :
    mark n i + n ≤ mark n j := by
  have t := Nat.mul_le_mul_right n (show 2*i+2 ≤ 2*j+1 by omega)
  rw [show 2*i+2 = (2*i+1)+1 by omega, Nat.add_mul, Nat.one_mul] at t
  unfold mark
  omega

private theorem tape_sparse {n : ℕ} (x : Fin n → Bool) : Sparse n (tape x) := by
  intro a b hab ha hb
  obtain ⟨i,rfl,_⟩ := of_decide_eq_true ha
  obtain ⟨j,rfl,_⟩ := of_decide_eq_true hb
  by_cases h : (i:ℕ) < j
  · exact mark_gap n h
  · rcases lt_or_eq_of_le (show (j:ℕ) ≤ i by omega) with hj | hj
    · have := mark_gap n hj; omega
    · simp [hj] at hab

private theorem tape_at {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (r : Fin n) (k : ℕ) :
    tape x (k*n+r) = (if k = 2*(r:ℕ)+1 then x r else false) := by
  have unique {i : Fin n} (he : k*n+r = mark n i) : r = i := by
    have := congrArg (· % n) he
    apply Fin.ext
    simpa [mark, Nat.add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt i.isLt] using this
  apply Bool.eq_iff_iff.mpr
  simp only [tape, decide_eq_true_eq]
  constructor
  · rintro ⟨i, he, hx⟩
    obtain rfl := unique he
    have hk : k = 2*(r:ℕ)+1 :=
      Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel he)
    simp [hk,hx]
  · by_cases hk : k = 2*(r:ℕ)+1
    · intro hx
      exact ⟨r,by simp [mark,hk],by simpa [hk] using hx⟩
    · simp [hk]

private theorem win_step {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (r : Fin n) (k : ℕ) :
    wins n hn (tape x) ((k+1)*n+r) =
      (if k+1 = 2*(r:ℕ)+1 ∧ x r = true then false else !wins n hn (tape x) (k*n+r)) := by
  have ha : n ≤ (k+1)*n+r := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hb : (k+1)*n+r-n = k*n+r := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [wins, sparse_rule (tape_sparse x), and_iff_right ha, hb, tape_at hn]
  by_cases hk : k+1 = 2*(r:ℕ)+1
  · cases hx : x r <;> simp_all
  · simp_all

private theorem win_even {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (r : Fin n) (k : ℕ) :
    wins n hn (tape x) ((2*k)*n+r) = (if (r:ℕ) < k then x r else false) := by
  induction k with
  | zero =>
    rw [wins, sparse_rule (tape_sparse x)]
    simp [Nat.not_le_of_gt r.isLt]
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, win_step, win_step, ih]
    by_cases he : k = (r:ℕ) <;> by_cases hl : (r:ℕ) < k <;>
      cases hx : x r <;> split_ifs <;> simp_all <;> omega

/-- The length-2*n*n witness indexed by x reveals bit r after r further zeros. -/
theorem readout {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (r : Fin n) :
    wins n hn (tape x) ((2*n)*n+r) = x r := by
  rw [win_even, ite_eq_left r.isLt]

theorem zero_tail {n i : ℕ} (x : Fin n → Bool) (hi : (2*n)*n ≤ i) :
    tape x i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,rfl,_⟩ := of_decide_eq_true h
  have ha := Nat.mul_le_mul_right n (show 2*(r:ℕ)+1+1 ≤ 2*n by omega)
  rw [Nat.add_mul, Nat.one_mul] at ha
  unfold mark at hi
  have := r.isLt
  omega

/-- State after the first i symbols, using the same one-based indexing as wins. -/
def run {Q : Type*} (next : Q → Bool → Q) (start : Q) (w : ℕ → Bool) : ℕ → Q
  | 0 => start
  | i+1 => next (run next start w i) (w (i+1))

/-- Every finite deterministic recognizer of this game's winning words has at
least 2^n states, for every positive n. -/
theorem states_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (next : Q → Bool → Q) (start : Q) (accept : Q → Bool)
    (correct : ∀ w i, accept (run next start w i) = wins n hn w i) :
    2^n ≤ Fintype.card Q := by
  let T := (2*n)*n
  let enc (x : Fin n → Bool) := run next start (tape x) T
  have inj : Function.Injective enc := by
    intro x y h
    have hs (k : ℕ) : run next start (tape x) (T+k) = run next start (tape y) (T+k) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        change next (run next start (tape x) (T+k)) (tape x (T+k+1)) =
          next (run next start (tape y) (T+k)) (tape y (T+k+1))
        rw [ih]
        rw [zero_tail x (show T ≤ T+k+1 by omega), zero_tail y (show T ≤ T+k+1 by omega)]
    funext r
    have he := congrArg accept (hs r)
    simpa only [T, correct, readout hn] using he
  simpa using Fintype.card_le_of_injective enc inj

/-- A concrete diagonal bound, avoiding any asymptotic library assumptions. -/
private theorem exceeds_monomial (C k : ℕ) : ∃ n : ℕ, 0 < n ∧ C*n^k < 2^n := by
  let s := 2*k+C+1
  have hs : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have hsq := Nat.mul_le_mul hs hs
  have hterm : s*(2*k) ≤ s*s := Nat.mul_le_mul_left s (by dsimp [s]; omega)
  have hC : C ≤ s := by dsimp [s]; omega
  have he : C+(s+s)*k < 2^(s+s) := by
    rw [Nat.pow_add, Nat.add_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
    rw [show s*(2*k) = s*k+s*k by rw [Nat.mul_left_comm, Nat.two_mul]] at hterm
    omega
  use 2^(s+s), Nat.two_pow_pos _
  calc
    C * (2^(s+s))^k ≤ 2^C * (2^(s+s))^k :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(C+(s+s)*k) := by rw [Nat.pow_add 2 C ((s+s)*k), Nat.pow_mul]
    _ < 2^(2^(s+s)) := Nat.pow_lt_pow_right (by decide) he

/-- No bound C times the k-th power even of the total rule length n² can hold
for all n. The same witness disproves a bound in the maximum rule length n. -/
theorem no_polynomial_state_bound (C k : ℕ) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∀ {Q : Type} [Fintype Q] (next : Q → Bool → Q)
      (start : Q) (accept : Q → Bool),
      (∀ w i, accept (run next start w i) = wins n hn w i) →
      C*n^k < Fintype.card Q ∧ C*(n^2)^k < Fintype.card Q := by
  obtain ⟨n,hn,h⟩ := exceeds_monomial C (2*k)
  refine ⟨n,hn,?_⟩
  intro Q inst next start accept hc
  have h' := Nat.lt_of_lt_of_le h (states_lower_bound hn next start accept hc)
  rw [Nat.pow_mul] at h'
  have hs : n ≤ n^2 := by
    rw [Nat.pow_two]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hn
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs k)) h', h'⟩

#print axioms rule_count
#print axioms legal_iff_rule
#print axioms states_lower_bound
#print axioms no_polynomial_state_bound
end SuffixGame
