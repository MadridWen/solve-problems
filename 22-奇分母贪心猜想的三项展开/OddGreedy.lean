import Std

/-! The first odd denominator, the unreduced remainder, and the fixed-horizon
period of the odd greedy Egyptian-fraction algorithm. Lean 4.19.0, core/Std. -/

namespace OddGreedy

/-- Divide the denominator into blocks of length 2u. The two choices in a
block are the next odd denominator in its lower and upper halves. -/
def firstDen (u b : Nat) : Nat :=
  2 * (b / (2 * u)) + if b % (2 * u) ≤ u then 1 else 3

/-- Numerator of u/b − 1/(firstDen u b), before cancellation. -/
def remainderNum (u b : Nat) : Nat :=
  let t := b % (2 * u)
  if t ≤ u then u - t else 3 * u - t

theorem firstDen_odd (u b : Nat) : firstDen u b % 2 = 1 := by
  unfold firstDen
  split <;> omega

theorem remainder_bound {u : Nat} (hu : 0 < u) (b : Nat) :
    remainderNum u b < 2 * u := by
  have h := Nat.mod_lt b (show 0 < 2 * u by omega)
  unfold remainderNum
  dsimp only
  split <;> omega

/-- Clearing denominators in u/b − 1/x = r/(b*x) gives this identity. -/
theorem step_identity {u : Nat} (hu : 0 < u) (b : Nat) :
    u * firstDen u b = b + remainderNum u b := by
  have h := Nat.div_add_mod b (2 * u)
  have heq : 2 * u * (b / (2 * u)) = u * (2 * (b / (2 * u))) := by ac_rfl
  rw [heq] at h
  unfold firstDen remainderNum
  dsimp only
  split
  · simp only [Nat.mul_add, Nat.mul_one]
    omega
  · simp only [Nat.mul_add]
    have hmod : b % (2 * u) ≤ 3 * u := by
      have := Nat.mod_lt b (show 0 < 2 * u by omega)
      omega
    omega

/-- The chosen x is admissible and no smaller positive odd y is admissible. -/
theorem firstDen_spec {u : Nat} (hu : 0 < u) (b : Nat) :
    firstDen u b % 2 = 1 ∧ b ≤ u * firstDen u b ∧
      ∀ y : Nat, y % 2 = 1 → b ≤ u * y → firstDen u b ≤ y := by
  have hid := step_identity hu b
  have hodd := firstDen_odd u b
  refine ⟨hodd, by omega, ?_⟩
  intro y hy hby
  apply Decidable.byContradiction
  intro h
  have hgap : y + 2 ≤ firstDen u b := by omega
  have hmul := Nat.mul_le_mul_left u hgap
  rw [Nat.mul_add] at hmul
  have hsmall := remainder_bound hu b
  omega

/-- A bounded run returns the exact step (starting at 1) or none. -/
def stopWithin : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k+1, u, b =>
      let r := remainderNum u b
      if r = 0 then some 1
      else (stopWithin k r (b * firstDen u b)).map Nat.succ

/-- With odd denominator, a positive remainder terminates in one step
exactly when it represents an odd unit fraction. -/
theorem zero_iff_dvd {u b : Nat} (hu : 0 < u) (hb : b % 2 = 1) :
    remainderNum u b = 0 ↔ u ∣ b := by
  have hid := step_identity hu b
  constructor
  · intro h
    exact ⟨firstDen u b, by omega⟩
  · rintro ⟨q, hq⟩
    have hodd : q % 2 = 1 := by
      rw [hq, Nat.mul_mod] at hb
      have hm := Nat.mod_lt q (by decide : 0 < 2)
      by_cases hz : q % 2 = 0
      · simp [hz] at hb
      · omega
    have hle := (firstDen_spec hu b).2.2 q hodd (Nat.le_of_eq hq)
    have hmul := Nat.mul_le_mul_left u hle
    omega

private theorem product_odd {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    (u*v) % 2 = 1 := by rw [Nat.mul_mod, hu, hv]

/-- Complete bridge from three actual greedy choices to the square-divisor
test, after verifying that neither of the first two remainders vanishes. -/
theorem three_steps_iff {a b : Nat} (hb : b % 2 = 1)
    {x r B y s : Nat} (hx : x = firstDen a b) (hr : r = remainderNum a b)
    (hB : B = b*x) (hy : y = firstDen r B) (hs : s = remainderNum r B)
    (hrpos : 0 < r) (hspos : 0 < s) :
    stopWithin 3 a b = some 3 ↔ s ∣ r*y*y := by
  have hlast := zero_iff_dvd hspos
    (product_odd (hB ▸ product_odd hb (hx ▸ firstDen_odd a b))
      (hy ▸ firstDen_odd r B))
  have hnext : r*y = B+s := by simpa [hy, hs] using step_identity hrpos B
  have hdvd : s ∣ B*y ↔ s ∣ r*y*y := by
    rw [hnext, Nat.add_mul]
    exact Nat.dvd_add_iff_left (Nat.dvd_mul_right s y)
  rw [← hdvd, ← hlast]
  simp only [stopWithin, ← hx, ← hr, ← hB, ← hy, ← hs,
    if_neg (Nat.ne_of_gt hrpos), if_neg (Nat.ne_of_gt hspos)]
  split <;> simp_all

private theorem reduced_parameters {a b : Nat} (ha : 1 < a) (haodd : a % 2 = 1)
    (hb : b % 2 = 1) (hcop : Nat.gcd a b = 1) :
    let r := remainderNum a b
    let s := remainderNum r (b * firstDen a b)
    0 < r ∧ s % 2 = 1 := by
  dsimp only
  have hrpos : 0 < remainderNum a b := by
    have hnot : ¬ a ∣ b := by
      intro h
      have := Nat.gcd_eq_left h
      omega
    exact Nat.pos_of_ne_zero (fun h => hnot ((zero_iff_dvd (by omega) hb).mp h))
  refine ⟨hrpos, ?_⟩
  have hfirst := congrArg (· % 2) (step_identity (show 0 < a by omega) b)
  change a * firstDen a b % 2 = (b + remainderNum a b) % 2 at hfirst
  rw [Nat.mul_mod, haodd, firstDen_odd, Nat.add_mod, hb] at hfirst
  have hr : remainderNum a b % 2 = 0 := by omega
  have hB := product_odd hb (firstDen_odd a b)
  have hsecond := congrArg (· % 2) (step_identity hrpos (b * firstDen a b))
  change (remainderNum a b * _) % 2 = (b * firstDen a b + _) % 2 at hsecond
  rw [Nat.mul_mod, hr, Nat.zero_mul, Nat.add_mod, hB] at hsecond
  omega

/-- In the domain of the three-term theorem neither early remainder can
vanish. Thus the exact divisor test needs only the input hypotheses. -/
theorem reduced_three_steps {a b : Nat} (ha : 1 < a) (haodd : a % 2 = 1)
    (hb : b % 2 = 1) (hcop : Nat.gcd a b = 1) :
    let x := firstDen a b
    let r := remainderNum a b
    let B := b*x
    let y := firstDen r B
    let s := remainderNum r B
    stopWithin 3 a b = some 3 ↔ s ∣ r*y*y := by
  obtain ⟨hrpos,hsodd⟩ := reduced_parameters ha haodd hb hcop
  exact three_steps_iff hb rfl rfl rfl rfl rfl hrpos (by omega)

/-- An odd multiple y of an odd h equals h modulo 2h. -/
private theorem odd_multiple {h y : Nat} (hh : h % 2 = 1) (hy : y % 2 = 1) :
    h ∣ y ↔ y % (h*2) = h := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [Nat.mul_mod, hh] at hy
    simp at hy
    rw [Nat.mul_mod_mul_left, hy, Nat.mul_one]
  · intro hm
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mul_right_mod y h 2, hm, Nat.mod_self]


/-- The common divisor of two solutions is itself a solution. This follows
from gcd(r*x²,r*y²)=r*gcd(x,y)². -/
private theorem square_gcd_closed {r s x y : Nat}
    (hx : s ∣ r*x^2) (hy : s ∣ r*y^2) : s ∣ r*(Nat.gcd x y)^2 := by
  have h := Nat.dvd_gcd hx hy
  rwa [Nat.gcd_mul_left, Nat.pow_gcd_pow] at h

/-- Accumulate the gcd of s and all solutions up through the given bound. -/
private def gcdThrough (r s : Nat) : Nat → Nat
  | 0 => s
  | k+1 =>
      if s ∣ r*(k+1)^2 then Nat.gcd (gcdThrough r s k) (k+1)
      else gcdThrough r s k

private theorem gcdThrough_spec (r s k : Nat) :
    let h := gcdThrough r s k
    (s ∣ r*h^2) ∧ (h ∣ s) ∧ (∀ t, t ≤ k → s ∣ r*t^2 → h ∣ t) := by
  have hs : s ∣ r*s^2 := ⟨r*s, by simp [Nat.pow_two, Nat.mul_left_comm]⟩
  induction k with
  | zero =>
    exact ⟨hs, Nat.dvd_refl _, fun t ht _ => by
      have : t=0 := by omega
      simp [this]⟩
  | succ k ih =>
    obtain ⟨hgood, hds, hle⟩ := ih
    dsimp only
    by_cases hn : s ∣ r*(k+1)^2
    · rw [gcdThrough, if_pos hn]
      refine ⟨square_gcd_closed hgood hn, Nat.dvd_trans (Nat.gcd_dvd_left _ _) hds, ?_⟩
      intro t ht hgoodt
      by_cases eq : t = k+1
      · rw [eq]; exact Nat.gcd_dvd_right _ _
      · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (hle t (by omega) hgoodt)
    · rw [gcdThrough, if_neg hn]
      refine ⟨hgood, hds, ?_⟩
      intro t ht hgoodt
      have hne : t ≠ k+1 := fun e => hn (e ▸ hgoodt)
      exact hle t (by omega) hgoodt

/-- An executable generator. For positive s, all eligible residues are
covered by testing only through s, since gcd(t,s) is eligible when t is. -/
def squareGenerator (r s : Nat) : Nat :=
  if s = 0 then (if r = 0 then 1 else 0) else gcdThrough r s s

theorem squareGenerator_spec (r s t : Nat) :
    s ∣ r*t*t ↔ squareGenerator r s ∣ t := by
  by_cases hz : s=0
  · subst s
    by_cases hr : r=0 <;> simp [squareGenerator, hr, Nat.mul_eq_zero]
  · have hpos := Nat.pos_of_ne_zero hz
    rw [squareGenerator, if_neg hz, Nat.mul_assoc, ← Nat.pow_two]
    obtain ⟨hg, _, hle⟩ := gcdThrough_spec r s s
    constructor
    · intro ht
      have hs : s ∣ r*s^2 := ⟨r*s, by simp [Nat.pow_two, Nat.mul_left_comm]⟩
      exact Nat.dvd_trans
        (hle _ (Nat.gcd_le_left t hpos) (square_gcd_closed hs ht)) (Nat.gcd_dvd_right s t)
    · rintro ⟨z,rfl⟩
      rw [Nat.mul_pow, ← Nat.mul_assoc]
      exact Nat.dvd_mul_right_of_dvd hg _

theorem squareGenerator_odd {r s : Nat} (hs : s % 2 = 1) :
    squareGenerator r s % 2 = 1 := by
  have hz : s ≠ 0 := by omega
  obtain ⟨_, hdiv, _⟩ := gcdThrough_spec r s s
  obtain ⟨k,hk⟩ := hdiv
  rw [squareGenerator, if_neg hz]
  rw [hk, Nat.mul_mod] at hs
  by_cases he : gcdThrough r s s % 2 = 0
  · simp [he] at hs
  · omega

/-- The full quadratic test in the note, parameterized by the divisor h
characterized by its square-divisibility property. The prime-factor recipe
for this h is proved in the written argument. -/
theorem three_steps_quadratic {a b : Nat} (ha : 0 < a) (hb : b % 2 = 1)
    {x r B y s h : Nat} (hx : x = firstDen a b) (hr : r = remainderNum a b)
    (hB : B = b*x) (hy : y = firstDen r B) (hs : s = remainderNum r B)
    (hrpos : 0 < r) (hspos : 0 < s) (hodd : h % 2 = 1)
    (hdiv : ∀ t, s ∣ r*t*t ↔ h ∣ t) :
    stopWithin 3 a b = some 3 ↔
      ((a*x*x - r*x) + s) % (r*(h*2)) = r*h := by
  have hxid : a*x = b+r := by simpa [hx, hr] using step_identity ha b
  have hyid : r*y = B+s := by simpa [hy, hs] using step_identity hrpos B
  have hpoly : a*x*x - r*x = B := by rw [hxid, Nat.add_mul, Nat.add_sub_cancel, hB]
  rw [three_steps_iff hb hx hr hB hy hs hrpos hspos, hdiv,
      odd_multiple hodd (hy ▸ firstDen_odd r B), hpoly, ← hyid, Nat.mul_mod_mul_left]
  exact ⟨congrArg (r * ·), Nat.eq_of_mul_eq_mul_left hrpos⟩

/-- Full quadratic test on the input domain, using a computed generator
and with no parameter hypotheses besides oddness, coprimality and a>1. -/
theorem reduced_quadratic_test {a b : Nat} (ha : 1 < a) (haodd : a % 2 = 1)
    (hb : b % 2 = 1) (hcop : Nat.gcd a b = 1) :
    let x := firstDen a b
    let r := remainderNum a b
    let s := remainderNum r (b*x)
    let h := squareGenerator r s
    stopWithin 3 a b = some 3 ↔
      ((a*x*x - r*x) + s) % (r*(h*2)) = r*h := by
  obtain ⟨hrpos,hsodd⟩ := reduced_parameters ha haodd hb hcop
  exact three_steps_quadratic (by omega) hb rfl rfl rfl rfl rfl hrpos
    (by omega) (squareGenerator_odd hsodd) (squareGenerator_spec _ _)

/-- LCM of 2 and f(1), ..., f(t). -/
def common (f : Nat → Nat) : Nat → Nat
  | 0 => 2
  | t+1 => Nat.lcm (common f t) (f (t+1))

theorem two_dvd_common (f : Nat → Nat) (t : Nat) : 2 ∣ common f t := by
  induction t with
  | zero => exact Nat.dvd_refl 2
  | succ t ih => exact Nat.dvd_trans ih (Nat.dvd_lcm_left _ _)

theorem term_dvd_common (f : Nat → Nat) {r t : Nat} (hr : 0 < r) (ht : r ≤ t) :
    f r ∣ common f t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : r = t+1
    · subst r
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem common_pos (f : Nat → Nat) (h : ∀ i, 0 < i → 0 < f i) (t : Nat) :
    0 < common f t := by
  induction t with
  | zero => exact (by decide : 0 < 2)
  | succ t ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ih) (Nat.ne_of_gt (h _ (by omega))))

/-- The first argument is the horizon and the second the numerator. -/
def period : Nat → Nat → Nat
  | 0, _ => 2
  | k+1, u => u * common (period k) (2 * u - 1)

theorem period_pos (k u : Nat) (hu : 0 < u) : 0 < period k u := by
  induction k generalizing u with
  | zero => exact (by decide : 0 < 2)
  | succ k ih => exact Nat.mul_pos hu (common_pos _ ih _)

private theorem reduceMod {d m b c : Nat} (hd : d ∣ m)
    (h : b % m = c % m) : b % d = c % d := by
  simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (· % d) h

/-- One step can be propagated at a chosen output modulus d. -/
private theorem stepModulo {u b c d : Nat} (hu : 0 < u)
    (h2 : b % (2*u) = c % (2*u)) (huD : b % (u*d) = c % (u*d)) :
    remainderNum u b = remainderNum u c ∧
      (b*firstDen u b) % d = (c*firstDen u c) % d := by
  have hr : remainderNum u b = remainderNum u c := by simp only [remainderNum, h2]
  have hsum : (b + remainderNum u c) % (u*d) = (c + remainderNum u c) % (u*d) := by
    rw [Nat.add_mod, huD, ← Nat.add_mod]
  rw [← hr] at hsum
  rw [← step_identity hu b, hr, ← step_identity hu c] at hsum
  have hfirst := congrArg (· / u) hsum
  simp only [Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hu] at hfirst
  have hD := reduceMod (Nat.dvd_mul_left d u) huD
  exact ⟨hr, by rw [Nat.mul_mod, hD, hfirst, ← Nat.mul_mod]⟩

theorem fixed_horizon_period (k u b c : Nat) (hu : 0 < u)
    (h : b % period k u = c % period k u) :
    stopWithin k u b = stopWithin k u c := by
  induction k generalizing u b c with
  | zero => rfl
  | succ k ih =>
    let m := common (period k) (2 * u - 1)
    change b % (u * m) = c % (u * m) at h
    have h2 : 2 * u ∣ u * m := by
      rw [Nat.mul_comm 2 u]
      exact Nat.mul_dvd_mul_left u (two_dvd_common _ _)
    have hr : remainderNum u b = remainderNum u c := by
      simp only [remainderNum, reduceMod h2 h]
    simp only [stopWithin, hr]
    split
    · rfl
    · rename_i hr0
      let r := remainderNum u c
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      let d := period k r
      have hd : d ∣ m := term_dvd_common _ hrpos (by
        have := remainder_bound hu c
        change remainderNum u c ≤ 2 * u - 1
        omega)
      have productMod := (stepModulo (d := d) hu (reduceMod h2 h)
        (reduceMod (Nat.mul_dvd_mul_left u hd) h)).2
      exact congrArg (Option.map Nat.succ) (ih r _ _ hrpos productMod)

/-- Odd denominators coprime to 3 that succeed in exactly three steps. -/
def threeResidues : List Nat := [1, 5, 7, 11, 13, 19, 25]

private def smallCertificate (c : Nat) : Prop :=
  let r := remainderNum 3 c
  let B := c * firstDen 3 c
  let s := remainderNum r B
  (r = 2 ∨ r = 4) ∧ (s = 1 ∨ s = 5) ∧
  (stopWithin 3 3 c = some 3 ↔ c % 30 ∈ threeResidues)

private theorem three_certificate : ∀ i : Fin 120,
    i.val % 2 = 1 → i.val % 3 ≠ 0 → smallCertificate i.val := by
  unfold smallCertificate
  decide

/-- The auxiliary period 120 transfers all three decisions. Its four
copies of each mod-30 residue have the same classification. -/
theorem numerator_three_mod_thirty (b : Nat) (hodd : b % 2 = 1)
    (hcop : Nat.gcd 3 b = 1) :
    stopWithin 3 3 b = some 3 ↔ b % 30 ∈ threeResidues := by
  let c := b % 120
  have h0 : b % 120 = c % 120 := by simp only [c, Nat.mod_mod]
  have hcop3 : b % 3 ≠ 0 := by
    intro h
    have := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h)
    omega
  have hcodd : c % 2 = 1 := (reduceMod (by decide : 2 ∣ 120) h0).symm.trans hodd
  have hcopc : c % 3 ≠ 0 := by rwa [← reduceMod (by decide : 3 ∣ 120) h0]
  obtain ⟨hr, hs, hcert⟩ :=
    three_certificate ⟨c, Nat.mod_lt _ (by decide)⟩ hcodd hcopc
  let r := remainderNum 3 c
  let B := b * firstDen 3 b
  let C := c * firstDen 3 c
  let s := remainderNum r C
  obtain ⟨hfirstR, hfirstD⟩ := stepModulo (u := 3) (d := 40) (by decide)
    (reduceMod (by decide : 6 ∣ 120) h0) h0
  change B % 40 = C % 40 at hfirstD
  change remainderNum 3 b = r at hfirstR
  change r = 2 ∨ r = 4 at hr
  change s = 1 ∨ s = 5 at hs
  have hrpos : 0 < r := by omega
  have h2r : 2*r ∣ 40 := by rcases hr with h | h <;> rw [h] <;> decide
  have h10r : r*10 ∣ 40 := by rcases hr with h | h <;> rw [h] <;> decide
  obtain ⟨hsecondR, hsecondD⟩ := stepModulo (u := r) (d := 10) hrpos
    (reduceMod h2r hfirstD) (reduceMod h10r hfirstD)
  change remainderNum r B = s at hsecondR
  have h2s : 2*s ∣ 10 := by rcases hs with h | h <;> rw [h] <;> decide
  have hthirdR : remainderNum s (B * firstDen r B) = remainderNum s (C * firstDen r C) := by
    simp only [remainderNum, reduceMod h2s hsecondD]
  have hstop : stopWithin 3 3 b = stopWithin 3 3 c := by
    change (if remainderNum 3 b = 0 then some 1 else (stopWithin 2 (remainderNum 3 b) B).map Nat.succ) =
      (if r = 0 then some 1 else (stopWithin 2 r C).map Nat.succ)
    rw [hfirstR]
    have hspos : 0 < s := by omega
    simp only [if_neg (Nat.ne_of_gt hrpos), stopWithin, hsecondR, ← show remainderNum r C = s from rfl,
      if_neg (Nat.ne_of_gt hspos)]
    rw [hthirdR]
  rw [hstop, hcert, reduceMod (by decide : 30 ∣ 120) h0]

/-- Seven of the ten admissible classes in a complete block of thirty. -/
theorem numerator_three_class_counts :
    let eligible := (List.range 30).filter (fun b => b % 2 == 1 && b % 3 != 0)
    eligible.length = 10 ∧
      (eligible.filter (fun b => stopWithin 3 3 b == some 3)).length = 7 := by decide

#print axioms numerator_three_class_counts
#print axioms numerator_three_mod_thirty
#print axioms firstDen_spec
#print axioms reduced_three_steps
#print axioms squareGenerator_spec
#print axioms reduced_quadratic_test
#print axioms fixed_horizon_period

end OddGreedy
