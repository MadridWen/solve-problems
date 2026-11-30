import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local analysis of a Farey interval in problem 12. The inverse coordinates
and the interval maxima below are uniform in their denominators. -/

namespace FareyCells

/-- Integer coordinates in the basis given by two Farey neighbors. -/
theorem farey_basis (a b c d : ℤ) (det : b*c - a*d = 1) (v h : ℤ) :
    ∃! p : ℤ × ℤ, v = p.1*b + p.2*d ∧ h = p.1*a + p.2*c := by
  refine ⟨(c*v-d*h, b*h-a*v), ⟨?_, ?_⟩, ?_⟩
  · change v = (c*v-d*h)*b+(b*h-a*v)*d
    nlinarith only [congrArg (fun z : ℤ => v*z) det]
  · change h = (c*v-d*h)*a+(b*h-a*v)*c
    nlinarith only [congrArg (fun z : ℤ => h*z) det]
  · rintro ⟨i,j⟩ ⟨hv,hh⟩
    change v=i*b+j*d at hv
    change h=i*a+j*c at hh
    subst v
    subst h
    apply Prod.ext
    · change i = c*(i*b+j*d)-d*(i*a+j*c)
      nlinarith only [congrArg (fun z : ℤ => i*z) det]
    · change j = b*(i*a+j*c)-a*(i*b+j*d)
      nlinarith only [congrArg (fun z : ℤ => j*z) det]

theorem axis_or_opposite (b d i j : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hv : 0 < i*b+j*d) (hsmall : i*b+j*d < b+d) :
    (0 < i ∧ j = 0) ∨ (i = 0 ∧ 0 < j) ∨ (0 < i ∧ j < 0) ∨ (i < 0 ∧ 0 < j) := by
  by_cases hi : 0 < i <;> by_cases hj : 0 < j
  · have hi' : 1 ≤ i := by omega
    have hj' : 1 ≤ j := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') hb.le, mul_nonneg (sub_nonneg.mpr hj') hd.le]
  · omega
  · omega
  · have ni := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) hb.le
    have nj := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) hd.le
    omega

theorem local_coordinates (a b c d t : ℝ) (det : b*c-a*d=1) :
    d*(b*t-a)+b*(c-d*t)=1 := by linarith only [det]

theorem mixed_error (i j : ℤ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (opp : (0 < i ∧ j < 0) ∨ (i < 0 ∧ 0 < j)) :
    x+y ≤ |(i:ℝ)*x-(j:ℝ)*y| := by
  rcases opp with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') hx, mul_nonneg (sub_nonneg.mpr hj') hy]
  · have hi' : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') hx, mul_nonneg (sub_nonneg.mpr hj') hy]

/-- Possible values along the cell segment d*x+q*y=1. -/
def values (q d : ℝ) (f : ℝ → ℝ → ℝ) : Set ℝ :=
  {z | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ d*x+q*y=1 ∧ f x y=z}

/-- Both axes contribute, with the first retained multiple on the left equal to k.
Setting k=1 gives the case where both endpoints are retained. -/
theorem one_axis_multiple (q d k : ℝ) (hq : 0 < q) (hd : 0 < d) (hk : 0 < k) :
    IsGreatest (values q d (fun x y => min (k*x) y)) (k/(k*q+d)) := by
  have hden : 0 < k*q+d := by positivity
  constructor
  · refine ⟨1/(k*q+d), k/(k*q+d), by positivity, by positivity, ?_, ?_⟩
    · field_simp
      ring
    · change min (k*(1/(k*q+d))) (k/(k*q+d)) = _
      simp [div_eq_mul_inv]
  · rintro _ ⟨x,y,hx,hy,hxy,rfl⟩
    have hx' := min_le_left (k*x) y
    have hy' := min_le_right (k*x) y
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') hd.le,
      mul_nonneg (sub_nonneg.mpr hy') (mul_nonneg hk.le hq.le),
      congrArg (fun z : ℝ => k*z) hxy]

/-- No left multiple survives; only the right-axis error remains. -/
theorem right_axis_only (q d : ℝ) (hq : 0 < q) (hd : 0 < d) :
    IsGreatest (values q d (fun _ y => y)) (1/q) := by
  constructor
  · exact ⟨0,1/q,le_rfl,by positivity,by simp [hq.ne'],rfl⟩
  · rintro _ ⟨x,y,hx,_,hxy,rfl⟩
    apply (le_div_iff₀ hq).2
    nlinarith only [hxy, mul_nonneg hd.le hx]

/-- Both endpoint denominators disappear, and the first remaining constraint
is the mixed error x+y. -/
theorem mixed_only (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsGreatest (values r s (fun x y => x+y)) (1/r) := by
  constructor
  · exact ⟨0,1/r,le_rfl,by positivity,by simp [hr.ne'],by simp⟩
  · rintro _ ⟨x,y,hx,_,hxy,rfl⟩
    apply (le_div_iff₀ hr).2
    nlinarith only [hxy, mul_nonneg (sub_nonneg.mpr hrs.le) hx]

/-- Both endpoints are deleted, but the left endpoint's double is retained. -/
theorem mixed_and_double (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsGreatest (values r s (fun x y => min (2*x) (x+y))) (2/(r+s)) := by
  have hs : 0 < s := lt_trans hr hrs
  have hden : 0 < r+s := by positivity
  constructor
  · refine ⟨1/(r+s),1/(r+s),by positivity,by positivity,?_,?_⟩
    · field_simp
      ring
    · change min (2*(1/(r+s))) (1/(r+s)+1/(r+s)) = _
      rw [← two_mul]
      simp [div_eq_mul_inv]
  · rintro _ ⟨x,y,hx,hy,hxy,rfl⟩
    have ha := min_le_left (2*x) (x+y)
    have hb := min_le_right (2*x) (x+y)
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hrs.le),
      mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*r by linarith), hxy]

/-- A separation is attainable if there is a time in [0,1] for which every
retained speed is that far from every integer lap. -/
def attainable (V : ℕ → Prop) : Set ℝ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ v, V v → ∀ h : ℤ, z ≤ |(v:ℝ)*t-h|}

private theorem baseline (n : ℕ) (v : ℕ) (hv : 0 < v) (hvn : v ≤ n) (j : ℤ) :
    1/((n:ℝ)+1) ≤ |(v:ℝ)*(1/((n:ℝ)+1))-j| := by
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hi : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hi' : (v:ℝ) ≤ n := by exact_mod_cast hvn
  by_cases hj : j ≤ 0
  · apply le_trans _ (le_abs_self _)
    have hj' : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    have hv' : 1/((n:ℝ)+1) ≤ (v:ℝ)*(1/((n:ℝ)+1)) := by
      simpa using mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/((n:ℝ)+1))
    linarith
  · apply le_trans _ (neg_le_abs _)
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have h : ((v:ℝ)+1)/((n:ℝ)+1) ≤ 1 := (div_le_one hd).2 (by linarith)
    rw [add_div,div_eq_mul_inv (v:ℝ)] at h
    simp only [one_div] at h ⊢
    linarith

/-- Deleting precisely the two greatest speeds leaves 1,...,n. This proves
the exact global threshold for this entire infinite family of deletions. -/
theorem consecutive_optimum (n : ℕ) (hn : 0 < n) :
    IsGreatest (attainable (fun v => 0<v ∧ v≤n)) (1/((n:ℝ)+1)) := by
  constructor
  · refine ⟨1/((n:ℝ)+1),by positivity,?_,fun v hv j => baseline n v hv.1 hv.2 j⟩
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · rintro z ⟨t,_,_,ht⟩
    obtain ⟨k,hk,hkn,ha⟩ := Real.exists_nat_abs_mul_sub_round_le t hn
    exact (ht k ⟨hk,hkn⟩ (round ((k:ℝ)*t))).trans ha

/-- Literal continuous-time example from the README, with N=8 and r=3,s=7. -/
theorem delete_three_seven :
    IsGreatest (attainable (fun v => 0<v ∧ v≤8 ∧ v≠3 ∧ v≠7)) (1/5) := by
  constructor
  · refine ⟨3/10,by norm_num,by norm_num,?_⟩
    intro v hv j
    have hi : (2:ℤ) ≤ |3*(v:ℤ)-10*j| := by
      have hh : v=1 ∨ v=2 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=8 := by omega
      by_cases hs : 0 ≤ 3*(v:ℤ)-10*j
      · rw [abs_of_nonneg hs]
        omega
      · rw [abs_of_neg (by omega : 3*(v:ℤ)-10*j<0)]
        omega
    have hr : (2:ℝ) ≤ |3*(v:ℝ)-10*j| := by exact_mod_cast hi
    rw [show 3*(v:ℝ)-10*j = 10*((v:ℝ)*(3/10)-j) by ring,abs_mul] at hr
    norm_num at hr ⊢
    linarith
  · rintro z ⟨t,_,_,ht⟩
    obtain ⟨k,hk,hkn,ha⟩ := Real.exists_nat_abs_mul_sub_round_le (2*t) (n:=4) (by decide)
    have hk' : 0<2*k ∧ 2*k≤8 ∧ 2*k≠3 ∧ 2*k≠7 := by omega
    have h := ht (2*k) hk' (round ((k:ℝ)*(2*t)))
    rw [show ((2*k:ℕ):ℝ)*t = (k:ℝ)*(2*t) by push_cast; ring] at h
    exact h.trans (by norm_num at ha ⊢; exact ha)

private theorem rational_time_separates {q v : ℕ} (hq : 0 < q) (hnd : ¬ q ∣ v) (j : ℤ) :
    1/(q:ℝ) ≤ |(v:ℝ)*(1/(q:ℝ))-j| := by
  have hne : (v:ℤ)-(q:ℤ)*j ≠ 0 := by
    intro he
    apply hnd
    exact_mod_cast (show (q:ℤ) ∣ (v:ℤ) from ⟨j,by linarith only [he]⟩)
  have h1 : (1:ℤ) ≤ |(v:ℤ)-(q:ℤ)*j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_pos h]
      omega
  have h2 : (1:ℝ) ≤ |(v:ℝ)-(q:ℝ)*j| := by exact_mod_cast h1
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [show (v:ℝ)-(q:ℝ)*j = (q:ℝ)*((v:ℝ)*(1/(q:ℝ))-j) by field_simp,
    abs_mul,abs_of_pos hq'] at h2
  exact (div_le_iff₀ hq').2 (by linarith only [h2])

/-- If a removed speed q lies in (N/2,N-2], time 1/q gives a strictly
better separation than the lonely-runner bound, even before a second deletion. -/
theorem strict_when_double_exceeds (N q : ℕ) (hq : 0 < q) (hhigh : N < 2*q)
    (hgap : q+1 < N) :
    1/(q:ℝ) ∈ attainable (fun v => 0<v ∧ v≤N ∧ v≠q) ∧
    1/((N:ℝ)-1) < 1/(q:ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · refine ⟨1/(q:ℝ), by positivity, (div_le_one hq').2 (by exact_mod_cast hq), ?_⟩
    intro v hv j
    apply rational_time_separates hq _ j
    rintro ⟨k,rfl⟩
    obtain ⟨hp,hb,hn⟩ := hv
    have h0 : k ≠ 0 := by rintro rfl; simp at hp
    have h1 : k ≠ 1 := by rintro rfl; simp at hn
    have hh := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
    omega
  · have hh : (q:ℝ) + 1 < N := by exact_mod_cast hgap
    exact one_div_lt_one_div_of_lt hq' (by linarith)

#print axioms strict_when_double_exceeds
#print axioms consecutive_optimum
#print axioms delete_three_seven

#print axioms farey_basis
#print axioms axis_or_opposite
#print axioms mixed_error
#print axioms one_axis_multiple
#print axioms right_axis_only
#print axioms mixed_only
#print axioms mixed_and_double
end FareyCells
