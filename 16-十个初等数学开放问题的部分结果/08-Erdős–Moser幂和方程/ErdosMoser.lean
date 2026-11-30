import Std

namespace TenProblems.ErdosMoser

/-- Sum of the k-th powers of 0,...,m-1. We use only positive k. -/
def powerSum (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => powerSum k m + m^k

theorem quadratic_identity (m : Nat) :
    6 * powerSum 2 m + 3 * m^2 = 2 * m^3 + m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [powerSum]
    grind

theorem no_exponent_two (m : Nat) (hm : 2 ≤ m) : powerSum 2 m ≠ m^2 := by
  intro h
  have hid := quadratic_identity m
  rw [h] at hid
  have key : m * (9*m) = m * (2*m^2+1) := by grind
  have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) key
  have r := congrArg (· % m) h1
  have hr : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have dvd : m ∣ 2 * m^2 := ⟨2*m, by grind⟩
  have hz := Nat.mod_eq_zero_of_dvd dvd
  rw [Nat.mul_mod_left, Nat.add_mod, hz, Nat.zero_add, hr, hr] at r
  contradiction

theorem odd_dvd (a b : Int) (t : Nat) : a+b ∣ a^(2*t+1)+b^(2*t+1) := by
  induction t with
  | zero => simp [Int.pow_one]
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    have he : 2 * (t+1) + 1 = (2*t+1)+1+1 := by omega
    rw [he]
    simp only [Int.pow_succ]
    refine ⟨z*a*a+b^(2*t+1)*(b-a), ?_⟩
    grind


private theorem partial_reflection (t d j : Nat) (hj : j ≤ d+1) :
    (d : Int) ∣ (powerSum (2*t+1) j : Int) + powerSum (2*t+1) (d+1) -
      powerSum (2*t+1) (d+1-j) := by
  induction j with
  | zero => simp [powerSum, Int.dvd_zero]
  | succ j ih =>
    have hjd : j ≤ d := by omega
    have h0 := ih (by omega)
    have hp := odd_dvd (j : Int) ((d-j : Nat) : Int) t
    have hbase : (j : Int) + ((d-j : Nat) : Int) = (d : Int) := by omega
    rw [hbase] at hp
    have h := Int.dvd_add h0 hp
    have hidx : d + 1 - j = (d-j)+1 := by omega
    have hsplit : powerSum (2*t+1) (d-j+1) = powerSum (2*t+1) (d-j) + (d-j)^(2*t+1) := rfl
    rw [hidx, hsplit] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨w, ?_⟩
    simp only [Nat.succ_sub_succ_eq_sub, powerSum, Int.natCast_add, Int.natCast_pow] at hw ⊢
    omega



private theorem binomial_one (d : Int) (k : Nat) : ∃ z : Int, (d+1)^k = d*z + 1 := by
  induction k with
  | zero => exact ⟨0, by grind⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z*(d+1)+1, by rw [Int.pow_succ, hz]; grind⟩

private theorem bound_odd_solution (t d : Nat)
    (h : powerSum (2*t+1) (d+1) = (d+1)^(2*t+1)) : d ≤ 2 := by
  have hf := partial_reflection t d (d+1) (by omega)
  rw [Nat.sub_self, h] at hf
  change (d : Int) ∣ ↑((d+1)^(2*t+1)) + ↑((d+1)^(2*t+1)) - 0 at hf
  simp only [Int.natCast_pow, Int.natCast_add, Int.cast_ofNat_Int, Int.sub_zero] at hf
  obtain ⟨y,hy⟩ := hf
  obtain ⟨z,hz⟩ := binomial_one (d : Int) (2*t+1)
  have htwo : (d : Int) ∣ (2 : Int) := ⟨y-2*z, by grind⟩
  exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp htwo)

private theorem power_gap (e : Nat) : 1 + 2^(e+2) < 3^(e+2) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have he : e+1+2 = (e+2)+1 := by omega
    rw [he, Nat.pow_succ, Nat.pow_succ 3]
    omega

theorem odd_solution (m t : Nat) (hm : 2 ≤ m)
    (h : powerSum (2*t+1) m = m^(2*t+1)) : m = 3 ∧ t = 0 := by
  have hB := bound_odd_solution t (m-1) (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using h)
  have hc : m = 2 ∨ m = 3 := by omega
  rcases hc with h2 | h3
  · subst m
    simp [powerSum, Nat.one_pow] at h
    have hp := Nat.pow_lt_pow_left (by decide : 1 < 2) (by omega : 2*t+1 ≠ 0)
    simp [Nat.one_pow] at hp
    omega
  · subst m
    refine ⟨rfl, ?_⟩
    apply Classical.byContradiction
    intro hpos
    have hgap := power_gap (2*t-1)
    have he : 2*t-1+2 = 2*t+1 := by omega
    rw [he] at hgap
    simp [powerSum, Nat.one_pow] at h
    omega

end TenProblems.ErdosMoser
