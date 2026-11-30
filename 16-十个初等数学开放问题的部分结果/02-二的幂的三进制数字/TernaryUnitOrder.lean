import TernaryPowers

namespace TernaryPowers

/-- Linear term of a power, with an explicit multiple of 3 for the remainder. -/
private theorem linearTerm (s t q : Nat) :
    ∃ z : Nat, (1 + 3*s*t)^q = 1 + 3*s*(q*t + 3*z) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + s*t*(q*t + 3*z), ?_⟩
    rw [Nat.pow_succ, hz]
    grind

/-- A full block of 2·3^k exponents is exactly one period modulo 3^(k+1). -/
theorem returnTimes (k n : Nat) :
    3^(k+1) ∣ 2^n - 1 ↔ 2 * 3^k ∣ n := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one]
    have hmod : 2^n % 3 = 2^(n%2) % 3 := by
      conv => lhs; rw [← Nat.mod_add_div n 2, Nat.pow_add, Nat.pow_mul,
        Nat.mul_mod, Nat.pow_mod ((2 : Nat)^2)]
      simp
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    have hn : n%2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;>
      rw [h] at hmod <;> simp at hmod <;> omega
  | succ k ih =>
    let s := 3^k
    have hperiod : 2^(2*s) = 4^s := Nat.pow_mul 2 2 s
    obtain ⟨c, hc⟩ := exactLift k
    let t := 1 + 3*c
    have hstep (q : Nat) :
        3^((k+1)+1) ∣ 2^((2*s)*q) - 1 ↔ 3 ∣ q := by
      obtain ⟨z, hz⟩ := linearTerm s t q
      change 4^s = 1+3*s*t at hc
      rw [Nat.pow_mul, hperiod, hc, hz, Nat.add_sub_cancel_left]
      have hd : 3^((k+1)+1) = (3*s)*3 := by simp [s, Nat.pow_succ, Nat.mul_comm]
      rw [hd]
      have hs : 0 < 3*s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      constructor
      · rintro ⟨v, hv⟩
        rw [Nat.mul_assoc (3*s) 3 v] at hv
        have hv' := Nat.eq_of_mul_eq_mul_left hs hv
        dsimp [t] at hv'
        rw [Nat.mul_add, Nat.mul_one] at hv'
        have he : q * (3*c) = 3*(q*c) := by grind
        omega
      · rintro ⟨v, hv⟩
        refine ⟨v*t + z, ?_⟩
        rw [hv]
        grind
    constructor
    · intro h
      have hprev : 3^(k+1) ∣ 2^n-1 :=
        Nat.dvd_trans (by rw [Nat.pow_succ 3 (k+1)]; exact Nat.dvd_mul_right _ _) h
      obtain ⟨q, hq⟩ := ih.mp hprev
      rw [hq] at h
      obtain ⟨v, hv⟩ := (hstep q).mp h
      refine ⟨v, ?_⟩
      rw [hq, hv, Nat.pow_succ]
      grind
    · rintro ⟨v, hv⟩
      have he : n = (2*s)*(3*v) := by rw [hv, Nat.pow_succ]; dsimp [s]; grind
      rw [he]
      exact (hstep _).mpr (Nat.dvd_mul_right _ _)

end TernaryPowers
