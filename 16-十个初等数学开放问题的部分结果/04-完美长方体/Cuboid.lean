import Std
namespace CuboidPrimePower


private theorem leg_lt_hyp (A y h : Nat) (hA : 0 < A)
    (hsq : h*h = A + y*y) : y < h := by
  by_cases hle : h ≤ y
  · have := Nat.mul_le_mul hle hle
    omega
  · omega

/-- A face whose hypotenuse exceeds b by one leaves no larger partner. -/
theorem unit_gap (A b s h : Nat) (hA : 0 < A) (hbs : b < s)
    (hb : A + b*b = (b+1)*(b+1)) (hs : h*h = A+s*s) : False := by
  have hsh : s + 1 ≤ h := leg_lt_hyp A s h hA hs
  have bound := Nat.mul_le_mul hsh hsh
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hb bound
  omega

/-- With an even fixed leg the companion and the hypotenuse have equal parity. -/
theorem two_gap (A b s h : Nat) (hA : 0 < A) (hbs : b < s)
    (hpar : h % 2 = s % 2) (hb : A + b*b = (b+2)*(b+2))
    (hs : h*h = A+s*s) : False := by
  have := leg_lt_hyp A s h hA hs
  have hsh : s + 2 ≤ h := by omega
  have bound := Nat.mul_le_mul hsh hsh
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm 2 _] at hb bound
  omega



/-- The elementary "only divisors are one and itself" definition. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem prime_dvd_product {p x y : Nat} (hp : IsPrime p) (h : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  obtain ⟨u, v, hux, hvy, heq⟩ := Nat.dvd_mul.mp h
  have hup : u ∣ p := ⟨v, heq.symm⟩
  rcases hp.2 u hup with hu | hu
  · subst u
    simp only [Nat.one_mul] at heq
    simpa [heq] using Or.inr (a := p ∣ x) hvy
  · exact Or.inl (hu ▸ hux)

private theorem divisor_of_power {p d : Nat} (hp : IsPrime p) (hd : 1 < d)
    (k : Nat) (h : d ∣ p^k) : p ∣ d := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.dvd_one] at h
    omega
  | succ k ih =>
    obtain ⟨e, he⟩ := h
    have hpe : p ∣ d*e := by
      rw [← he, Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    rcases prime_dvd_product hp hpe with done | hde
    · exact done
    · obtain ⟨v, rfl⟩ := hde
      apply ih
      refine ⟨v, Nat.mul_left_cancel (by have := hp.1; omega : 0 < p) ?_⟩
      calc
        p * p^k = p^k * p := Nat.mul_comm _ _
        _ = d * (p*v) := by simpa only [Nat.pow_succ] using he
        _ = p * (d * v) := by ac_rfl

private theorem factor_face {a b r : Nat} (hbr : b ≤ r) (hf : r*r = a*a + b*b) :
    (r-b)*(r+b) = a*a := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hbr
  subst r
  simp only [Nat.add_sub_cancel_left]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b j] at *
  omega

private theorem square_parity (x : Nat) : x*x % 2 = x % 2 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem parity_of_face {a y z : Nat} (ha : a % 2 = 0) (hz : z*z = a*a+y*y) :
    z % 2 = y % 2 := by
  have hh := congrArg (fun n : Nat => n % 2) hz
  change z*z % 2 = (a*a+y*y) % 2 at hh
  rwa [Nat.add_mod, square_parity, square_parity, square_parity, ha, Nat.zero_add,
    Nat.mod_mod] at hh

private theorem incompatible_partner {p k b s r h : Nat} (hp : IsPrime p)
    (hpb : ¬p ∣ b) (hbs : b < s)
    (hf : r*r = p^(k+1)*p^(k+1) + b*b)
    (hs : h*h = p^(k+1)*p^(k+1) + s*s) : False := by
  let a := p ^ (k+1)
  have happ : 0 < a := Nat.pow_pos (by have := hp.1; omega)
  have hA := Nat.mul_pos happ happ
  have hbr := leg_lt_hyp _ _ _ hA hf
  have hfac := factor_face (Nat.le_of_lt hbr) hf
  have hpow : p^((k+1)+(k+1)) = (r-b)*(r+b) :=
    (Nat.pow_add _ _ _).trans hfac.symm
  have hlow : r-b ∣ p^((k+1)+(k+1)) := ⟨r+b, hpow⟩
  have hhigh : r+b ∣ p^((k+1)+(k+1)) := hpow ▸ Nat.dvd_mul_left _ _
  by_cases htwo : p = 2
  · subst p
    have ha : a % 2 = 0 := by simp [a, Nat.pow_succ]
    have hr := parity_of_face ha hf
    have hh := parity_of_face ha hs
    let u := (r-b)/2
    let v := (r+b)/2
    have hu : r-b = 2*u := by dsimp [u]; omega
    have hv : r+b = 2*v := by dsimp [v]; omega
    by_cases hbig : 1 < u
    · have hub : u ∣ 2^((k+1)+(k+1)) :=
        Nat.dvd_trans (hu ▸ Nat.dvd_mul_left _ _) hlow
      have hvb : v ∣ 2^((k+1)+(k+1)) :=
        Nat.dvd_trans (hv ▸ Nat.dvd_mul_left _ _) hhigh
      have hd1 := divisor_of_power hp hbig _ hub
      have hd2 := divisor_of_power hp (by omega : 1 < v) _ hvb
      omega
    · have heq : r = b+2 := by omega
      exact two_gap _ _ _ _ hA hbs hh (by simpa [heq] using hf.symm) hs
  · by_cases hbig : 1 < r-b
    · have hd1 := divisor_of_power hp hbig _ hlow
      have hd2 := divisor_of_power hp (by omega : 1 < r+b) _ hhigh
      have diff : (r+b)-(r-b) = 2*b := by omega
      have hdbl : p ∣ 2*b := diff ▸ Nat.dvd_sub hd2 hd1
      rcases prime_dvd_product hp hdbl with h2 | hb
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        have := hp.1
        omega
      · exact hpb hb
    · have heq : r = b+1 := by omega
      exact unit_gap _ _ _ _ hA hbs (by simpa [heq] using hf.symm) hs

/-- In a primitive perfect cuboid no edge can be a positive power of a prime. -/
theorem no_prime_power_edge {p k b c r t s h : Nat} (hp : IsPrime p)
    (hb : 0 < b) (hc : 0 < c) (hprimitive : (p^(k+1)).gcd (b.gcd c) = 1)
    (hr : r*r = p^(k+1)*p^(k+1) + b*b)
    (ht : t*t = p^(k+1)*p^(k+1) + c*c)
    (hs : s*s = b*b + c*c)
    (hh : h*h = p^(k+1)*p^(k+1) + s*s) : False := by
  by_cases hpb : p ∣ b
  · have hpc : ¬p ∣ c := by
      intro hd
      have hpa : p ∣ p^(k+1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left _ _
      have := Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hd)
      rw [hprimitive, Nat.dvd_one] at this
      have := hp.1
      omega
    exact incompatible_partner hp hpc (leg_lt_hyp _ _ _ (Nat.mul_pos hb hb) hs) ht hh
  · have hs' : s*s = c*c + b*b := hs.trans (Nat.add_comm _ _)
    exact incompatible_partner hp hpb (leg_lt_hyp _ _ _ (Nat.mul_pos hc hc) hs') hr hh

end CuboidPrimePower
