import Mathlib

set_option warningAsError true

namespace SierpinskiFive

/-- Integer form of A/B = 1/y + 1/z for positive denominators. -/
def TwoUnit (A B y z : ℤ) : Prop := A * y * z = B * (y + z)

/-- Integer form of 5/n = 1/x + 1/y + 1/z for positive denominators. -/
def ThreeUnit (n x y z : ℤ) : Prop := 5 * x * y * z = n * (y * z + x * z + x * y)

/-- A factor pair of B² gives two ordered, distinct unit fractions exactly
when both factors become multiples of A after adding B. -/
theorem twoUnit_iff_factorPair (A B : ℤ) (hA : 0 < A) (hB : 0 < B) :
    (∃ y z : ℤ, 0 < y ∧ y < z ∧ TwoUnit A B y z) ↔
    ∃ u v : ℤ, 0 < u ∧ u < v ∧ u * v = B ^ 2 ∧
      A ∣ B + u ∧ A ∣ B + v := by
  constructor
  · rintro ⟨y, z, hy, hyz, h⟩
    unfold TwoUnit at h
    have hz : 0 < z := lt_trans hy hyz
    have hu : 0 < A * y - B := by
      apply pos_of_mul_pos_left _ hz.le
      calc
        (A * y - B) * z = B * y := by linear_combination h
        _ > 0 := mul_pos hB hy
    refine ⟨A * y - B, A * z - B, hu, ?_, ?_, ⟨y, ?_⟩, ⟨z, ?_⟩⟩
    · linarith [mul_lt_mul_of_pos_left hyz hA]
    · linear_combination A * h
    · ring
    · ring
  · rintro ⟨u, v, hu, huv, hp, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hyPos : 0 < y := by
      apply pos_of_mul_pos_right _ hA.le
      rw [← hy]
      linarith
    have hyz : y < z := by
      apply lt_of_mul_lt_mul_left _ hA.le
      rw [← hy, ← hz]
      linarith
    refine ⟨y, z, hyPos, hyz, ?_⟩
    unfold TwoUnit
    apply mul_left_cancel₀ hA.ne'
    have hu' : A * y - B = u := by linarith
    have hv' : A * z - B = v := by linarith
    rw [← hu', ← hv'] at hp
    linear_combination hp

/-- The strict-denominator form of Sierpiński's conjecture. -/
def SierpinskiConjecture : Prop :=
  ∀ n : ℤ, 5 ≤ n → ∃ x y z : ℤ, 0 < x ∧ x < y ∧ y < z ∧ ThreeUnit n x y z

/-- If n = 5x - 4, the remainder after choosing 1/x is 4/(n*x). -/
theorem removeFirst (n x y z : ℤ) (h : n = 5 * x - 4) :
    ThreeUnit n x y z ↔ TwoUnit 4 (n * x) y z := by
  subst n
  unfold ThreeUnit TwoUnit
  constructor <;> intro hs <;> linear_combination hs

/-- For n = 5x - 4 ≥ 6, x is the smallest possible first denominator. -/
theorem minimalFirst (n x t : ℤ) (h : n = 5 * x - 4) :
    n < 5 * x ∧ (n < 5 * t → x ≤ t) := by omega

/-- For n = 5x - 4 ≥ 6, the factor-pair test also enforces x < y. -/
theorem greedy_iff_factorPair (n x : ℤ) (hn : 6 ≤ n) (hx : n = 5 * x - 4) :
    (∃ y z : ℤ, x < y ∧ y < z ∧ ThreeUnit n x y z) ↔
    ∃ u v : ℤ, 0 < u ∧ u < v ∧ u * v = (n * x) ^ 2 ∧
      (4 : ℤ) ∣ n * x + u ∧ (4 : ℤ) ∣ n * x + v := by
  have hxPos : 0 < x := by omega
  have hB : 0 < n * x := mul_pos (by omega) hxPos
  rw [← twoUnit_iff_factorPair 4 (n * x) (by norm_num) hB]
  constructor
  · rintro ⟨y, z, hxy, hyz, h⟩
    exact ⟨y, z, lt_trans hxPos hxy, hyz, (removeFirst n x y z hx).mp h⟩
  · rintro ⟨y, z, hy, hyz, h⟩
    refine ⟨y, z, ?_, hyz, (removeFirst n x y z hx).mpr h⟩
    unfold TwoUnit at h
    have hp : 0 < (4 * y - n * x) * z := by
      calc
        (4 * y - n * x) * z = n * x * y := by linear_combination h
        _ > 0 := mul_pos hB hy
    have hu : 0 < 4 * y - n * x := pos_of_mul_pos_left hp (lt_trans hy hyz).le
    have hb : 4 * x < n * x := by
      simpa using mul_lt_mul_of_pos_right (show (4 : ℤ) < n by omega) hxPos
    linarith

private theorem badPrime_of_modFour (m : ℕ) (hm : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, hm, dvd_rfl⟩
  | mul a b ha hb =>
    have htable : ∀ i j : Fin 4, (i.val * j.val) % 4 = 3 →
        i.val = 3 ∨ j.val = 3 := by decide
    rw [Nat.mul_mod] at hm
    rcases htable ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨b % 4, Nat.mod_lt _ (by decide)⟩ hm with h | h
    · obtain ⟨p, hp, hr, hd⟩ := ha h
      exact ⟨p, hp, hr, hd.trans (dvd_mul_right _ _)⟩
    · obtain ⟨p, hp, hr, hd⟩ := hb h
      exact ⟨p, hp, hr, hd.trans (dvd_mul_left _ _)⟩

/-- A remainder denominator congruent to 1 modulo 4 with no prime
factor congruent to 3 modulo 4 rules out the smallest first denominator. -/
theorem greedyFails_of_noBadPrime (n x : ℕ) (hn : 6 ≤ n) (hx : n + 4 = 5 * x)
    (hB : (n * x) % 4 = 1)
    (hgood : ∀ p : ℕ, p.Prime → p ∣ n * x → p % 4 ≠ 3) :
    ¬ ∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z := by
  intro h
  obtain ⟨u, v, hu, _, huv, hmod, _⟩ :=
    (greedy_iff_factorPair n x (by omega) (by omega)).mp h
  have hb : ((n : ℤ) * x) % 4 = 1 := by exact_mod_cast hB
  have huNat : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu.le
  have hmodNat : u.toNat % 4 = 3 := by
    obtain ⟨k, hk⟩ := hmod
    omega
  have hdInt : (u.toNat : ℤ) ∣ ((n : ℤ) * x) ^ 2 := by
    rw [huNat]
    exact ⟨v, huv.symm⟩
  have hd : u.toNat ∣ (n * x) ^ 2 := by exact_mod_cast hdInt
  obtain ⟨p, hp, hr, hpd⟩ := badPrime_of_modFour _ hmodNat
  exact hgood p hp (hp.dvd_of_dvd_pow (hpd.trans hd)) hr

private theorem greedyWorks_of_oddDivisor (n x d : ℕ) (hn : 6 ≤ n)
    (hx : n + 4 = 5 * x) (hd : d ∣ n * x) (hlt : d < n * x)
    (hodd : (n * x) % 2 = 1) (hmod : (n * x + d) % 4 = 0) :
    ∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z := by
  obtain ⟨q, hq⟩ := hd
  have hdPos : 0 < d := by
    by_contra! hd0
    have hd0' : d = 0 := by omega
    simp [hd0'] at hq
    omega
  have hqOdd : q % 2 = 1 := by
    rw [hq, Nat.mul_mod] at hodd
    by_contra hNot
    have h0 : q % 2 = 0 := by omega
    simp [h0] at hodd
  have hqBig : 1 < q := by
    by_contra! hSmall
    have h1 : q = 1 := by omega
    rw [h1, Nat.mul_one] at hq
    omega
  have hqSq : q ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have h : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases h with h | h <;> rw [h]
  have hvMod : (d * q ^ 2) % 4 = d % 4 := by
    rw [Nat.mul_mod, hqSq, Nat.mul_one, Nat.mod_mod]
  have hmodV : (n * x + d * q ^ 2) % 4 = 0 := by
    rw [Nat.add_mod, hvMod, ← Nat.add_mod]
    exact hmod
  have hltV : d < d * q ^ 2 := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q ^ 2 by nlinarith) hdPos
  have hqInt : (n : ℤ) * x = (d : ℤ) * q := by exact_mod_cast hq
  apply (greedy_iff_factorPair n x (by omega) (by omega)).mpr
  refine ⟨d, (d : ℤ) * (q : ℤ) ^ 2, by exact_mod_cast hdPos, by exact_mod_cast hltV, ?_, ?_, ?_⟩
  · rw [hqInt]
    ring
  · exact_mod_cast (Nat.dvd_of_mod_eq_zero hmod)
  · exact_mod_cast (Nat.dvd_of_mod_eq_zero hmodV)

private theorem greedyWorks_of_modFourZero (n x : ℕ) (hn : 6 ≤ n)
    (hx : n + 4 = 5 * x) (h4 : (n * x) % 4 = 0) :
    ∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z := by
  let b := ((n : ℤ) * x) / 4
  have h4Int : ((n : ℤ) * x) % 4 = 0 := by exact_mod_cast h4
  have hb : (n : ℤ) * x = 4 * b := by dsimp [b]; omega
  have hxPos : 0 < (x : ℤ) := by omega
  have hbx : (x : ℤ) < b := by
    have h := mul_lt_mul_of_pos_right (show (4 : ℤ) < n by omega) hxPos
    linarith
  have hyz : b + 1 < b * (b + 1) := by
    simpa using mul_lt_mul_of_pos_right (show 1 < b by omega) (show 0 < b + 1 by omega)
  refine ⟨b + 1, b * (b + 1), by omega, hyz, (removeFirst n x _ _ (by omega)).mpr ?_⟩
  unfold TwoUnit
  rw [hb]
  ring

/-- Complete criterion for n = 5x - 4 ≥ 6. -/
theorem greedy_iff_modFour (n x : ℕ) (hn : 6 ≤ n) (hx : n + 4 = 5 * x) :
    (∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z) ↔
    (n * x) % 4 = 0 ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n * x := by
  have hxPos : 0 < x := by omega
  have hBPos : 0 < n * x := Nat.mul_pos (by omega) hxPos
  have hBClass : (n * x) % 4 = 0 ∨ (n * x) % 4 = 1 := by
    have htable : ∀ i : Fin 4, (i.val * i.val) % 4 = 0 ∨
        (i.val * i.val) % 4 = 1 := by decide
    rw [Nat.mul_mod, show n % 4 = x % 4 by omega]
    exact htable ⟨x % 4, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro h
    rcases hBClass with h0 | h1
    · exact Or.inl h0
    right
    by_contra! hb
    apply greedyFails_of_noBadPrime n x hn hx h1 _ h
    exact fun p hp hd hmod => hb p hp hmod hd
  · rintro (h0 | ⟨p, hp, hp3, hpd⟩)
    · exact greedyWorks_of_modFourZero n x hn hx h0
    rcases hBClass with h0 | h1
    · exact greedyWorks_of_modFourZero n x hn hx h0
    have hodd : (n * x) % 2 = 1 := by omega
    have hle := Nat.le_of_dvd hBPos hpd
    have hlt : p < n * x := by omega
    exact greedyWorks_of_oddDivisor n x p hn hx hpd hlt hodd (by omega)

private theorem noBadPrime_of_dvd_sq_add_four (p t : ℕ) (hp : p.Prime)
    (h : p ∣ t ^ 2 + 4) : p % 4 ≠ 3 := by
  intro h3
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hz : (t : ZMod p) ^ 2 + 4 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (t ^ 2 + 4) p).mpr h
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(t : ZMod p) / 2, ?_⟩
    field_simp [h2]
    linear_combination -hz
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

/-- Every n = (29^(j+1))² defeats the smallest-first-denominator rule. -/
theorem greedyFailsPowers29 (j : ℕ) :
    let n : ℕ := (29 ^ (j + 1)) ^ 2
    let x := (n + 4) / 5
    ¬ ∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z := by
  let t : ℕ := 29 ^ (j + 1)
  let n : ℕ := t ^ 2
  let x := (n + 4) / 5
  change ¬ ∃ y z : ℤ, (x : ℤ) < y ∧ y < z ∧ ThreeUnit n x y z
  have ht : 29 ≤ t := by
    have hh : 0 < (29 : ℕ) ^ j := by positivity
    dsimp [t]
    rw [pow_succ]
    omega
  have hn : 6 ≤ n := by
    dsimp [n]
    nlinarith
  have ht4 : t % 4 = 1 := by
    dsimp [t]
    rw [Nat.pow_mod]
    norm_num
  have hn4 : n % 4 = 1 := by
    change t ^ 2 % 4 = 1
    rw [Nat.pow_mod, ht4]
  have hn5 : n % 5 = 1 := by
    change (((29 : ℕ) ^ (j + 1)) ^ 2) % 5 = 1
    rw [← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul, Nat.pow_mod]
    norm_num
  have hx : n + 4 = 5 * x := by dsimp [x]; omega
  have hx4 : x % 4 = 1 := by omega
  have hB : (n * x) % 4 = 1 := by rw [Nat.mul_mod, hn4, hx4]
  apply greedyFails_of_noBadPrime n x hn hx hB
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with hd | hd
  · have htDiv : p ∣ t := hp.dvd_of_dvd_pow hd
    have h29 : p ∣ 29 := hp.dvd_of_dvd_pow htDiv
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp h29 with h | h
    · exact (hp.ne_one h).elim
    · subst p
      decide
  · apply noBadPrime_of_dvd_sq_add_four p t hp
    change p ∣ n + 4
    rw [hx]
    exact hp.dvd_mul.mpr (Or.inr hd)

/-- Multiplying all denominators in the split for 5/29 by s. -/
theorem splitMultiples29 (s : ℤ) (hs : 0 < s) :
    0 < 6 * s ∧ 6 * s < 175 * s ∧ 175 * s < 30450 * s ∧
      ThreeUnit (29 * s) (6 * s) (175 * s) (30450 * s) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold ThreeUnit
  ring

/-- Taking 1/13 first makes a three-term split of 5/61 impossible. -/
theorem greedyFails61 : ¬ ∃ y z : ℤ, 13 < y ∧ y < z ∧ ThreeUnit 61 13 y z := by
  intro h
  rcases (greedy_iff_modFour 61 13 (by norm_num) (by norm_num)).mp h with h0 | ⟨p, hp, hr, hd⟩
  · norm_num at h0
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 61)).mp hd with h1 | h61
    · exact hp.ne_one h1
    · subst p
      norm_num at hr
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hd with h1 | h13
    · exact hp.ne_one h1
    · subst p
      norm_num at hr

/-- A decomposition exists when the first denominator is increased by one. -/
theorem split61 : (0 : ℤ) < 14 ∧ (14 : ℤ) < 95 ∧ (95 : ℤ) < 81130 ∧
    ThreeUnit 61 14 95 81130 := by
  norm_num [ThreeUnit]

/-- Each member of the family has a split with three distinct denominators. -/
theorem splitPowers29 (j : ℕ) :
    let n : ℤ := (29 ^ (j + 1)) ^ 2
    ∃ x y z : ℤ, 0 < x ∧ x < y ∧ y < z ∧ ThreeUnit n x y z := by
  let s : ℤ := 29 ^ (2 * j + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have h : ((29 : ℤ) ^ (j + 1)) ^ 2 = 29 * s := by
    dsimp [s]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  change ∃ x y z : ℤ, 0 < x ∧ x < y ∧ y < z ∧ ThreeUnit (((29 : ℤ) ^ (j + 1)) ^ 2) x y z
  rw [h]
  exact ⟨6 * s, 175 * s, 30450 * s, splitMultiples29 s hs⟩

end SierpinskiFive

#print axioms SierpinskiFive.greedy_iff_factorPair
#print axioms SierpinskiFive.greedyFails61
#print axioms SierpinskiFive.split61
#print axioms SierpinskiFive.greedyFailsPowers29
#print axioms SierpinskiFive.splitMultiples29
#print axioms SierpinskiFive.greedy_iff_modFour
#print axioms SierpinskiFive.splitPowers29
