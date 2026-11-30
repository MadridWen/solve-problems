import Lean

/-! Intervals are translated by one: positions 0,...,n-1 correspond to 1,...,n.
A rule (m,a) represents exactly the positions x with x % m = a. -/
namespace IntervalCovers

abbrev Rule := Nat × Nat
abbrev Rules := List Rule
def hit (x : Nat) (c : Rule) : Bool := x % c.1 == c.2

/-- The canonical residue and the position one modulus later give two different hits. -/
def Shape (n : Nat) (c : Rule) : Prop := 0 < c.1 ∧ c.2 < c.1 ∧ c.2+c.1 < n
def Valid (n : Nat) (cs : Rules) : Prop :=
  cs.Pairwise (fun a b => a.1 ≠ b.1) ∧
  (∀ c ∈ cs, Shape n c) ∧ (∀ x ∈ List.range n, cs.countP (hit x) = 1)

def HasCover (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ cs : Rules, Valid n cs ∧ ∀ c ∈ cs, P c.1

def minThree (m : Nat) : Prop := 3 ≤ m
def avoidsThree (m : Nat) : Prop := 2 ≤ m ∧ m % 3 ≠ 0
def timesThree (m : Nat) : Prop := 3 ≤ m ∧ m % 3 = 0

instance (n : Nat) (c : Rule) : Decidable (Shape n c) := by unfold Shape; infer_instance
instance (n : Nat) (cs : Rules) : Decidable (Valid n cs) := by unfold Valid; infer_instance
instance (m : Nat) : Decidable (minThree m) := Nat.decLe _ _
instance (m : Nat) : Decidable (avoidsThree m) := by unfold avoidsThree; infer_instance
instance (m : Nat) : Decidable (timesThree m) := by unfold timesThree; infer_instance

private def scale (d lane : Nat) (c : Rule) : Rule := (d*c.1, lane+d*c.2)
private abbrev SmallScale (d : Nat) := d=2 ∨ d=3

private theorem scaled_hit {d r x : Nat} (hd : SmallScale d) (hr : r<d) (c : Rule) :
    hit x (scale d r c) = (x%d == r && hit (x/d) c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit, scale, beq_iff_eq, Bool.and_eq_true, Nat.mod_mul]
  have hrem := Nat.mod_lt x (by rcases hd with rfl | rfl <;> decide : 0 < d)
  rcases hd with rfl | rfl <;> omega

private theorem scaled_count {d r : Nat} (hd : SmallScale d) (hr : r<d)
    (cs : Rules) (x : Nat) :
    (cs.map (scale d r)).countP (hit x) = if x%d=r then cs.countP (hit (x/d)) else 0 := by
  rw [List.countP_map]
  by_cases h : x%d = r
  · rw [ite_eq_left h]
    apply List.countP_congr
    intro c _
    simp [Function.comp_apply, scaled_hit hd hr, h]
  · rw [ite_eq_right h]
    calc
      _ = cs.countP (fun _ => false) := by
        apply List.countP_congr
        intro c _
        simp [Function.comp_apply, scaled_hit hd hr, h]
      _ = 0 := by simp [List.countP_false]

private def oneLane : Rules := [(1,0)]
private theorem validOne (k : Nat) (hk : 2 ≤ k) : Valid k oneLane := by
  simp [Valid, Shape, oneLane, hit, Nat.mod_one, show 1<k by omega]

/-- Lift a single lane; the exact count is kept conditional on the lane number. -/
private theorem laneFacts {d r n k : Nat} (hd : SmallScale d) (hr : r<d)
    (fits : ∀ j, j<k ↔ r+d*j<n) {cs : Rules} (v : Valid k cs) :
    (cs.map (scale d r)).Pairwise (fun a b => a.1 ≠ b.1) ∧
    (∀ c ∈ cs.map (scale d r), Shape n c) ∧
    (∀ x<n, (cs.map (scale d r)).countP (hit x) = if x%d=r then 1 else 0) := by
  obtain ⟨pw,shape,all⟩ := v
  refine ⟨List.pairwise_map.mpr ?_,?_,?_⟩
  · apply pw.imp
    intro a b hab
    change d*a.1 ≠ d*b.1
    rcases hd with rfl | rfl <;> omega
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hp,hr',ht⟩ := shape a ha
    have := (fits (a.2+a.1)).mp ht
    change 0 < d*a.1 ∧ r+d*a.2 < d*a.1 ∧ r+d*a.2+d*a.1 < n
    rcases hd with rfl | rfl <;> omega
  · intro x hx
    rw [scaled_count hd hr]
    by_cases h : x%d=r
    · have eq := Nat.mod_add_div x d
      have hk := (fits (x/d)).mpr (by omega)
      simp [h, all _ (List.mem_range.mpr hk)]
    · simp [h]

private theorem distinctLanes {d i j : Nat} (hd : SmallScale d) {as bs : Rules}
    (dis : ∀ a ∈ as, ∀ b ∈ bs, a.1 ≠ b.1) :
    ∀ a ∈ as.map (scale d i), ∀ b ∈ bs.map (scale d j), a.1 ≠ b.1 := by
  intro a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0,hb0,rfl⟩ := List.mem_map.mp hb
  have := dis a0 ha0 b0 hb0
  change d*a0.1 ≠ d*b0.1
  rcases hd with rfl | rfl <;> omega

private theorem doubleAvoid (n : Nat) (hn : 81 ≤ n)
    (h : HasCover ((n+1)/2) avoidsThree) : HasCover n avoidsThree := by
  obtain ⟨cs,hc,hp⟩ := h
  let xs := cs.map (scale 2 0)
  let ys := oneLane.map (scale 2 1)
  obtain ⟨px,sx,cx⟩ := laneFacts (n:=n) (r:=0) (Or.inl rfl : SmallScale 2)
    (by decide) (fun j => by omega) hc
  obtain ⟨py,sy,cy⟩ := laneFacts (n:=n) (r:=1) (Or.inl rfl : SmallScale 2)
    (by decide) (fun j => by omega) (validOne (n/2) (by omega))
  refine ⟨xs++ys,⟨List.pairwise_append.mpr ⟨px,py, distinctLanes (Or.inl rfl) ?_⟩,?_,?_⟩,?_⟩
  · intro a ha b hb
    have hmin := (hp a ha).1
    have hbe : b = (1,0) := by simpa [oneLane] using hb
    rw [hbe]
    change a.1 ≠ 1
    omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (sx a) (sy a)
  · intro x hx
    have hlt := List.mem_range.mp hx
    rw [List.countP_append]
    rw [show xs.countP (hit x) = _ from cx x hlt, show ys.countP (hit x) = _ from cy x hlt]
    split <;> split <;> omega
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hmin,hmod⟩ := hp b hb
      change 2 ≤ 2*b.1 ∧ 2*b.1 % 3 ≠ 0
      omega
    · simp [ys,oneLane,scale] at ha
      subst a
      decide

private theorem tripleCover (n : Nat) (hn : 340 ≤ n)
    (hm : HasCover ((n+2)/3) timesThree)
    (ha : HasCover ((n+1)/3) avoidsThree) : HasCover n timesThree := by
  obtain ⟨as,av,ap⟩ := hm
  obtain ⟨bs,bv,bp⟩ := ha
  let xs := as.map (scale 3 0)
  let ys := bs.map (scale 3 1)
  let zs := oneLane.map (scale 3 2)
  obtain ⟨px,sx,cx⟩ := laneFacts (n:=n) (r:=0) (Or.inr rfl : SmallScale 3)
    (by decide) (fun j => by omega) av
  obtain ⟨py,sy,cy⟩ := laneFacts (n:=n) (r:=1) (Or.inr rfl : SmallScale 3)
    (by decide) (fun j => by omega) bv
  obtain ⟨pz,sz,cz⟩ := laneFacts (n:=n) (r:=2) (Or.inr rfl : SmallScale 3)
    (by decide) (fun j => by omega) (validOne (n/3) (by omega))
  have xy : ∀ a ∈ xs, ∀ b ∈ ys, a.1 ≠ b.1 := by
    apply distinctLanes (Or.inr rfl)
    intro a ha b hb
    have := (ap a ha).2
    have := (bp b hb).2
    omega
  have vsOne (cs : Rules) (i : Nat) (h : ∀ c ∈ cs, 2 ≤ c.1) :
      ∀ a ∈ cs.map (scale 3 i), ∀ b ∈ zs, a.1 ≠ b.1 := by
    apply distinctLanes (Or.inr rfl)
    intro a ha b hb
    have he : b = (1,0) := by simpa [oneLane] using hb
    rw [he]
    have := h a ha
    change a.1 ≠ 1
    omega
  have xz := vsOne as 0 (fun c hc => Nat.le_trans (by decide) (ap c hc).1)
  have yz := vsOne bs 1 (fun c hc => (bp c hc).1)
  refine ⟨xs++ys++zs,⟨List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨px,py,xy⟩,pz,?_⟩,?_,?_⟩,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (xz a) (yz a)
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (List.mem_append.mp h).elim (sx a) (sy a)
    · exact sz a h
  · intro x hx
    have hx' := List.mem_range.mp hx
    simp only [List.countP_append]
    rw [show xs.countP (hit x) = _ from cx x hx', show ys.countP (hit x) = _ from cy x hx',
      show zs.countP (hit x) = _ from cz x hx']
    split <;> split <;> split <;> omega
  · intro a ha
    have divProp (i : Nat) (cs : Rules) (hp : ∀ c ∈ cs, 0<c.1)
        (hm : a ∈ cs.map (scale 3 i)) : timesThree a.1 := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have := hp b hb
      change 3 ≤ 3*b.1 ∧ 3*b.1 % 3 = 0
      omega
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_append.mp h with h|h
      · exact divProp 0 as (fun c hc => (av.2.1 c hc).1) h
      · exact divProp 1 bs (fun c hc => (bv.2.1 c hc).1) h
    · apply divProp 2 oneLane _ h
      intro c hc
      obtain rfl : c = (1,0) := by simpa [oneLane] using hc
      decide

/- The elaborator reads the repository's compact witnesses and emits ordinary
lists of numeral pairs. Each subsequent proof checks the actual pairs in the
kernel, so neither decoding nor seed generation is a trusted proof step. -/
private def decode (n : Nat) (ms : List Nat) : Rules := Id.run do
  let mut rules : Rules := []
  for m in ms do
    let a := ((List.range n).find? (fun x => !rules.any (hit x))).getD 0
    rules := (m, a % m) :: rules
  return rules

private def readSeed (data : Lean.Json) (group : String) (n : Nat) : Except String Rules := do
  if group != "timesThree" then
    let row ← (← data.getObjVal? group).getObjVal? (toString n)
    return decode n (← Lean.fromJson? row)
  let q := n / 3
  let s := n % 3
  let family := if s=0 then "disjoint_equal_lengths" else "disjoint_adjacent_lengths"
  let row ← (← data.getObjVal? family).getObjVal? (toString q)
  let pair : List (List Nat) ← Lean.fromJson? row
  let [first, second] := pair | throw "expected two columns"
  let a := decode q first
  let b := decode (q + if s=0 then 0 else 1) second
  let i := if s=0 then 0 else s
  let j := if s=0 then 1 else 0
  return (3, 3-i-j) :: (a.map (scale 3 i) ++ b.map (scale 3 j))

private theorem singletonRange {P : Nat → Prop} {a : Nat} (h : HasCover a P) :
    ∀ n, a ≤ n → n < a+1 → HasCover n P := by
  intro n hl hu
  obtain rfl : n = a := by omega
  exact h

private theorem joinRange {P : Nat → Prop} {a b c : Nat}
    (l : ∀ n, a ≤ n → n < b → HasCover n P) (r : ∀ n, b ≤ n → n < c → HasCover n P) :
    ∀ n, a ≤ n → n < c → HasCover n P := by
  intro n hl hu
  by_cases h : n<b
  · exact l n hl h
  · exact r n (by omega) hu

open Lean Elab Command in
elab "certifySeeds " family:str pred:ident name:ident lo:num stop:num src:term : command => do
  let .lit (.strVal json) ← liftTermElabM <| do
    Meta.whnf (← Term.elabTerm src none)
    | throwError "expected an embedded JSON string"
  let .ok data := Json.parse json | throwError "invalid certificate JSON"
  let mut terms : Array (TSyntax `term) := #[]
  for n in [lo.getNat:stop.getNat] do
    let .ok cs := readSeed data family.getString n | throwError "invalid witness row {n}"
    let mut pairs : Array (TSyntax `term) := #[]
    for (m,a) in cs do
      pairs := pairs.push (← `(($(quote m), $(quote a))))
    let id := mkIdent <| name.getId.appendAfter (toString n)
    elabCommand (← `(private theorem $id : HasCover $(quote n) $pred :=
      ⟨[$pairs,*], by decide +kernel⟩))
    terms := terms.push (← `(singletonRange $id))
  while terms.size > 1 do
    let mut next : Array (TSyntax `term) := #[]
    for i in [:(terms.size+1)/2] do
      let l := terms[2*i]!
      if let some r := terms[2*i+1]? then next := next.push (← `(joinRange $l $r))
      else next := next.push l
    terms := next
  elabCommand (← `(private theorem $name : ∀ n, $lo ≤ n → n < $stop → HasCover n $pred :=
    $(terms[0]!)))

-- Each concrete cover is checked separately to keep kernel memory bounded.
set_option Elab.async false
set_option maxRecDepth 30000
certifySeeds "minimum_3" minThree minimumSeed 17 114 (include_str "certificates.json")
certifySeeds "no_multiple_of_3" avoidsThree avoidSeed 41 81 (include_str "certificates.json")
certifySeeds "timesThree" timesThree tripleSeed 114 340 (include_str "certificates.json")

/-- No modulus divisible by 3 is needed for any interval of length at least 41. -/
theorem avoiding (n : Nat) (hn : 41≤n) : HasCover n avoidsThree := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<81
    · exact avoidSeed n hn h
    · exact doubleAvoid n (by omega) (ih ((n+1)/2) (by omega) (by omega))

/-- Above 113, all the distinct moduli can be chosen divisible by three. -/
theorem multiples (n : Nat) (hn : 114≤n) : HasCover n timesThree := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<340
    · exact tripleSeed n hn h
    · exact tripleCover n (by omega) (ih ((n+2)/3) (by omega) (by omega))
        (avoiding ((n+1)/3) (by omega))

/-- For every n≥17, there is an exact interval cover with pairwise distinct
moduli ≥3. Each rule has at least two hits. -/
theorem no_mod_two (n : Nat) (hn : 17≤n) : HasCover n minThree := by
  by_cases h : n<114
  · exact minimumSeed n hn h
  · obtain ⟨cs,v,hp⟩ := multiples n (by omega)
    exact ⟨cs,v,fun c hc => (hp c hc).1⟩

/-- Statement on the literal interval 1,...,n. Each rule uses its ordinary
residue and must hit two different members of that interval. -/
def OneBased (n : Nat) (P : Nat → Prop) : Prop := ∃ cs : Rules,
  cs.Pairwise (fun a b => a.1 ≠ b.1) ∧
  (∀ c ∈ cs, P c.1 ∧ c.2 < c.1 ∧ ∃ x y, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    x % c.1 = c.2 ∧ y % c.1 = c.2) ∧
  ∀ x, 1 ≤ x → x ≤ n → cs.countP (hit x) = 1

private def advance (c : Rule) : Rule := (c.1, (c.2+1) % c.1)

private theorem next_mod {m a : Nat} (h : a<m) :
    (a+1)%m = if a+1=m then 0 else a+1 := by
  split
  · next he => rw [he, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem advance_hit (i : Nat) (c : Rule) (h : c.2<c.1) :
    hit (i+1) (advance c) = hit i c := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit, advance, beq_iff_eq]
  have hx := Nat.mod_lt i (show c.1>0 by omega)
  rw [← Nat.mod_add_mod i c.1 1, next_mod hx, next_mod h]
  split <;> split <;> omega

theorem translate {P n} (h : HasCover n P) : OneBased n P := by
  obtain ⟨cs,⟨pw,sh,all⟩,sp⟩ := h
  refine ⟨cs.map advance, List.pairwise_map.mpr pw, ?_, ?_⟩
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hpos,hres,hsize⟩ := sh k hk
    refine ⟨sp k hk,Nat.mod_lt _ hpos,k.2+1,k.2+1+k.1,by omega,by omega,by omega,rfl,?_⟩
    exact Nat.add_mod_right _ _
  · intro x hx hu
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [List.countP_map]
    calc
      _ = cs.countP (hit i) := List.countP_congr (fun c hc => by
        rw [Function.comp_apply, advance_hit _ _ (sh c hc).2.1])
      _ = 1 := all i (List.mem_range.mpr (by omega))

theorem interval_cover (n : Nat) (hn : 17≤n) : OneBased n minThree :=
  translate (no_mod_two n hn)

theorem interval_cover_multiples (n : Nat) (hn : 114≤n) : OneBased n timesThree :=
  translate (multiples n hn)

#print axioms interval_cover
#print axioms interval_cover_multiples

#print axioms avoiding
#print axioms multiples
#print axioms no_mod_two

end IntervalCovers
