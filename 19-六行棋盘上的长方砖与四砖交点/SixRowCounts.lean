import SixRowOrbits

/-! Ordinary (all crossing counts) coefficients in Mathar's corrected (57).
The palindrome list is built by its outer two rectangles, and is checked
against the actual set of reversal-fixed words at each width. -/
namespace SixRowCounts
open SixRowWords
open SixRowWords.Slab

def wrap (a : Slab) (w : Word) : Word := a :: (w ++ [a])

private theorem wrap_inj {a : Slab} {w v : Word} (h : wrap a w = wrap a v) : w = v :=
  List.append_cancel_right (List.cons.inj h).2

private theorem wrap_width (a : Slab) (w : Word) :
    width (wrap a w) = width w + (if a = A then 4 else 6) := by
  cases a <;> simp [wrap,width,append_width] <;> omega

private theorem wrap_fixed (a : Slab) (w : Word) :
    (wrap a w).reverse = wrap a w ↔ w.reverse = w := by
  have h : (wrap a w).reverse = wrap a w.reverse := by simp [wrap,List.reverse_cons]
  exact h ▸ ⟨wrap_inj, congrArg (wrap a)⟩

private theorem palindrome_cases (w : Word) (h : w.reverse = w) :
    w = [] ∨ w = [A] ∨ w = [B] ∨ ∃ a v, w = wrap a v ∧ v.reverse = v := by
  obtain ⟨c,half,rfl⟩ := (fixed_iff_mirror w).mp h
  cases half with
  | nil =>
    cases c with
    | none => exact Or.inl rfl
    | some a => cases a <;> simp [mirror]
  | cons a xs =>
    exact Or.inr (Or.inr (Or.inr ⟨a,mirror c xs,by simp [wrap,mirror,List.reverse_cons],
      mirror_fixed c xs⟩))

/-- Fixed words, with zero, one, or two equal outer letters. -/
def pals : Nat → List Word
  | 0 => (words 0).filter fixed | 1 => (words 1).filter fixed
  | 2 => (words 2).filter fixed | 3 => (words 3).filter fixed
  | 4 => (words 4).filter fixed | 5 => (words 5).filter fixed
  | n+6 => (pals (n+2)).map (wrap A) ++ (pals n).map (wrap B)

theorem pals_spec (n : Nat) (w : Word) : w ∈ pals n ↔ width w = n ∧ w.reverse = w := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [pals,words_spec,fixed]
  | k+6 =>
    simp only [pals,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
      · obtain ⟨hw,hr⟩ := (pals_spec (k+2) v).mp hv
        exact ⟨by simp [wrap_width,hw],(wrap_fixed A v).mpr hr⟩
      · obtain ⟨hw,hr⟩ := (pals_spec k v).mp hv
        exact ⟨by simp [wrap_width,hw],(wrap_fixed B v).mpr hr⟩
    · rintro ⟨hwidth,hrev⟩
      rcases palindrome_cases w hrev with rfl | rfl | rfl | ⟨a,v,rfl,hr⟩
      · simp [width] at hwidth
      · simp [width] at hwidth
      · simp [width] at hwidth
      · cases a with
        | A => exact Or.inl ⟨v,(pals_spec (k+2) v).mpr ⟨by simp [wrap_width] at hwidth; omega,hr⟩,rfl⟩
        | B => exact Or.inr ⟨v,(pals_spec k v).mpr ⟨by simp [wrap_width] at hwidth; omega,hr⟩,rfl⟩
termination_by n

theorem pals_nodup (n : Nat) : (pals n).Nodup := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | k+6 =>
    simp only [pals,List.Nodup,List.pairwise_append]
    refine ⟨(pals_nodup (k+2)).map (f := wrap A) (fun _ _ hn e => hn (wrap_inj e)),
      (pals_nodup k).map (f := wrap B) (fun _ _ hn e => hn (wrap_inj e)),?_⟩
    intro u hu v hv e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    simp [wrap] at e
termination_by n

def total (n : Nat) := (words n).length
def pal (n : Nat) := (pals n).length

theorem total_step (n : Nat) : total (n+3) = total (n+1)+total n := by simp [total,words]
theorem pal_step (n : Nat) : pal (n+6) = pal (n+2)+pal n := by simp [pal,pals]

theorem perm_of_nodup (x y : List Word) (hx : x.Nodup) (hy : y.Nodup)
    (hm : ∀ w, w ∈ x ↔ w ∈ y) : x.Perm y := by
  apply List.perm_iff_count.mpr
  intro w
  rw [nodup_count hx,nodup_count hy]
  simp only [hm]

theorem pal_fixed_count (n : Nat) : pal n = (words n).countP fixed := by
  rw [pal,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  exact perm_of_nodup _ _ (pals_nodup _) ((words_nodup _).filter _) (fun w => by
    simp [pals_spec,words_spec,fixed])

theorem unweighted_reversal (n : Nat) :
    2*(words n).countP keeps = total n + pal n := by
  have pp : ((words n).map List.reverse).Perm (words n) := by
    apply perm_of_nodup
    · simpa [List.Nodup,List.pairwise_map] using words_nodup n
    · exact words_nodup n
    · intro w
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        simpa [words_spec,reverse_width] using hv
      · intro h
        exact List.mem_map.mpr ⟨w.reverse,by simpa [words_spec,reverse_width] using h,by simp⟩
  have hp := pp.countP_eq keeps
  simp only [List.countP_map,Function.comp_def] at hp
  have h := pair_sum (words n)
  rw [hp,← pal_fixed_count] at h
  unfold total
  omega

/-- Board representatives of fixed width, without filtering the crossing score. -/
def orbitBoards (n : Nat) := ((words n).filter (SixRowOrbits.canonical n)).map SixRowBoards.board
def g (n : Nat) : Int := (orbitBoards n).length

theorem orbitBoards_nodup (n : Nat) : (orbitBoards n).Nodup :=
  (List.Sublist.map SixRowBoards.board List.filter_sublist).nodup (SixRowBoards.boards_nodup n)

/-- Forgetting the score gives exactly the union of the established geometric
orbit representative lists; thus the same geometric symmetry relation is used. -/
theorem orbitBoards_iff (n : Nat) (p : ColumnTilings.Board) :
    p ∈ orbitBoards n ↔ ∃ t, p ∈ SixRowOrbits.classBoards n t := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨hn,hc⟩ := List.mem_filter.mp hw
    refine ⟨score none w,List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨?_,hc⟩,rfl⟩⟩
    exact List.mem_filter.mpr ⟨hn, by simp⟩
  · rintro ⟨t, h⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨ht,hc⟩ := List.mem_filter.mp hw
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨(List.mem_filter.mp ht).1,hc⟩,rfl⟩

theorem representatives_twice (n : Nat) :
    2 * g n = (total n : Int) + (pal n : Int) - (if n = 6 then 2 else 0) := by
  by_cases hn : n = 6
  · subst n; decide
  · have same : SixRowOrbits.canonical n = keeps := by funext w; simp [SixRowOrbits.canonical,hn]
    have h := unweighted_reversal n
    simp only [g,orbitBoards,List.length_map,same,← List.countP_eq_length_filter,hn,if_false,Int.sub_zero]
    omega

/-- Coefficients of the corrected numerator with common denominator
(1-z²-z³)(1-z⁴-z⁶), including the square-board correction -z⁶. -/
def rhs57 : Nat → Int
  | 0 | 8 | 9 | 10 => 1
  | 4 | 5 | 13 | 14 | 15 => -1
  | 6 => -2
  | _ => 0

def lag (k n : Nat) : Int := if k ≤ n then g (n-k) else 0

private theorem tail (k : Nat) :
    g (k+16) - g (k+14) - g (k+13) - g (k+12) + g (k+9) + g (k+8) + g (k+7) = 0 := by
  have a := representatives_twice (k+16)
  have b := representatives_twice (k+14)
  have c := representatives_twice (k+13)
  have d := representatives_twice (k+12)
  have e := representatives_twice (k+9)
  have f := representatives_twice (k+8)
  have h := representatives_twice (k+7)
  have wa := total_step (k+13)
  have wb := total_step (k+9)
  have wc := total_step (k+7)
  have pa := pal_step (k+10)
  have pb := pal_step (k+8)
  have pc := pal_step (k+7)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  simp at a b c d e f h
  omega

set_option maxRecDepth 5000

/-- Every coefficient of (1-z²-z³)(1-z⁴-z⁶)·G(z) equals the corrected
numerator; G counts canonical column-board representatives, including G(0)=1. -/
theorem corrected57_from_boards (n : Nat) :
    g n - lag 2 n - lag 3 n - lag 4 n + lag 7 n + lag 8 n + lag 9 n = rhs57 n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide +kernel
  | k+16 => simpa [lag,rhs57] using tail k

#print axioms pals_spec
#print axioms corrected57_from_boards

end SixRowCounts
