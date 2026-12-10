import Std

/-! Exact covers scanned one column at a time. A state records, for each row,
how many more columns are occupied by a rectangle begun earlier. A column
records 1 for an occupied cell, 2 for a new height-2 width-3 rectangle,
and 3 for a new height-3 width-2 rectangle, in top-to-bottom order. -/
namespace ColumnTilings

abbrev State := List Nat
abbrev Column := List Nat
abbrev Board := List Column

private def extend (code : Nat) (output : State) (xs : List (Column × State)) :=
  xs.map fun (c,s) => (code :: c, output ++ s)

private def scan : Nat → State → List (Column × State)
  | 0, s => if s.isEmpty then [([], [])] else []
  | _+1, [] => [([], [])]
  | fuel+1, (n+1)::rest => extend 1 [n] (scan fuel rest)
  | fuel+1, 0::rest =>
    (match rest with
      | 0::tail => extend 2 [2,2] (scan fuel tail)
      | _ => []) ++
    (match rest with
      | 0::0::tail => extend 3 [1,1,1] (scan fuel tail)
      | _ => [])
termination_by structural fuel => fuel

def moves (s : State) := scan s.length s

/-- Direct geometric rules for a single column, independent of the search. -/
inductive Places : State → Column → State → Prop
  | nil : Places [] [] []
  | carry : Places s c t → Places ((n+1)::s) (1::c) (n::t)
  | two : Places s c t → Places (0::0::s) (2::c) (2::2::t)
  | three : Places s c t → Places (0::0::0::s) (3::c) (1::1::1::t)

private theorem mem_extend {k out c t xs} :
    (c,t) ∈ extend k out xs ↔ ∃ d s, (d,s) ∈ xs ∧ c = k::d ∧ t = out ++ s := by
  simp only [extend, List.mem_map]
  constructor
  · rintro ⟨⟨d,s⟩,hm,he⟩
    cases he
    exact ⟨d,s,hm,rfl,rfl⟩
  · rintro ⟨d,s,hm,rfl,rfl⟩
    exact ⟨(d,s),hm,rfl⟩

private theorem places_of_mem {fuel s c t} (h : (c,t) ∈ scan fuel s) : Places s c t := by
  induction fuel generalizing s c t with
  | zero =>
    cases s <;> simp [scan] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil
  | succ fuel ih =>
    cases s with
    | nil =>
      simp [scan] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .nil
    | cons a rest =>
      cases a with
      | succ n =>
        obtain ⟨d,u,hm,rfl,rfl⟩ := mem_extend.mp h
        exact .carry (ih hm)
      | zero =>
        change (c,t) ∈
          (match rest with | 0::tail => extend 2 [2,2] (scan fuel tail) | _ => []) ++
          (match rest with | 0::0::tail => extend 3 [1,1,1] (scan fuel tail) | _ => []) at h
        rcases List.mem_append.mp h with h | h
        · split at h
          · obtain ⟨d,u,hm,rfl,rfl⟩ := mem_extend.mp h
            exact .two (ih hm)
          · simp at h
        · split at h
          · obtain ⟨d,u,hm,rfl,rfl⟩ := mem_extend.mp h
            exact .three (ih hm)
          · simp at h

private theorem mem_of_places {s c t} (h : Places s c t) (fuel : Nat) (hl : s.length ≤ fuel) :
    (c,t) ∈ scan fuel s := by
  induction h generalizing fuel with
  | nil => cases fuel <;> simp [scan]
  | carry h ih =>
    cases fuel with
    | zero => simp at hl
    | succ f => exact mem_extend.mpr ⟨_,_, ih f (by simpa using hl),rfl,rfl⟩
  | two h ih =>
    cases fuel with
    | zero => simp at hl
    | succ f =>
      rw [scan]; apply List.mem_append_left
      exact mem_extend.mpr ⟨_,_, ih f (by simp at hl; omega),rfl,rfl⟩
  | three h ih =>
    cases fuel with
    | zero => simp at hl
    | succ f =>
      rw [scan]; apply List.mem_append_right
      exact mem_extend.mpr ⟨_,_, ih f (by simp at hl; omega),rfl,rfl⟩

theorem moves_iff {s c t} : (c,t) ∈ moves s ↔ Places s c t :=
  ⟨places_of_mem, fun h => mem_of_places h s.length (Nat.le_refl _)⟩

/-- A tiling is a sequence of legal column placements, with no overhang. -/
def Tiled (goal : State) (s : State) : Board → Prop
  | [] => s = goal
  | c::cs => ∃ t, Places s c t ∧ Tiled goal t cs

private def forced (goal s : State) : Board → Bool
  | [] => s == goal
  | c::cs => match moves s with
    | [(d,t)] => s != goal && c == d && forced goal t cs
    | _ => false

private theorem singleton_step {g s t c} (hn : s ≠ g) (hm : moves s = [(c,t)]) (p : Board) :
    Tiled g s p ↔ ∃ q, p = c::q ∧ Tiled g t q := by
  cases p with
  | nil => simp [Tiled, hn]
  | cons d ds =>
    simp only [Tiled, ← moves_iff, hm,List.mem_singleton,Prod.mk.injEq,List.cons.injEq]
    constructor <;> rintro ⟨_,⟨rfl,rfl⟩,ht⟩ <;> exact ⟨_,⟨rfl,rfl⟩,ht⟩

private theorem forced_prefix {g s : State} {block : Board} (h : forced g s block = true) (p : Board) :
    Tiled g s p ↔ ∃ q, p = block ++ q ∧ Tiled g g q := by
  induction block generalizing s p with
  | nil => simp [forced] at h; subst s; simp
  | cons c cs ih =>
    generalize he : moves s = m at h
    cases m with
    | nil => simp [forced,he] at h
    | cons pair others =>
      obtain ⟨d,t⟩ := pair
      cases others with
      | cons _ _ => simp [forced,he] at h
      | nil =>
        simp [forced,he] at h
        obtain ⟨⟨hn,rfl⟩,hrest⟩ := h
        rw [singleton_step hn he]
        constructor
        · rintro ⟨q,rfl,hq⟩
          obtain ⟨w,rfl,hw⟩ := (ih hrest q).mp hq
          exact ⟨w,rfl,hw⟩
        · rintro ⟨q,rfl,hq⟩
          exact ⟨_,rfl,(ih hrest _).mpr ⟨q,rfl,hq⟩⟩

structure Slab where
  first : Column
  afterFirst : State
  rest : Board

def Slab.columns (b : Slab) : Board := b.first :: b.rest

private def checks (g : State) (blocks : List Slab) : Bool :=
  moves g == blocks.map (fun b => (b.first,b.afterFirst)) &&
    blocks.all (fun b => forced g b.afterFirst b.rest)

private theorem first_step {g blocks} (h : checks g blocks = true) (c : Column) (cs : Board) :
    Tiled g g (c::cs) ↔ ∃ b ∈ blocks, ∃ q, c::cs = b.columns ++ q ∧ Tiled g g q := by
  simp [checks] at h
  obtain ⟨hm,hf⟩ := h
  constructor
  · rintro ⟨t,ht,hcs⟩
    have hmemb := moves_iff.mpr ht
    rw [hm,List.mem_map] at hmemb
    obtain ⟨b,hb,he⟩ := hmemb
    cases he
    obtain ⟨q,rfl,hq⟩ := (forced_prefix (hf b hb) cs).mp hcs
    exact ⟨b,hb,q,rfl,hq⟩
  · rintro ⟨b,hb,q,he,hq⟩
    cases he
    refine ⟨b.afterFirst,moves_iff.mp ?_,(forced_prefix (hf b hb) _).mpr ⟨q,rfl,hq⟩⟩
    rw [hm]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩

private theorem parses {g blocks} (h : checks g blocks = true) (p : Board) :
    Tiled g g p ↔ ∃ bs : List Slab, (∀ b ∈ bs, b ∈ blocks) ∧ bs.flatMap Slab.columns = p := by
  constructor
  · intro hp
    cases p with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons c cs =>
      obtain ⟨b,hb,q,he,hq⟩ := (first_step h c cs).mp hp
      have hl : q.length < (c::cs).length := by
        rw [he]; simp [Slab.columns]; omega
      obtain ⟨bs,hm,hs⟩ := (parses h q).mp hq
      exact ⟨b::bs,by simpa using And.intro hb hm,by simp [hs,he]⟩
  · rintro ⟨bs,hm,rfl⟩
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      apply (first_step h _ _).mpr
      exact ⟨b,hm b (by simp),_,rfl,ih (fun b' hb' => hm b' (by simp [hb']))⟩
termination_by p.length

/-- For these bands, height 2 means a width-3 tile and height 3 means width 2.
Each time a band starts a new tile its height is written once. Otherwise all
its rows are occupied by the previous tile. -/
def fromBands (hs : List Nat) (width : Nat) : Slab :=
  let tileWidth := fun h : Nat => if h = 2 then 3 else 2
  ⟨hs, hs.flatMap (fun h => List.replicate h (tileWidth h - 1)),
   (List.range (width-1)).map fun j =>
     hs.flatMap fun h => if (j+1) % tileWidth h = 0 then [h] else List.replicate h 1⟩

def sixSlab : Bool → Slab
  | false => fromBands [2,2,2] 3
  | true => fromBands [3,3] 2

def sevenSlab (i : Fin 3) : Slab :=
  if i = 0 then fromBands [3,2,2] 6 else
  if i = 1 then fromBands [2,3,2] 6 else fromBands [2,2,3] 6

def encode (f : α → Slab) (xs : List α) : Board :=
  xs.flatMap fun i => (f i).columns

private theorem typed_parses {α : Type} (f : α → Slab) (labels : List α)
    (full : ∀ a, a ∈ labels) {g} (ok : checks g (labels.map f) = true) (p : Board) :
    Tiled g g p ↔ ∃ xs : List α, encode f xs = p := by
  rw [parses ok]
  constructor
  · rintro ⟨bs,hb,rfl⟩
    induction bs with
    | nil => exact ⟨[],rfl⟩
    | cons b bs ih =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (hb b (by simp))
      obtain ⟨xs,hxs⟩ := ih (fun y hy => hb y (by simp [hy]))
      exact ⟨i::xs,by simpa [encode] using congrArg ((f i).columns ++ ·) hxs⟩
  · rintro ⟨xs,rfl⟩
    refine ⟨xs.map f,?_,?_⟩
    · intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact List.mem_map.mpr ⟨i,full i,rfl⟩
    · induction xs with
      | nil => rfl
      | cons i xs ih => exact congrArg ((f i).columns ++ ·) ih

private theorem uniquely_decoded {α : Type} {f : α → Slab}
    (distinct : ∀ i j, (f i).first = (f j).first → i = j)
    {xs ys : List α} (h : encode f xs = encode f ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encode,Slab.columns]
  | cons i xs ih =>
    cases ys with
    | nil => simp [encode, Slab.columns] at h
    | cons j ys =>
      change (f i).first :: ((f i).rest ++ encode f xs) =
             (f j).first :: ((f j).rest ++ encode f ys) at h
      obtain ⟨hf,hr⟩ := List.cons.inj h
      cases distinct i j hf
      have e := ih (List.append_cancel_left hr)
      simp [e]

/-- Every legal six-row board admits exactly one block string. -/
theorem six_row_factorization (p : Board) :
    Tiled (List.replicate 6 0) (List.replicate 6 0) p ↔
      ∃ xs : List Bool, encode sixSlab xs = p ∧
        ∀ ys, encode sixSlab ys = p → ys = xs := by
  have h := typed_parses sixSlab [false,true] (by decide)
    (g := List.replicate 6 0) (by decide) p
  constructor
  · intro hp
    obtain ⟨xs,hx⟩ := h.mp hp
    exact ⟨xs,hx,fun ys hy => uniquely_decoded (f := sixSlab) (by decide) (hy.trans hx.symm)⟩
  · rintro ⟨xs,hx,_⟩; exact h.mpr ⟨xs,hx⟩

/-- Every legal seven-row board admits exactly one ternary block string. -/
theorem seven_row_factorization (p : Board) :
    Tiled (List.replicate 7 0) (List.replicate 7 0) p ↔
      ∃ xs : List (Fin 3), encode sevenSlab xs = p ∧
        ∀ ys, encode sevenSlab ys = p → ys = xs := by
  have h := typed_parses sevenSlab [2,1,0] (by decide)
    (g := List.replicate 7 0) (by decide) p
  constructor
  · intro hp
    obtain ⟨xs,hx⟩ := h.mp hp
    exact ⟨xs,hx,fun ys hy => uniquely_decoded (f := sevenSlab) (by decide) (hy.trans hx.symm)⟩
  · rintro ⟨xs,hx,_⟩; exact h.mpr ⟨xs,hx⟩

theorem seven_encode_injective {xs ys} (h : encode sevenSlab xs = encode sevenSlab ys) : xs = ys :=
  uniquely_decoded (f := sevenSlab) (by decide) h

theorem six_encode_injective {xs ys} (h : encode sixSlab xs = encode sixSlab ys) : xs = ys :=
  uniquely_decoded (f := sixSlab) (by decide) h

theorem seven_width (xs : List (Fin 3)) : (encode sevenSlab xs).length = 6 * xs.length := by
  have each : ∀ i, (sevenSlab i).columns.length = 6 := by decide
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ((sevenSlab i).columns ++ encode sevenSlab xs).length = _
    rw [List.length_append,each,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

end ColumnTilings
