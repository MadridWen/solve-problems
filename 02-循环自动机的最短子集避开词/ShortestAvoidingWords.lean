import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Function
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

/-!
# 第 02 题：循环自动机的最短子集避开词

对应 MadridWen/solve-problems 提交 5408a743673867c762f0787546712edeab32c221，
主要形式化 proof.md 第 2、3 节。运行环境为 Lean 4.19.0 与 mathlib v4.19.0。
在已安装该版本 mathlib 的项目根目录运行
`lake env lean -DwarningAsError=true /你的路径/ShortestAvoidingWords.lean`。

建议按节读。第一节只有 `intro` 和函数应用，第二节开始定义具体自动机，
第三节把正向读词和反向扫描对接，第四、五节用归纳证明贪心最优性，
第六节证明最短词到达补集。贪心过程建模为允许任意合法删除顺序的关系，
并证明每相存在有限执行、最终集合与删除顺序无关。

本文件已经通过 Lean 检查。原文的剩余类判据、紧的 kn 上界、优先队列
算法及单合并字母闭式仍是独立的纸笔推导，未在此形式化。
重跑同一提交的 Python 脚本，得到 4,432 个自动机、102,736 个禁集和
435 个紧例通过。这些是有限实验，Lean 定理通过独立的证明项检查。
-/

namespace ShortestAvoidingWords

/-! ## 1. 集合包含和原像 -/

theorem preimage_mono {α β : Type*} {f : α → β} {G S : Set β}
    (hGS : G ⊆ S) : f ⁻¹' G ⊆ f ⁻¹' S := by
  intro x hx
  exact hGS hx

/--
`closed` 表示从 G 中取一个 x，映射后的 f x 仍在 G 中。
要证明 x 属于原像，只需证明 f x 属于 S。两次使用已有的假设即可。
-/
theorem subset_preimage_of_closed {α : Type*} {f : α → α} {G S : Set α}
    (closed : ∀ ⦃x⦄, x ∈ G → f x ∈ G) (hGS : G ⊆ S) :
    G ⊆ f ⁻¹' S := by
  intro x hx
  exact hGS (closed hx)

/-! ## 2. 具体自动机及其合并原像 -/

/-- 共有 n+2 个状态，即原文状态数至少为 2。 -/
abbrev Q (n : Nat) := Fin (n + 2)

/-- 一个合法合并字母的源点与终点相异。 -/
structure Move (n : Nat) where
  src : Q n
  dst : Q n
  distinct : src ≠ dst

/-- 环上前进一步。到达末尾后回到 0。 -/
def rotate {n : Nat} (x : Q n) : Q n :=
  ⟨if x.val + 1 < n + 2 then x.val + 1 else 0, by split <;> omega⟩

theorem rotate_val {n : Nat} (x : Q n) :
    (rotate x).val = (x.val + 1) % (n + 2) := by
  have hx := x.isLt
  change (if x.val + 1 < n + 2 then x.val + 1 else 0) = _
  by_cases h : x.val + 1 < n + 2
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · have hEq : x.val + 1 = n + 2 := by omega
    rw [if_neg h, hEq, Nat.mod_self]

theorem rotate_surjective {n : Nat} : Function.Surjective (@rotate n) := by
  intro y
  have hy := y.isLt
  by_cases h : y.val = 0
  · refine ⟨⟨n + 1, by omega⟩, Fin.ext ?_⟩
    change (if n + 1 + 1 < n + 2 then n + 1 + 1 else 0) = y.val
    rw [if_neg (by omega), h]
  · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
    change (if y.val - 1 + 1 < n + 2 then y.val - 1 + 1 else 0) = y.val
    rw [if_pos (by omega)]
    omega

theorem rotate_injective {n : Nat} : Function.Injective (@rotate n) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hVal := congrArg Fin.val h
  change (if x.val + 1 < n + 2 then x.val + 1 else 0) =
    (if y.val + 1 < n + 2 then y.val + 1 else 0) at hVal
  apply Fin.ext
  split at hVal <;> split at hVal <;> omega

/-- `shift t x` 是把 x 沿环前移 t 步。 -/
def shift {n : Nat} : Nat → Q n → Q n
  | 0, x => x
  | t + 1, x => shift t (rotate x)

theorem shift_val {n : Nat} (t : Nat) (x : Q n) :
    (shift t x).val = (x.val + t) % (n + 2) := by
  induction t generalizing x with
  | zero => simpa only [shift, Nat.add_zero] using (Nat.mod_eq_of_lt x.isLt).symm
  | succ t ih =>
    change (shift t (rotate x)).val = (x.val + (t + 1)) % (n + 2)
    rw [ih, rotate_val, Nat.mod_add_mod]
    congr 1
    omega

theorem shift_injective {n : Nat} (t : Nat) : Function.Injective (@shift n t) := by
  induction t with
  | zero => intro x y h; exact h
  | succ t ih => intro x y h; exact rotate_injective (ih h)

theorem shift_surjective {n : Nat} (t : Nat) : Function.Surjective (@shift n t) := by
  induction t with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ t ih =>
    intro y
    obtain ⟨z, hz⟩ := ih y
    obtain ⟨x, hx⟩ := rotate_surjective z
    refine ⟨x, ?_⟩
    change shift t (rotate x) = y
    rw [hx, hz]

def Move.apply {n : Nat} (e : Move n) (x : Q n) : Q n :=
  if x = e.src then e.dst else x

def Move.shifted {n : Nat} (e : Move n) (t : Nat) : Move n where
  src := shift t e.src
  dst := shift t e.dst
  distinct := fun h => e.distinct (shift_injective t h)

theorem Move.apply_shifted {n : Nat} (e : Move n) (t : Nat) (x : Q n) :
    (e.shifted t).apply (shift t x) = shift t (e.apply x) := by
  by_cases hx : x = e.src
  · subst x
    simp [Move.apply, Move.shifted]
  · have hShift : shift t x ≠ shift t e.src := fun h => hx (shift_injective t h)
    simp [Move.apply, Move.shifted, hx, hShift]

/-- 合并原像只有源点的成员资格可能改变。其新资格等于终点原有的资格。 -/
def Move.preimage {n : Nat} (e : Move n) (S : Finset (Q n)) : Finset (Q n) :=
  if e.dst ∈ S then insert e.src S else S.erase e.src

theorem Move.mem_preimage {n : Nat} (e : Move n) (S : Finset (Q n)) (x : Q n) :
    x ∈ e.preimage S ↔ e.apply x ∈ S := by
  by_cases hx : x = e.src
  · subst x
    by_cases hd : e.dst ∈ S <;> simp [Move.preimage, Move.apply, hd]
  · by_cases hd : e.dst ∈ S <;> simp [Move.preimage, Move.apply, hx, hd]

theorem Move.card_le_preimage_add_one {n : Nat} (e : Move n) (S : Finset (Q n)) :
    S.card ≤ (e.preimage S).card + 1 := by
  by_cases hd : e.dst ∈ S
  · rw [Move.preimage, if_pos hd]
    have h := Finset.card_le_card (Finset.subset_insert e.src S)
    omega
  · rw [Move.preimage, if_neg hd]
    by_cases hs : e.src ∈ S
    · rw [Finset.card_erase_add_one hs]
    · rw [Finset.erase_eq_of_not_mem hs]
      omega

/-! ## 3. 正向读词和带相位的反向扫描 -/

/-- β 是可用合并字母的类型。用 `edge : β → Move n` 指定每个字母的端点。 -/
inductive Letter (β : Type*) where
  | a
  | b (label : β)

section Automaton
variable {n : Nat} {β : Type*} (edge : β → Move n)

def step : Letter β → Q n → Q n
  | .a => rotate
  | .b label => (edge label).apply

/-- 正向单词从左到右读。x 先经过首字母，再经过尾部。 -/
def act : List (Letter β) → Q n → Q n
  | [], x => x
  | l :: w, x => act w (step edge l x)

theorem act_append (u v : List (Letter β)) (x : Q n) :
    act edge (u ++ v) x = act edge v (act edge u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih => exact ih (step edge l x)

def rotations : List (Letter β) → Nat
  | [] => 0
  | .a :: w => rotations w + 1
  | .b _ :: w => rotations w

def merges : List (Letter β) → Nat
  | [] => 0
  | .a :: w => merges w
  | .b _ :: w => merges w + 1

theorem merges_append (u v : List (Letter β)) :
    merges (u ++ v) = merges u + merges v := by
  induction u with
  | nil => simp [merges]
  | cons l u ih =>
    cases l with
    | a => exact ih
    | b _ =>
      simp only [List.cons_append, merges, ih]
      omega

theorem merges_reverse (w : List (Letter β)) : merges w.reverse = merges w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l <;> simp [List.reverse_cons, merges_append, merges, ih]

theorem rotations_add_merges (w : List (Letter β)) :
    rotations w + merges w = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [rotations, merges, List.length_cons] <;> omega

/-- scan 的输入词使用反向次序，t 是当前累计经过的旋转次数。 -/
def scan : List (Letter β) → Nat → Finset (Q n) → Finset (Q n)
  | [], _, S => S
  | .a :: w, t, S => scan w (t + 1) S
  | .b label :: w, t, S => scan w t (((edge label).shifted t).preimage S)

theorem scan_append (u v : List (Letter β)) (t : Nat) (S : Finset (Q n)) :
    scan edge (u ++ v) t S = scan edge v (t + rotations u) (scan edge u t S) := by
  induction u generalizing t S with
  | nil => rfl
  | cons l u ih =>
    cases l with
    | a =>
      simp only [List.cons_append, scan, rotations]
      rw [ih]
      congr 1
      omega
    | b label =>
      simp only [List.cons_append, scan, rotations]
      exact ih t _

/--
在实际坐标里，x 最终进入 F，当且仅当 x 在反向扫描所得的原像内。
式子允许初相 t 任意，方便对反向词归纳。最后一相的坐标平移了 t + rotations w 步。
-/
theorem mem_scan_iff (w : List (Letter β)) (t : Nat) (S : Finset (Q n)) (x : Q n) :
    shift (t + rotations w) x ∈ scan edge w t S ↔
      shift t (act edge w.reverse x) ∈ S := by
  induction w generalizing t S with
  | nil => rfl
  | cons l w ih =>
    simp only [List.reverse_cons, act_append, act]
    cases l with
    | a =>
      simp only [rotations, scan, step]
      rw [show t + (rotations w + 1) = t + 1 + rotations w by omega]
      exact ih (t + 1) S
    | b label =>
      simp only [rotations, scan, step]
      rw [ih, Move.mem_preimage, Move.apply_shifted]

/-- 用任意初始状态表述“避开”。 -/
def Avoids (F : Finset (Q n)) (w : List (Letter β)) : Prop :=
  ∀ x : Q n, act edge w x ∉ F

/-- 平移后的反向原像为空，等价于原词从所有状态出发都避开 F。 -/
theorem avoids_reverse_iff_scan_empty (F : Finset (Q n)) (w : List (Letter β)) :
    Avoids edge F w.reverse ↔ scan edge w 0 F = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := shift_surjective (rotations w) y
    exact h x ((mem_scan_iff edge w 0 F x).mp (by simpa only [Nat.zero_add] using hy))
  · intro h x hx
    have hm := (mem_scan_iff edge w 0 F x).mpr hx
    rw [h] at hm
    exact Finset.not_mem_empty _ hm

/-- 不论候选词怎样选，一个合并原像至多让基数减少 1。 -/
theorem card_le_scan_add_merges (w : List (Letter β)) (t : Nat) (S : Finset (Q n)) :
    S.card ≤ (scan edge w t S).card + merges w := by
  induction w generalizing t S with
  | nil => simp [scan, merges]
  | cons l w ih =>
    cases l with
    | a => exact ih (t + 1) S
    | b label =>
      have h₁ := ((edge label).shifted t).card_le_preimage_add_one S
      have h₂ := ih t (((edge label).shifted t).preimage S)
      simp only [scan, merges]
      omega

/-! ## 4. 每相删到封闭，以及任意候选词的包含不变量 -/

/-- 如果源点还在集合中，终点也在集合中，就无法借这个字母执行删除。 -/
def Closed (t : Nat) (G : Finset (Q n)) : Prop :=
  ∀ b : β, ((edge b).shifted t).src ∈ G → ((edge b).shifted t).dst ∈ G

/-- 封闭性把第一节的抽象原像引理用在当前相位的任意合并字母上。 -/
theorem closed_subset_merge_preimage {t : Nat} {G S : Finset (Q n)}
    (hClosed : Closed edge t G) (hGS : G ⊆ S) (b : β) :
    G ⊆ ((edge b).shifted t).preimage S := by
  let e := (edge b).shifted t
  have hStable : ∀ ⦃x⦄, x ∈ (↑G : Set (Q n)) → e.apply x ∈ (↑G : Set (Q n)) := by
    intro x hx
    by_cases h : x = e.src
    · subst x
      simpa only [Move.apply, if_pos rfl] using hClosed b hx
    · simpa only [Move.apply, if_neg h] using hx
  have hPre := subset_preimage_of_closed (f := e.apply)
    (G := (↑G : Set (Q n))) (S := (↑S : Set (Q n))) hStable (fun _ hx => hGS hx)
  intro x hx
  exact (Move.mem_preimage e S x).mpr (hPre hx)

/-- 同一相位允许连续取很多次原像。期间即使加入状态，包含关系也保持。 -/
theorem closed_subset_scan_block {t : Nat} {G S : Finset (Q n)}
    (hClosed : Closed edge t G) (hGS : G ⊆ S) (bs : List β) :
    G ⊆ scan edge (bs.map Letter.b) t S := by
  induction bs generalizing S with
  | nil => exact hGS
  | cons b bs ih => exact ih (closed_subset_merge_preimage edge hClosed hGS b)

/-- `Deletes t S bs G` 见证 bs 在同一相位从 S 合法地删到 G。 -/
inductive Deletes (t : Nat) : Finset (Q n) → List β → Finset (Q n) → Prop
  | nil (S : Finset (Q n)) : Deletes t S [] S
  | cons {S G : Finset (Q n)} {b : β} {bs : List β}
      (sourceIn : ((edge b).shifted t).src ∈ S)
      (targetOut : ((edge b).shifted t).dst ∉ S)
      (tail : Deletes t (S.erase ((edge b).shifted t).src) bs G) :
      Deletes t S (b :: bs) G

variable {edge} in
theorem Deletes.subset {t : Nat} {S G : Finset (Q n)} {bs : List β}
    (h : Deletes edge t S bs G) : G ⊆ S := by
  induction h with
  | nil _ => exact fun _ hx => hx
  | cons _ _ _ ih => exact fun _ hx => Finset.erase_subset _ _ (ih hx)

variable {edge} in
theorem Deletes.card_add_length {t : Nat} {S G : Finset (Q n)} {bs : List β}
    (h : Deletes edge t S bs G) : G.card + bs.length = S.card := by
  induction h with
  | nil _ => simp
  | cons sourceIn _ _ ih =>
    have hErase := Finset.card_erase_add_one sourceIn
    simp only [List.length_cons]
    omega

variable {edge} in
theorem Deletes.scan_eq {t : Nat} {S G : Finset (Q n)} {bs : List β}
    (h : Deletes edge t S bs G) : scan edge (bs.map Letter.b) t S = G := by
  induction h with
  | nil _ => rfl
  | cons _ targetOut _ ih =>
    simpa only [List.map_cons, scan, Move.preimage, if_neg targetOut] using ih

/-- 每相都存在一个删到封闭的有限过程。递归度量是剩余集合的基数。 -/
theorem exists_closed_deletions (t : Nat) (S : Finset (Q n)) :
    ∃ bs G, Deletes edge t S bs G ∧ Closed edge t G := by
  classical
  by_cases h : Closed edge t S
  · exact ⟨[], S, .nil S, h⟩
  · change ¬ (∀ b : β, ((edge b).shifted t).src ∈ S → ((edge b).shifted t).dst ∈ S) at h
    obtain ⟨b, hb⟩ := not_forall.mp h
    have sourceIn : ((edge b).shifted t).src ∈ S := by
      by_contra hOut
      exact hb (fun hs => (hOut hs).elim)
    have targetOut : ((edge b).shifted t).dst ∉ S := fun ht => hb (fun _ => ht)
    obtain ⟨bs, G, hTail, hClosed⟩ :=
      exists_closed_deletions t (S.erase ((edge b).shifted t).src)
    exact ⟨b :: bs, G, .cons sourceIn targetOut hTail, hClosed⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem sourceIn

/-- 反向词由合并字母块组成，相邻的块用一个旋转字母隔开。块允许为空。 -/
inductive Phases : Nat → List (Letter β) → Prop
  | last (bs : List β) : Phases 0 (bs.map Letter.b)
  | more (bs : List β) {r : Nat} {w : List (Letter β)}
      (tail : Phases r w) : Phases (r + 1) (bs.map Letter.b ++ Letter.a :: w)

theorem Phases.prepend_merge {r : Nat} {w : List (Letter β)}
    (hw : Phases r w) (b : β) : Phases r (Letter.b b :: w) := by
  cases hw with
  | last bs => exact .last (b :: bs)
  | more bs tail => exact .more (b :: bs) tail

theorem phases_of_word (w : List (Letter β)) : Phases (rotations w) w := by
  induction w with
  | nil => exact .last []
  | cons l w ih =>
    cases l with
    | a => exact .more [] ih
    | b b => exact ih.prepend_merge b

theorem rotations_block (bs : List β) (w : List (Letter β)) :
    rotations (bs.map Letter.b ++ w) = rotations w := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem rotations_map (bs : List β) : rotations (bs.map Letter.b) = 0 := by
  simpa only [List.append_nil, rotations] using rotations_block bs ([] : List (Letter β))

theorem merges_block (bs : List β) (w : List (Letter β)) :
    merges (bs.map Letter.b ++ w) = bs.length + merges w := by
  induction bs with
  | nil => simp [merges]
  | cons b bs ih =>
    simp only [List.map_cons, List.cons_append, merges, List.length_cons]
    omega

/--
Greedy 是合法运行的关系。任选删除顺序，但每相必须删到封闭才能结束或旋转。
参数 r 记录经过的旋转次数，所以总共处理 r+1 个相位。
-/
inductive Greedy : Nat → Finset (Q n) → Nat → List (Letter β) → Finset (Q n) → Prop
  | last {t : Nat} {S G : Finset (Q n)} {bs : List β}
      (deletes : Deletes edge t S bs G) (closed : Closed edge t G) :
      Greedy t S 0 (bs.map Letter.b) G
  | more {t r : Nat} {S H G : Finset (Q n)} {bs : List β} {w : List (Letter β)}
      (deletes : Deletes edge t S bs H) (closed : Closed edge t H)
      (tail : Greedy (t + 1) H r w G) :
      Greedy t S (r + 1) (bs.map Letter.b ++ Letter.a :: w) G

theorem exists_greedy (r t : Nat) (S : Finset (Q n)) :
    ∃ w G, Greedy edge t S r w G := by
  induction r generalizing t S with
  | zero =>
    obtain ⟨bs, G, hd, hc⟩ := exists_closed_deletions edge t S
    exact ⟨bs.map Letter.b, G, .last hd hc⟩
  | succ r ih =>
    obtain ⟨bs, H, hd, hc⟩ := exists_closed_deletions edge t S
    obtain ⟨w, G, hg⟩ := ih (t + 1) H
    exact ⟨bs.map Letter.b ++ Letter.a :: w, G, .more hd hc hg⟩

variable {edge} in
/-- 原文第 3 节的相位归纳。候选词每相扫完后，仍包含贪心结果。 -/
theorem Greedy.dominates {t r : Nat} {S G : Finset (Q n)} {g : List (Letter β)}
    (hg : Greedy edge t S r g G) {w : List (Letter β)} (hw : Phases r w)
    {C : Finset (Q n)} (hSC : S ⊆ C) :
    G ⊆ scan edge w t C := by
  induction hg generalizing w C with
  | last hd hc =>
    cases hw with
    | last bs =>
      exact closed_subset_scan_block edge hc (fun _ hx => hSC (hd.subset hx)) bs
  | more hd hc _ ih =>
    cases hw with
    | more bs hwTail =>
      have hBlock := closed_subset_scan_block edge hc (fun _ hx => hSC (hd.subset hx)) bs
      rw [scan_append, rotations_map, Nat.add_zero]
      exact ih hwTail hBlock

variable {edge} in
theorem Greedy.spec {t r : Nat} {S G : Finset (Q n)} {g : List (Letter β)}
    (hg : Greedy edge t S r g G) :
    scan edge g t S = G ∧ rotations g = r ∧ G.card + merges g = S.card := by
  induction hg with
  | @last t S G bs hd _ =>
    have hMerge := merges_block bs ([] : List (Letter β))
    simp only [List.append_nil, merges, Nat.add_zero] at hMerge
    exact ⟨hd.scan_eq, rotations_map bs, hMerge ▸ hd.card_add_length⟩
  | @more t r S H G bs w hd _ _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [scan_append, rotations_map, Nat.add_zero, hd.scan_eq]
      exact ih.1
    · rw [rotations_block]
      simp only [rotations, ih.2.1]
    · rw [merges_block]
      have hCard := hd.card_add_length
      have hTail := ih.2.2
      simp only [merges]
      omega

variable {edge} in
/-- 同一相位结束的贪心结果唯一，因此删除顺序不会改变清空的首相位。 -/
theorem Greedy.same_result {t r : Nat} {S G H : Finset (Q n)}
    {g h : List (Letter β)} (hg : Greedy edge t S r g G) (hh : Greedy edge t S r h H) :
    G = H := by
  have hgSpec := hg.spec
  have hhSpec := hh.spec
  have hPhaseG : Phases r g := hgSpec.2.1 ▸ phases_of_word g
  have hPhaseH : Phases r h := hhSpec.2.1 ▸ phases_of_word h
  apply Finset.Subset.antisymm
  · rw [← hhSpec.1]
    exact hg.dominates hPhaseH (fun _ hx => hx)
  · rw [← hgSpec.1]
    exact hh.dominates hPhaseG (fun _ hx => hx)

/-! ## 5. 最短性、首次清空和无解 -/

def Clears (F : Finset (Q n)) (r : Nat) : Prop :=
  ∃ g, Greedy edge 0 F r g ∅

/-- 若候选词以 r 次旋转成功，任何同样扫到相位 r 的贪心运行也已清空。 -/
theorem greedy_empty_of_avoiding {F G : Finset (Q n)} {g w : List (Letter β)}
    (hg : Greedy edge 0 F (rotations w) g G) (hw : Avoids edge F w.reverse) :
    G = ∅ := by
  have hScan := (avoids_reverse_iff_scan_empty edge F w).mp hw
  have hSub := hg.dominates (phases_of_word w) (fun _ hx => hx)
  rw [hScan] at hSub
  exact Finset.eq_empty_of_forall_not_mem fun x hx => Finset.not_mem_empty x (hSub hx)

/-- 可避开当且仅当贪心在某个有限相位清空。其否定就是第 3 节的无解结论。 -/
theorem exists_avoiding_iff_greedy_clears (F : Finset (Q n)) :
    (∃ w, Avoids edge F w) ↔ ∃ r, Clears edge F r := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨g, G, hg⟩ := exists_greedy edge (rotations w.reverse) 0 F
    have hEmpty := greedy_empty_of_avoiding edge hg (by simpa only [List.reverse_reverse] using hw)
    exact ⟨rotations w.reverse, g, hEmpty ▸ hg⟩
  · rintro ⟨r, g, hg⟩
    exact ⟨g.reverse, (avoids_reverse_iff_scan_empty edge F g).mpr hg.spec.1⟩

def Shortest (F : Finset (Q n)) (w : List (Letter β)) : Prop :=
  Avoids edge F w ∧ ∀ v, Avoids edge F v → w.length ≤ v.length

theorem no_avoiding_iff_never_clears (F : Finset (Q n)) :
    (¬ ∃ w, Avoids edge F w) ↔ ∀ r, ¬ Clears edge F r := by
  rw [exists_avoiding_iff_greedy_clears]
  exact not_exists

/-- 分别给出任意候选词的旋转下界和合并下界。 -/
theorem avoiding_count_bounds {F : Finset (Q n)} {T : Nat} {v : List (Letter β)}
    (first : ∀ r < T, ¬ Clears edge F r) (hv : Avoids edge F v) :
    T ≤ rotations v.reverse ∧ F.card ≤ merges v.reverse := by
  have hvRev : Avoids edge F v.reverse.reverse := by simpa only [List.reverse_reverse] using hv
  have hScan := (avoids_reverse_iff_scan_empty edge F v.reverse).mp hvRev
  have hMerges := card_le_scan_add_merges edge v.reverse 0 F
  simp only [hScan, Finset.card_empty, Nat.zero_add] at hMerges
  obtain ⟨u, U, hu⟩ := exists_greedy edge (rotations v.reverse) 0 F
  have hEmpty := greedy_empty_of_avoiding edge hu hvRev
  have hClears : Clears edge F (rotations v.reverse) := ⟨u, hEmpty ▸ hu⟩
  exact ⟨Nat.le_of_not_gt (fun h => first _ h hClears), hMerges⟩

/--
如果 T 是第一次清空的相位，则任意在 T 清空的贪心见证都给出最短词。
关键是对任意候选词分别证明：旋转至少 T 次，合并至少 F.card 次。
-/
theorem greedy_shortest {F : Finset (Q n)} {T : Nat} {g : List (Letter β)}
    (hg : Greedy edge 0 F T g ∅) (first : ∀ r < T, ¬ Clears edge F r) :
    Shortest edge F g.reverse ∧ g.reverse.length = F.card + T := by
  obtain ⟨hScan, hRot, hCard⟩ := hg.spec
  have hLen := rotations_add_merges g
  simp only [Finset.card_empty, Nat.zero_add] at hCard
  have hExact : g.reverse.length = F.card + T := by
    rw [List.length_reverse]
    omega
  refine ⟨⟨(avoids_reverse_iff_scan_empty edge F g).mpr hScan, ?_⟩, hExact⟩
  intro v hv
  obtain ⟨hRotations, hMerges⟩ := avoiding_count_bounds edge first hv
  have hCandidateLen := rotations_add_merges v.reverse
  rw [List.length_reverse] at hCandidateLen
  omega

/-- 一旦存在避开词，就存在最早清空相位和相应的最短贪心词。 -/
theorem exists_first_shortest {F : Finset (Q n)} (h : ∃ w, Avoids edge F w) :
    ∃ T g, Greedy edge 0 F T g ∅ ∧ (∀ r < T, ¬ Clears edge F r) ∧
      Shortest edge F g.reverse ∧ g.reverse.length = F.card + T := by
  classical
  have hClear := (exists_avoiding_iff_greedy_clears edge F).mp h
  let T := Nat.find hClear
  obtain ⟨g, hg⟩ := Nat.find_spec hClear
  have first : ∀ r < T, ¬ Clears edge F r := fun _ hr => Nat.find_min hClear hr
  exact ⟨T, g, hg, first, greedy_shortest edge hg first⟩

/-! ## 6. 第 3 节的正向像推论 -/

/-- 任一最短词都恰好包含 F.card 个合并字母。 -/
theorem shortest_merges_eq {F : Finset (Q n)} {v : List (Letter β)}
    (hv : Shortest edge F v) : merges v = F.card := by
  obtain ⟨T, g, _, first, hgShort, hgLen⟩ := exists_first_shortest edge ⟨v, hv.1⟩
  obtain ⟨hRot, hMerge⟩ := avoiding_count_bounds edge first hv.1
  have hVLen := hv.2 g.reverse hgShort.1
  have hCounts := rotations_add_merges v.reverse
  rw [hgLen] at hVLen
  rw [List.length_reverse] at hCounts
  rw [merges_reverse] at hCounts hMerge
  omega

theorem Move.card_le_image_add_one {m : Nat} (e : Move m) (S : Finset (Q m)) :
    S.card ≤ (S.image e.apply).card + 1 := by
  have hKeep : S.erase e.src ⊆ S.image e.apply := by
    intro x hx
    obtain ⟨hxNe, hxIn⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_image.mpr ⟨x, hxIn, if_neg hxNe⟩
  have hCard := Finset.card_le_card hKeep
  by_cases hSrc : e.src ∈ S
  · have hErase := Finset.card_erase_add_one hSrc
    omega
  · rw [Finset.erase_eq_of_not_mem hSrc] at hCard
    omega

theorem card_le_word_image_add_merges (v : List (Letter β)) (S : Finset (Q n)) :
    S.card ≤ (S.image (act edge v)).card + merges v := by
  induction v generalizing S with
  | nil => simp [act, merges]
  | cons l v ih =>
    have hImage : (S.image (step edge l)).image (act edge v) =
        S.image (act edge (l :: v)) := Finset.image_image
    have hTail := ih (S.image (step edge l))
    rw [hImage] at hTail
    cases l with
    | a =>
      change (S.image (@rotate n)).card ≤ _ at hTail
      rw [Finset.card_image_of_injective _ rotate_injective] at hTail
      exact hTail
    | b b =>
      have hHead := (edge b).card_le_image_add_one S
      change S.card ≤ (S.image (step edge (.b b))).card + 1 at hHead
      simp only [merges]
      omega

def finalImage (w : List (Letter β)) : Finset (Q n) :=
  Finset.univ.image (act edge w)

theorem avoids_iff_image_subset (F : Finset (Q n)) (w : List (Letter β)) :
    Avoids edge F w ↔ finalImage edge w ⊆ Finset.univ \ F := by
  constructor
  · intro h y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h x⟩
  · intro h x hx
    have hy : act edge w x ∈ finalImage edge w :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp (h hy)).2 hx

/-- 任一最短避开词的最终像恰好是禁集的补集。 -/
theorem shortest_reaches_complement {F : Finset (Q n)} {w : List (Letter β)}
    (hw : Shortest edge F w) : finalImage edge w = Finset.univ \ F := by
  apply Finset.eq_of_subset_of_card_le ((avoids_iff_image_subset edge F w).mp hw.1)
  have hCard := card_le_word_image_add_merges edge w (Finset.univ : Finset (Q n))
  have hComplement := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
  rw [shortest_merges_eq edge hw] at hCard
  change Finset.univ.card ≤ (finalImage edge w).card + F.card at hCard
  omega

/-- 第 3 节的最后一句：最短避开词恰好是到达补集的最短词。 -/
theorem shortest_iff_shortest_reaching_complement (F : Finset (Q n)) (w : List (Letter β)) :
    Shortest edge F w ↔
      finalImage edge w = Finset.univ \ F ∧
        ∀ v, finalImage edge v = Finset.univ \ F → w.length ≤ v.length := by
  constructor
  · intro hw
    refine ⟨shortest_reaches_complement edge hw, ?_⟩
    intro v hv
    exact hw.2 v ((avoids_iff_image_subset edge F v).mpr (hv ▸ Finset.Subset.refl _))
  · rintro ⟨hReach, hMin⟩
    have hAvoid := (avoids_iff_image_subset edge F w).mpr (hReach ▸ Finset.Subset.refl _)
    obtain ⟨_, g, _, _, hg, _⟩ := exists_first_shortest edge ⟨w, hAvoid⟩
    exact ⟨hAvoid, fun v hv => (hMin _ (shortest_reaches_complement edge hg)).trans (hg.2 v hv)⟩

end Automaton
/-! ## 7. 原文例子与证明依赖 -/

namespace Example

/-- 此处 Q 3 有 5 个状态，唯一合并字母把 0 送到 1。 -/
def edge (_ : Unit) : Move 3 := ⟨0, 1, by decide⟩
def forbidden : Finset (Q 3) := {3, 4}
def block : List (Letter Unit) := [.b (), .a, .a, .a, .a]
def word : List (Letter Unit) := block ++ block

example : word.length = 10 := rfl
example : finalImage edge word = {0, 1, 2} := by decide

example : Avoids edge forbidden word := by
  apply (avoids_iff_image_subset edge forbidden word).mpr
  decide

end Example

#print axioms preimage_mono
#print axioms subset_preimage_of_closed
#print axioms shift_val
#print axioms mem_scan_iff
#print axioms avoids_reverse_iff_scan_empty
#print axioms closed_subset_merge_preimage
#print axioms Greedy.dominates
#print axioms Greedy.same_result
#print axioms no_avoiding_iff_never_clears
#print axioms greedy_shortest
#print axioms exists_first_shortest
#print axioms shortest_merges_eq
#print axioms shortest_iff_shortest_reaching_complement

end ShortestAvoidingWords
