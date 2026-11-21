/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Segments

@[expose] public section

/-!
# The `+7` shear of a cell path above the cut `y = 13`

The LIFT pieces are sheared: every cell with `y ≥ 13` moves by `+7` in `z`, and where the path
crosses the cut a vertical bridge of seven cells is inserted (`Tile.Construction.Passes.Lift.Lift1JBase.shearMovesL`,
`Tile.Construction.Passes.Lift.Lift1RouteJBase.shearMovesR`, mirrors of `Tile.Construction.Passes.Lift.Lft1Shear.shearMoves`).  This file holds the
same operation on bare cells (`shear`) and the one fact the geometry needs:

* `covers_shear`: if a path whose crossings of the cut are unit `y`-steps (`IsChain Step`) is
  covered by the boxes `S`, then its shear is covered by `shearBoxes S`, the boxes cut at the
  cut, the upper parts moved by `+7`, plus one bridge box for each box that meets the cut.

So a sheared piece is covered by boxes computed from the corners of the unsheared piece, and
disjointness tests on the sheared pieces are tests on corners (`Segments.ClipApart`).
-/

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

/-- The shift of one cell: `+7` in `z` at `y ≥ 13`. -/
def shP (q : Pt) : Pt := (q.1, q.2.1, q.2.2 + if 13 ≤ q.2.1 then 7 else 0)

/-- `a → b` crosses the cut upwards. -/
def crossUp (a b : Pt) : Bool := decide (a.2.1 < 13 ∧ 13 ≤ b.2.1)

/-- `a → b` crosses the cut downwards. -/
def crossDown (a b : Pt) : Bool := decide (13 ≤ a.2.1 ∧ b.2.1 < 13)

/-- The bridge between the shifted cells `a` and `b`: seven cells at `b`'s `x, y`, from `a`'s
`z` up (`up`) or down. -/
def bridge (a b : Pt) (up : Bool) : List Pt :=
  (List.finRange 7).map fun k => (b.1, b.2.1, a.2.2 + if up then (k.val : Int) else -(k.val : Int))

/-- The shear after the cell `prev` (already shifted to `sprev`). -/
def shearGo (prev sprev : Pt) : List Pt → List Pt
  | [] => [sprev]
  | cur :: rest =>
      if crossUp prev cur then
        sprev :: bridge sprev (shP cur) true ++ shearGo cur (shP cur) rest
      else if crossDown prev cur then
        sprev :: bridge sprev (shP cur) false ++ shearGo cur (shP cur) rest
      else
        sprev :: shearGo cur (shP cur) rest

/-- **The shear of a cell path.** -/
def shear : List Pt → List Pt
  | [] => []
  | a :: rest => shearGo a (shP a) rest

/-- A step of the path that crosses the cut is a unit `y`-step. -/
def Step (a b : Pt) : Prop :=
  (crossUp a b = true → a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ b.2.1 = 13) ∧
  (crossDown a b = true → a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ b.2.1 = 12)

instance (a b : Pt) : Decidable (Step a b) := by
  unfold Step
  infer_instance

/-! ## The boxes of a sheared box -/

/-- The part of the box `bx` below the cut. -/
def lowB (bx : Pt × Pt) : List (Pt × Pt) :=
  if min bx.1.2.1 bx.2.2.1 ≤ 12 then
    [((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2))]
  else []

/-- The part of the box `bx` above the cut, moved by `+7` in `z`. -/
def upB (bx : Pt × Pt) : List (Pt × Pt) :=
  if 13 ≤ max bx.1.2.1 bx.2.2.1 then
    [((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7))]
  else []

/-- The bridge region of the box `bx`: its rows `y = 12, 13`, `z` extended by `7`. -/
def brB (bx : Pt × Pt) : List (Pt × Pt) :=
  if min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 then
    [((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7))]
  else []

/-- **The boxes of the sheared boxes `S`.** -/
def shearBoxes (S : List (Pt × Pt)) : List (Pt × Pt) :=
  S.flatMap fun bx => lowB bx ++ upB bx ++ brB bx

theorem mem_shearBoxes {S : List (Pt × Pt)} {bx b : Pt × Pt} (hbx : bx ∈ S)
    (hb : b ∈ lowB bx ++ upB bx ++ brB bx) : b ∈ shearBoxes S :=
  List.mem_flatMap.mpr ⟨bx, hbx, hb⟩

/-- A shifted cell of a box lies in its lower or upper part. -/
theorem shP_mem {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 (shP q) := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_cases hy : 13 ≤ q.2.1
  · have hc : 13 ≤ max bx.1.2.1 bx.2.2.1 := by omega
    refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
    · simp [upB, hc]
    · simp only [InBox, shP, if_pos hy]
      omega
  · have hc : min bx.1.2.1 bx.2.2.1 ≤ 12 := by omega
    refine ⟨((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2)), ?_, ?_⟩
    · simp [lowB, hc]
    · simp only [InBox, shP, if_neg hy]
      omega

/-- A bridge cell at the cell `q` of a box (`q` on row `12` or `13`, `z` within `7` above `q`)
lies in the bridge region of the box. -/
theorem bridge_mem {bx : Pt × Pt} {q c : Pt} (h : InBox bx.1 bx.2 q)
    (hy : q.2.1 = 12 ∨ q.2.1 = 13) (hx : c.1 = q.1) (hcy : c.2.1 = q.2.1)
    (hz : q.2.2 ≤ c.2.2 ∧ c.2.2 ≤ q.2.2 + 7) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 c := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 := by omega
  refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
  · simp [brB, hc]
  · simp only [InBox]
    omega

/-- The bridge cells of an upward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_up_cells {prev cur c : Pt} (hp : prev.2.1 < 13) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) true) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  have hp' : ¬ 13 ≤ prev.2.1 := by omega
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp'] <;> omega

/-- The bridge cells of a downward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_down_cells {prev cur c : Pt} (hp : 13 ≤ prev.2.1) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) false) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp] <;> omega

/-- The shear after a covered cell `prev`, along a path whose crossings are unit `y`-steps. -/
theorem covers_shearGo (S : List (Pt × Pt)) :
    ∀ (rest : List Pt) (prev : Pt), List.IsChain Step (prev :: rest) →
      (∀ q ∈ prev :: rest, ∃ bx ∈ S, InBox bx.1 bx.2 q) →
      Covers (shearGo prev (shP prev) rest) (shearBoxes S)
  | [], prev, _, hS => by
    intro c hc
    simp only [shearGo, List.mem_singleton] at hc
    subst hc
    obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b, hb, hb'⟩ := shP_mem hin
    exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
  | cur :: rest, prev, hch, hS => by
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := covers_shearGo S rest cur hrest
      (fun q hq => hS q (List.mem_cons.mpr (Or.inr hq)))
    have hprev : ∃ b ∈ shearBoxes S, InBox b.1 b.2 (shP prev) := by
      obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨b, hb, hb'⟩ := shP_mem hin
      exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
    obtain ⟨bc, hbc, hinc⟩ :=
      hS cur (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    intro c hc
    unfold shearGo at hc
    by_cases hu : crossUp prev cur = true
    · rw [if_pos hu, List.mem_append, List.mem_cons] at hc
      obtain ⟨-, hz, hy⟩ := hstep.1 hu
      rcases hc with (hc | hc) | hc
      · subst hc; exact hprev
      · have hp : prev.2.1 < 13 := by
          simp only [crossUp, decide_eq_true_eq] at hu
          exact hu.1
        obtain ⟨e1, e2, e3, e4⟩ := bridge_up_cells hp hz hc
        obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inr hy) e1 e2 ⟨e3, e4⟩
        exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
      · exact ih c hc
    · rw [if_neg hu] at hc
      by_cases hd : crossDown prev cur = true
      · rw [if_pos hd, List.mem_append, List.mem_cons] at hc
        obtain ⟨-, hz, hy⟩ := hstep.2 hd
        rcases hc with (hc | hc) | hc
        · subst hc; exact hprev
        · have hp : 13 ≤ prev.2.1 := by
            simp only [crossDown, decide_eq_true_eq] at hd
            exact hd.1
          obtain ⟨e1, e2, e3, e4⟩ := bridge_down_cells hp hz hc
          obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inl hy) e1 e2 ⟨e3, e4⟩
          exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
        · exact ih c hc
      · rw [if_neg hd, List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hprev
        · exact ih c hc

/-- **A sheared path is covered by the sheared boxes** of a cover of the path, when its
crossings of the cut are unit `y`-steps. -/
theorem covers_shear {L : List Pt} {S : List (Pt × Pt)} (hch : List.IsChain Step L)
    (hS : Covers L S) : Covers (shear L) (shearBoxes S) := by
  cases L with
  | nil => intro c hc; simp [shear] at hc
  | cons a rest => exact covers_shearGo S rest a hch hS

/-- A unit step is a `Step`. -/
theorem step_of_unit {a b : Pt}
    (h : (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 1 = b.2.2 ∨ b.2.2 + 1 = a.2.2))) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega

/-! ## Chains whose crossings of the cut are unit `y`-steps

`CutAdj a b`: the step `a → b` stays on one side of the cut or is a unit `y`-step.  It implies
`Step`, holds between any two cells on one side, survives a north shift at `y ≥ Y ≥ 14`, and
composes over a `flatMap` (`isChain_flatMap`), so a cell path built from pieces is checked piece
by piece and at the joints. -/

/-- The step `a → b` stays on one side of the cut, or is a unit `y`-step. -/
def CutAdj (a b : Pt) : Prop :=
  (13 ≤ a.2.1 ↔ 13 ≤ b.2.1) ∨
    (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1))

theorem step_of_cutAdj {a b : Pt} (h : CutAdj a b) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mpr hu.2
      omega
    · exact ⟨h1, h2, by omega⟩
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mp hd.1
      omega
    · exact ⟨h1, h2, by omega⟩

theorem isChain_step {L : List Pt} (h : List.IsChain CutAdj L) : List.IsChain Step L :=
  h.imp fun _ _ hab => step_of_cutAdj hab

theorem cutAdj_above {a b : Pt} (ha : 13 ≤ a.2.1) (hb : 13 ≤ b.2.1) : CutAdj a b :=
  Or.inl ⟨fun _ => hb, fun _ => ha⟩

theorem cutAdj_below {a b : Pt} (ha : a.2.1 ≤ 12) (hb : b.2.1 ≤ 12) : CutAdj a b :=
  Or.inl ⟨fun h => by omega, fun h => by omega⟩

/-- A chain from a relation that holds between any two members. -/
theorem isChain_of_forall {α : Type} {R : α → α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L, R a b) → List.IsChain R L
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h a (by simp) b (by simp)) (isChain_of_forall (b :: rest) ?_)
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A path above the cut. -/
theorem isChain_above (L : List Pt) (h : ∀ a ∈ L, 13 ≤ a.2.1) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_above (h a ha) (h b hb)

/-- A path below the cut. -/
theorem isChain_below (L : List Pt) (h : ∀ a ∈ L, a.2.1 ≤ 12) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_below (h a ha) (h b hb)

/-- A vertical run upwards. -/
theorem isChain_up (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
    dsimp only
    omega

/-- A vertical run downwards. -/
theorem isChain_down (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inr ?_⟩
    dsimp only
    omega

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

/-- A vertical run upwards, indexed by `Fin n`. -/
theorem isChain_upF (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact isChain_up x y0 z n

/-- **Chains over a `flatMap`**: each block a chain, every cell of a block related to every
cell of the next block. -/
theorem isChain_flatMap {α β : Type} {R : β → β → Prop} (g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, g a ≠ [] ∧ List.IsChain R (g a)) →
      List.IsChain (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y) l →
        List.IsChain R (l.flatMap g)
  | [], _, _ => by simp
  | [a], h, _ => by simpa using (h a (by simp)).2
  | a :: b :: rest, h, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_flatMap g (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    rw [List.flatMap_cons]
    refine List.isChain_append.mpr ⟨(h a (by simp)).2, ih, fun x hx y hy => ?_⟩
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (h b (by simp)).1] at hy
    exact hab x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)

/-- The first element of a `flatMap`. -/
theorem head?_flatMap_of {α β : Type} (g : α → List β) (l : List α) (a : α)
    (hl : l.head? = some a) (hg : g a ≠ []) : (l.flatMap g).head? = (g a).head? := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hg]

/-- The last element of a `flatMap`. -/
theorem getLast?_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → g a ≠ [] →
      (l.flatMap g).getLast? = (g a).getLast?
  | [], _, hl, _ => by simp at hl
  | [x], a, hl, hg => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp
  | x :: y :: rest, a, hl, hg => by
    have hl' : (y :: rest).getLast? = some a := hl
    have ih := getLast?_flatMap_of g (y :: rest) a hl' hg
    rw [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_eq_some_getLast hg]
    rfl

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-- The last element of an append lies in its nonempty right part. -/
theorem mem_of_getLast?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₂ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).getLast?) : x ∈ l₂ := by
  rw [getLast?_append_some (List.getLast?_eq_some_getLast h)] at hx
  rw [Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  exact List.getLast_mem h

/-- The first element of an append lies in its nonempty left part. -/
theorem mem_of_head?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₁ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).head?) : x ∈ l₁ := by
  rw [List.head?_append_of_ne_nil _ h] at hx
  exact List.mem_of_mem_head? hx

theorem head?_finRange {n : ℕ} (h : 0 < n) : (List.finRange n).head? = some ⟨0, h⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.head?_cons]
    exact congrArg some (Fin.ext (by simp))

theorem getLast?_finRange {n : ℕ} (h : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ_last, getLast?_append_some (a := Fin.last k) (by simp)]
    exact congrArg some (Fin.ext (by simp))

/-! ## The north shift with bridge cells

The LIFT stations are lifted by one row at the store row `y = Y` before the shear
(`Tile.Construction.Passes.Lift.Lft1Station.northShift`), with a bridge cell at `y = Y` before the lifted store cell
and after the lifted return cell. -/

/-- The north shift of a cell: `+1` in `y` at `y ≥ Y`. -/
def nsP (Y : ℤ) (q : Pt) : Pt := (q.1, q.2.1 + (if Y ≤ q.2.1 then 1 else 0), q.2.2)

theorem nsP_side {Y : ℤ} (hY : 14 ≤ Y) (q : Pt) : (13 ≤ (nsP Y q).2.1 ↔ 13 ≤ q.2.1) := by
  simp only [nsP]
  split_ifs <;> omega

theorem nsP_cutAdj {Y : ℤ} (hY : 14 ≤ Y) {a b : Pt} (h : CutAdj a b) :
    CutAdj (nsP Y a) (nsP Y b) := by
  by_cases hs : (13 ≤ a.2.1 ↔ 13 ≤ b.2.1)
  · refine Or.inl ?_
    rw [nsP_side hY, nsP_side hY]
    exact hs
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h hs
    · have ha : a.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      have hb : b.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      refine Or.inr ?_
      simp only [nsP, if_neg (show ¬ Y ≤ a.2.1 by omega), if_neg (show ¬ Y ≤ b.2.1 by omega),
        add_zero]
      exact ⟨h1, h2, h3⟩

/-- **North shift with bridge cells keeps a cut-adjacent chain**: every cell moved by `nsP Y`
(`Y ≥ 14`), cells above the cut inserted before or after a cell at `y ≥ 14`. -/
theorem isChain_ins {α : Type} {Y : ℤ} (hY : 14 ≤ Y) (v : α → Pt)
    (pre post : α → List Pt)
    (hins : ∀ a, pre a ++ post a ≠ [] → 14 ≤ (v a).2.1)
    (hup : ∀ a, ∀ d ∈ pre a ++ post a, 13 ≤ d.2.1) (l : List α)
    (h : List.IsChain (fun a b => CutAdj (v a) (v b)) l) :
    List.IsChain CutAdj (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) := by
  have hblk : ∀ a, ∀ x ∈ pre a ++ nsP Y (v a) :: post a,
      x = nsP Y (v a) ∨ (13 ≤ x.2.1 ∧ 14 ≤ (v a).2.1) := by
    intro a x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hne : pre a ++ post a ≠ [] := by
        intro he
        rw [List.append_eq_nil_iff] at he
        rw [he.1] at hx
        simp at hx
      exact Or.inr ⟨hup a x (List.mem_append_left _ hx), hins a hne⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · exact Or.inl hx
      · have hne : pre a ++ post a ≠ [] := by
          intro he
          rw [List.append_eq_nil_iff] at he
          rw [he.2] at hx
          simp at hx
        exact Or.inr ⟨hup a x (List.mem_append_right _ hx), hins a hne⟩
  have hsh : ∀ q : Pt, 13 ≤ q.2.1 → 13 ≤ (nsP Y q).2.1 := fun q hq => (nsP_side hY q).mpr hq
  apply isChain_flatMap
  · intro a _
    refine ⟨by simp, isChain_of_forall _ fun x hx y hy => ?_⟩
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk a y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact Or.inl Iff.rfl
    · rw [hx']
      exact cutAdj_above (hsh _ (by omega)) hy1
    · rw [hy']
      exact cutAdj_above hx1 (hsh _ (by omega))
    · exact cutAdj_above hx1 hy1
  · refine h.imp fun a b hab x hx y hy => ?_
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk b y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact nsP_cutAdj hY hab
    · have hva : 13 ≤ (v a).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mpr (by omega)
        · omega
      rw [hx']
      exact cutAdj_above (hsh _ hva) hy1
    · have hvb : 13 ≤ (v b).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mp (by omega)
        · omega
      rw [hy']
      exact cutAdj_above hx1 (hsh _ hvb)
    · exact cutAdj_above hx1 hy1

/-- The north shift of a box: rows at `y ≥ Y` move by one. -/
def nsB (Y : ℤ) (bx : Pt × Pt) : Pt × Pt :=
  ((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1 + (if Y ≤ min bx.1.2.1 bx.2.2.1 then 1 else 0),
    min bx.1.2.2 bx.2.2.2),
   (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1 + (if Y ≤ max bx.1.2.1 bx.2.2.1 then 1 else 0),
    max bx.1.2.2 bx.2.2.2))

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-! ## Covers of point lists and runs -/

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

/-- The box of an upward run of `n` cells from `(x, y0, z)`. -/
def upBox (x y0 z : ℤ) (n : ℕ) : Pt × Pt := ((x, y0, z), (x, y0 + (n : ℤ) - 1, z))

/-- The box of a downward run of `n` cells from `(x, y0, z)`. -/
def downBox (x y0 z : ℤ) (n : ℕ) : Pt × Pt := ((x, y0 - (n : ℤ) + 1, z), (x, y0, z))

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

/-! ## Membership in the shear -/

theorem sp_mem_shearGo : ∀ (rest : List Pt) (prev sp : Pt), sp ∈ shearGo prev sp rest
  | [], _, _ => by simp [shearGo]
  | cur :: rest, prev, sp => by
    unfold shearGo
    split_ifs <;> simp

theorem mem_shearGo : ∀ (rest : List Pt) (prev sp q : Pt), q ∈ rest →
    shP q ∈ shearGo prev sp rest
  | [], _, _, _, h => by simp at h
  | cur :: rest, prev, sp, q, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      have := sp_mem_shearGo rest cur (shP cur)
      unfold shearGo
      split_ifs <;> simp [this]
    · have := mem_shearGo rest cur (shP cur) q h
      unfold shearGo
      split_ifs <;> simp [this]

/-- **Every cell of a path, shifted, is a cell of its shear.** -/
theorem mem_shear {L : List Pt} {q : Pt} (h : q ∈ L) : shP q ∈ shear L := by
  cases L with
  | nil => simp at h
  | cons a rest =>
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact sp_mem_shearGo rest a (shP a)
    · exact mem_shearGo rest a (shP a) q h

end Tile.Geometry.Shear
