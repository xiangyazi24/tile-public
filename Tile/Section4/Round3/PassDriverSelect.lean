/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverSelectBase

@[expose] public section


/-!
# The SELECT pass as a driver with declared choices (ROUND3 6.8; P9, P15)

The SELECT pass reads the carried word bit by bit with the B2 bit machine and
commits the selection at a takeable flag by a *physical* choice: at the
commit cell two tiles are available (take and skip) and the assembly places
one of them.  This module instantiates the generic pass theorem with declared
choices, `PassDriverChoice.Driver.pass_declared`, on the effect-aware
812-state machine (`design-round5/b2_select_effect_table.json`, NOTE
R5-DIVISION-SELECT-and-TDN-splice) and its parity-`e` station stock.

## The driver

* states: the 812 machine states; symbols `(b, a)`: the read bit and the
  choice act, which only matters at the two rows with two options;
* the station of `(s, (b, a))` is the shape `(b, bp)` of the chosen option,
  evaluated at the row `(s, b, bp, t)`; at the choice slot (`R1_SA` for read
  bit `0`, `R1_R1` for read bit `1`) the other option's tile is the declared
  alternative when `(s, b)` has two options;
* exits: the next station's `LU(t)` at `(31, 1, 1)`, or for the last station
  the handoff head of the reset key of `t` at `(31, 2, 0)` (live keys ALIGN,
  OUT, PACE, bterm); carried blockers: the read guard and the exit guard;
  parent blocker: the previous fork.

## What is proved

`selectDriver_obligations`: every obligation of `pass_declared`, from the
finite shape checks of `PassDriverSelectBase` (`Data.WF`, decided once on the
generated data) — in every temperature-one system whose tile set contains the
stock and whose other tiles are `Foreign`.

`select_pass`: from a `PassCut` of the SELECT start state (or any state) on
any word whose last station is live, the system has a declared run placing
exactly the pass schedule — forced at every cut, except at the choice cells,
where exactly the two option tiles are available — ending with the handoff
head of the reset key of the final state as the unique available move.

`driver_run`: the driver's state after a word is the machine table's run, so
the key exposed by the physical pass is the key of the table's run.

The stock is the station stock of *all* 812 states (so the same theorem
covers the ALIGN, PACE and OUT passes from their start states), parity `e`,
plus the four live heads and the guard; it is not yet embedded in a common
U4 stock (other phases enter only through `Foreign`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice

namespace Data

variable (D : Data)

/-! ## The driver -/

/-- The option chosen at `(s, b)` by the act `a`: the second option when `a`
and there are two, else the first. -/
def pick (s : ℕ) (b a : Bool) : Bool × ℕ :=
  if a = true ∧ (D.opts s b).length = 2 then (D.opts s b).getD 1 (false, 0)
  else (D.opts s b).getD 0 (false, 0)

/-- The row of the chosen option. -/
def rowOf (s : ℕ) (b a : Bool) : Row := ⟨s, b, (D.pick s b a).1, (D.pick s b a).2⟩

/-- The declared alternative: the other option's choice-cell tile, if there
are two options. -/
def altOf (s : ℕ) (b a : Bool) : Option PTile :=
  if (D.opts s b).length = 2 then
    some (D.tile (D.choiceKind b (D.pick s b (!a)).1) (D.rowOf s b (!a)))
  else none

/-- The read guard: the losing read branch's cell. -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- The exit guard: the fork face that must not grow. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- The exit cell next to the fork `(31, 1, 0)`. -/
def exitPos (final : Bool) : Position 3 := if final then pos 31 2 0 else pos 31 1 1

/-- The station blockers as a list. -/
def occList (b final : Bool) : List (Position 3) := [pos (-1) 1 0, readGuard b, exitGuard final]

/-- **The SELECT driver** on the data `D`. -/
abbrev driver : Driver 3 Label where
  State := Fin D.n
  Sym := Bool × Bool
  step := fun s σ =>
    if h : (D.pick s σ.1 σ.2).2 < D.n then ⟨(D.pick s σ.1 σ.2).2, h⟩ else s
  shift := pos (-32) 0 0
  template := fun s σ =>
    (D.slots σ.1 (D.pick s σ.1 σ.2).1).map
      (D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2))
  first := fun s _ => (pos (-1) 1 1, D.luTile s)
  exit := fun s σ final => D.exitMove final (pos 31 1 0) (D.rowOf s σ.1 σ.2)
  carried := fun _ σ final => {readGuard σ.1, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s σ => decide (D.keyOf (D.pick s σ.1 σ.2).2 ∈ D.liveKeys)

/-! ## The finite facts -/

/-- The zero-origin extent predicate of a station cell (as `counterExtent`). -/
def geomB (p : Position 3) : Bool :=
  decide (-1 ≤ p 0) && decide (p 0 ≤ 31) &&
  (!(decide (p 0 = -1)) || (decide (p 2 ≤ 2) && !(decide (p = pos (-1) 1 0)))) &&
  (!(decide (p 0 = 31)) || decide (p = pos 31 1 0) || decide (6 ≤ p 2))

/-- **The finite facts of a symbolic SELECT stock**, each a closed Boolean
check on the data. -/
structure WF : Prop where
  optLen : D.optTable.length = 2 * D.n
  opts : D.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < D.n)) = true
  complete : D.completeB = true
  optsFun : D.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true
  routes : ∀ b bp final : Bool, D.routeB b bp final (occList b final) (D.slots b bp) = true
  nodup : ∀ b bp final : Bool, (((D.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup
  head : ∀ b bp : Bool, (D.slots b bp).head? = some (pos (-1) 1 1, D.luKind, Mode.plain)
  last : ∀ b bp : Bool, ((D.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0)
  choice : ∀ b bp : Bool, (D.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = D.choiceKind b bp)) = true
  choiceMem : ∀ b bp : Bool, (D.slots b bp).any (fun x => decide (x.2.1 = D.choiceKind b bp)) = true
  luClosed : closedB D.luKind [Sel.s] = true
  geometry : ∀ b bp : Bool, (D.slots b bp).all (fun x => geomB x.1) = true

variable {D}

theorem WF.opts_prop (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    1 ≤ (D.opts s b).length ∧ (D.opts s b).length ≤ 2 ∧ ∀ o ∈ D.opts s b, o.2 < D.n := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  have hmem : D.opts s b ∈ D.optTable := by
    unfold Data.opts
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp hW.opts _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

theorem WF.opts_cases (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    (∃ o, D.opts s b = [o]) ∨ ∃ o₀ o₁, D.opts s b = [o₀, o₁] := by
  obtain ⟨h1, h2, -⟩ := hW.opts_prop s hs b
  rcases hl : D.opts s b with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, l⟩⟩⟩
  · rw [hl] at h1; simp at h1
  · exact Or.inl ⟨o₀, rfl⟩
  · exact Or.inr ⟨o₀, o₁, rfl⟩
  · rw [hl] at h2; simp at h2

theorem WF.pick_mem (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    D.pick s b a ∈ D.opts s b := by
  unfold pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩ <;> rw [ho] <;> cases a <;> simp

theorem WF.rowOf_mem (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    D.rowOf s b a ∈ D.rows :=
  (D.mem_rows _).2 ⟨hs, hW.pick_mem s hs b a⟩

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

theorem WF.slot_mem_stock (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) :
    D.tile x.2.1 (D.rowOf s b a) ∈ D.stock :=
  D.tile_mem_stock _ (hW.rowOf_mem s hs b a) x hx

/-- The launch tile of any row is `LU` of its source. -/
theorem WF.tile_lu (hW : D.WF) (r : Row) : D.tile D.luKind r = D.luTile r.s := by
  unfold luTile
  apply D.closedB_sound D.luKind [Sel.s] hW.luClosed
  rfl

theorem WF.luTile_mem (hW : D.WF) (t : ℕ) (ht : t < D.n) : D.luTile t ∈ D.stock := by
  have hr := hW.rowOf_mem t ht false false
  have hx : ((pos (-1) 1 1, D.luKind, Mode.plain) : Slot) ∈
      D.slots false (D.pick t false false).1 :=
    List.mem_of_mem_head? (hW.head _ _)
  have := D.tile_mem_stock _ hr _ hx
  rwa [hW.tile_lu] at this

/-- The entry set of the choice cell is the set of option tiles. -/
theorem WF.choice_tiles (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) (hc : x.2.2 = Mode.choice) :
    Entry.tiles ((x.1, D.tile x.2.1 (D.rowOf s b a)), D.altOf s b a) = D.choiceTiles s b := by
  have hk : x.2.1 = D.choiceKind b (D.pick s b a).1 := by
    have := List.all_eq_true.mp (hW.choice b (D.pick s b a).1) x hx
    simpa [hc] using this
  rw [hk]
  unfold choiceTiles altOf rowOf pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩
  · rw [ho]; cases a <;> simp [Entry.tiles]
  · rw [ho]
    cases a <;> simp [Entry.tiles] <;> exact Finset.pair_comm _ _

/-! ## The obligations -/

theorem exitMove_fst (final : Bool) (r : Row) :
    (D.exitMove final (pos 31 1 0) r).1 = exitPos final := by
  cases final
  · show nbr (pos 31 1 0) zp = pos 31 1 1; decide
  · show nbr (pos 31 1 0) yp = pos 31 2 0; decide

theorem driver_step_val (hW : D.WF) (s : Fin D.n) (σ : Bool × Bool) :
    (D.driver.step s σ).val = (D.pick s σ.1 σ.2).2 := by
  show (if h : (D.pick s σ.1 σ.2).2 < D.n then (⟨_, h⟩ : Fin D.n) else s).val = _
  rw [dif_pos (hW.pick_lt s s.isLt σ.1 σ.2)]

theorem carried_union_parent (b final : Bool) :
    ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0} : Finset (Position 3)) =
      (occList b final).toFinset := by
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, occList,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  tauto

theorem template_positions (s : Fin D.n) (σ : Bool × Bool) :
    ((D.driver.template s σ).map fun e => e.1.1) =
      (D.slots σ.1 (D.pick s σ.1 σ.2).1).map Prod.fst := by
  show ((D.slots σ.1 _).map (D.slotEntry _ _)).map (fun e => e.1.1) = _
  rw [List.map_map]
  rfl

/-- The per-cell extent of the SELECT templates (the counter's slab). -/
def selectExtent (hW : D.WF) : D.driver.Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [driver, pos]
  extent := by
    intro s σ q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  lo_face := by
    intro s σ q hq hlo
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have := h.1.2
    simp only [slotEntry] at hlo ⊢
    rcases this with h1 | ⟨h2, h3⟩
    · exact absurd hlo h1
    · exact ⟨h2, h3⟩
  hi_face := by
    intro s σ q hq hhi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp (hW.geometry σ.1 _) x hx
    simp only [geomB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have := h.2
    simp only [slotEntry] at hhi ⊢
    rcases this with (h1 | h2) | h3
    · exact absurd hhi h1
    · exact Or.inl h2
    · exact Or.inr h3
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [driver, pos, Position.translate_apply]
    · simp [driver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s σ _
    show -1 ≤ (D.exitMove true (pos 31 1 0) _).1 0 ∧ (D.exitMove true (pos 31 1 0) _).1 0 ≤ 31
    rw [exitMove_fst]
    decide
  exit_lo := by
    intro s σ _ h
    exfalso
    change (D.exitMove true (pos 31 1 0) _).1 0 = -1 at h
    rw [exitMove_fst] at h
    revert h
    decide

/-- **The SELECT driver owes only its checked shapes.**  In every
temperature-one system containing the stock whose other tiles are foreign,
every obligation of the generic pass theorem with declared choices holds. -/
theorem driver_obligations (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S) :
    D.driver.Obligations S (selIndex S) where
  head_first := by
    intro s σ
    show ((D.slots σ.1 _).map (D.slotEntry _ _)).head? = some ((pos (-1) 1 1, D.luTile s), none)
    rw [List.head?_map, hW.head]
    simp [slotEntry, hW.tile_lu, rowOf]
  nodup := by
    intro s σ final _
    rw [template_positions]
    show ((D.slots σ.1 _).map Prod.fst ++ [(D.exitMove final (pos 31 1 0) _).1]).Nodup
    rw [exitMove_fst]
    exact hW.nodup _ _ _
  route := by
    intro s σ final hlive
    obtain ⟨b, a⟩ := σ
    have hs := s.isLt
    have hr := hW.rowOf_mem s hs b a
    have hroute := D.routeB_sound S hS hfor (D.complete_of_completeB hW.complete)
      hW.optsFun_prop b (D.pick s b a).1 final (D.rowOf s b a) hr rfl rfl (D.altOf s b a) hstock
      (by
        intro o' ho'
        apply hstock
        have hr' : (⟨s, b, o'.1, o'.2⟩ : Row) ∈ D.rows := (D.mem_rows _).2 ⟨hs, ho'⟩
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (hW.choiceMem b o'.1)
        have := D.tile_mem_stock _ hr' x hx
        simp only [decide_eq_true_eq] at hxk
        rwa [hxk] at this)
      (by
        intro hf
        have := hlive hf
        simpa [driver, rowOf] using this)
      (by
        intro _
        apply hstock
        exact hW.luTile_mem _ (hW.pick_lt s hs b a))
      (D.slots b (D.pick s b a).1) (occList b final)
      (fun x hx => hstock (hW.slot_mem_stock s hs b a x hx))
      (fun x hx hc => hW.choice_tiles s hs b a x hx hc)
      (hW.routes b (D.pick s b a).1 final)
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots b (D.pick s b a).1).getLast? = some last := by
      have := hW.last b (D.pick s b a).1
      cases h : (D.slots b (D.pick s b a).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last b (D.pick s b a).1
      rw [hlast] at this
      simpa using this
    have h := hroute last hlast
    rw [hlastpos] at h
    show RouteOKC S (selIndex S) ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0}) _
    rw [carried_union_parent]
    exact h
  exit_nonfinal := by
    intro s σ σ'
    show (pos (-1) 1 1, D.luTile (D.driver.step s σ).val) =
      (Position.translate (pos (-32) 0 0) (nbr (pos 31 1 0) zp), D.luTile (D.pick s σ.1 σ.2).2)
    rw [driver_step_val hW]
    congr 1
    decide
  parent_produced := by
    intro s σ σ' final p hp
    simp only [driver, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? = some last := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      cases h : (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      rw [hlast] at this
      simpa using this
    refine ⟨D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) last,
      List.mem_map.mpr ⟨last, List.mem_of_getLast? hlast, rfl⟩, ?_⟩
    show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) last.1
    rw [hlastpos]
    decide
  separated := (selectExtent hW).separated
  exit_separated := (selectExtent hW).exit_separated
  exact := fun _ _ _ _ => exactAt_selIndex S hS _

/-! ## The pass theorem -/

/-- **The SELECT pass with declared choices.**  In every temperature-one
system containing the SELECT stock whose other tiles are foreign, from a pass
cut at any machine state `s` on any word `σ :: w` whose last station is live,
there is a declared run placing exactly the pass schedule (forced at every
cut except the choice cells, where exactly the option tiles are available)
whose endpoint frontier is exactly the declared handoff. -/
theorem select_pass (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S)
    (w : List (Bool × Bool)) (s : Fin D.n) (σ : Bool × Bool) (st : S.State)
    (hlive : D.driver.live (D.driver.lastStation s σ w).1 (D.driver.lastStation s σ w).2 = true)
    (hcut : D.driver.PassCut S st s σ w) :
    ∃ fin, DeclRun S st (D.driver.passSchedule s (σ :: w)) fin ∧
      ∃ fr : EnabledFrontier S fin, fr.moves = {D.driver.finalExit s σ w} :=
  D.driver.pass_declared S (selIndex S) (driver_obligations hW S hS hstock hfor) hτ w s σ st
    hlive hcut

/-! ## The machine run -/

/-- The machine table's run: the state after reading a word of `(bit, act)`
symbols. -/
def tableRun (D : Data) : ℕ → List (Bool × Bool) → ℕ
  | s, [] => s
  | s, σ :: w => tableRun D (D.pick s σ.1 σ.2).2 w

/-- The target of the last station is the table's run of the whole word. -/
theorem lastStation_target (hW : D.WF) :
    ∀ (w : List (Bool × Bool)) (s : Fin D.n) (σ : Bool × Bool),
      (D.pick (D.driver.lastStation s σ w).1 (D.driver.lastStation s σ w).2.1
        (D.driver.lastStation s σ w).2.2).2 = tableRun D s (σ :: w) := by
  intro w
  induction w with
  | nil => intro s σ; rfl
  | cons σ' w ih =>
      intro s σ
      rw [Driver.lastStation, ih]
      simp only [tableRun]
      rw [driver_step_val hW]

/-- **The handoff is the head of the table run's key.**  The declared handoff
of a pass is the head at `(31, 2, 0)` (origin of the last station) of the
reset key of the state the machine table reaches. -/
theorem finalExit_eq (hW : D.WF) (w : List (Bool × Bool)) (s : Fin D.n) (σ : Bool × Bool) :
    D.driver.finalExit s σ w =
      (pos 31 2 0, D.head (D.keyOf (tableRun D s (σ :: w)))) := by
  unfold Driver.finalExit
  show (nbr (pos 31 1 0) yp, D.head (D.keyOf (D.pick _ _ _).2)) = _
  rw [lastStation_target hW]
  exact Prod.ext (show nbr (pos 31 1 0) yp = pos 31 2 0 by decide) rfl

theorem live_last_iff (hW : D.WF) (w : List (Bool × Bool)) (s : Fin D.n) (σ : Bool × Bool) :
    D.driver.live (D.driver.lastStation s σ w).1 (D.driver.lastStation s σ w).2 = true ↔
      D.keyOf (tableRun D s (σ :: w)) ∈ D.liveKeys := by
  show decide (D.keyOf (D.pick _ _ _).2 ∈ D.liveKeys) = true ↔ _
  rw [lastStation_target hW, decide_eq_true_eq]

end Data

#print axioms Data.driver_obligations
#print axioms Data.select_pass
#print axioms Data.finalExit_eq

end Tile.Section4.Round3.PassDriverSelect
