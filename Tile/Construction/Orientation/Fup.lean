/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.RaceRet
import Tile.Construction.Passes.Fup.Contact

/-!
# Orientation cone, FUP rows

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the FUP
rows `k < 7884` of every side `s` with their assigned input
(`Tile.Construction.Passes.Fup.Check.predOf`, turned by the frame of the side).

A source carries the U* membership of its tile and the nonblankness of its input face: every
child named by the family law is a U* tile (hypothesis of the law) whose input face carries the
bond label, so both facts hold for every child without a separate table pass.

`Case s` is the `ConeLaw` clause of one source, with one kind of child outside the block: the
FUP → FAN launch into a FAN tile carrying a framed FAN launch label on the opposite face
(`FanChild`).  `fup_case` translates `Tile.Construction.Passes.Fup.Contact.fup_positive_contact`.

`hinOK`: every FUP label is `c43-r1-FUP…` or `c43-r1-FAN…`
(`Tile.Construction.Passes.Fup.Contact.labelName_split`), byte `7` is `F`, so no FUP face carries a
port label.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fup

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Passes.Fup.Contact (fupTile R fupTile_apply)
open Tile.Construction.Passes.Fup.Check (predOf)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

/-! ## 1. No FUP face carries a port label -/

theorem labelName_byte7 (s : Fin 4) (c : Fin 7888) :
    Tile.Construction.Orientation.RaceRet.byte7OK (Tile.Construction.Passes.Fup.String.labelName s
        c) = true := by
  obtain ⟨H, r, hHr, hH⟩ := Tile.Construction.Passes.Fup.Contact.labelName_split s c
  have h7 : (Tile.Construction.Passes.Fup.String.labelName s c).toList[7]? = some 'F' := by
    rw [hHr, String.toList_append,
      List.getElem?_append_left (by rw [Tile.Construction.Passes.Fup.Contact.head_len hH]; omega)]
    rcases hH with rfl | rfl <;> decide
  unfold Tile.Construction.Orientation.RaceRet.byte7OK
  rw [h7]
  decide

theorem face_not_port (s : Fin 4) (k : ℕ) (d : Direction 3) (l : String)
    (hl : fupTile s k d = some l) : ¬ Tile.Construction.Seed.RootedNative.portP l := by
  rw [fupTile_apply] at hl
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp ha
  have h := Tile.Construction.Orientation.RaceRet.not_port_of_byte7
      (Tile.Construction.Passes.Fup.String.outerFrame s)
    (Tile.Construction.Passes.Fup.String.labelName s c) "" (labelName_byte7 s c)
  rwa [String.append_empty] at h

/-! ## 2. The sources -/

/-- The block sources: FUP rows with an assigned input, a U* tile and a nonblank input. -/
inductive Src where
  | fup (s : Fin 4) (k : ℕ) (hk : k < 7884) (p : Direction 3) (hp : predOf k = some p)
      (hmem : fupTile s k ∈ starInventory.stock) (hin : (fupTile s k (R s p)).isSome = true)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .fup s k _ _ _ _ _ => fupTile s k

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .fup s _ _ p _ _ _ => R s p

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .fup _ _ _ _ _ _ h => h

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .fup s k _ _ _ _ _ => by
      rintro ⟨-, l, hl, hport⟩
      exact face_not_port s k _ l hl hport

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .fup _ _ _ _ _ hmem _ => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 3. The cone case -/

/-- The child outside the block: a FAN tile receiving a framed FAN launch label of side `s`. -/
def FanChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (s s' : Fin 4) (label : String), u ∈ (r5Inventory.family (Fam.fan s')).stock ∧
    u e.opposite = some label ∧
    (label = Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
        s) (Tile.Construction.Passes.Fup.String.fanEven s) ∨
      label = Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s) (Tile.Construction.Passes.Fup.String.fanOdd s))

/-- The `ConeLaw` clause of one source, with the FAN child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ FanChild u e

/-- FUP rows: the successors are FUP rows of the same side on their inputs, or FAN. -/
theorem fup_case (s : Fin 4) (k : ℕ) (hk : k < 7884) (p : Direction 3) (hp : predOf k = some p)
    (hmem : fupTile s k ∈ starInventory.stock) (hin : (fupTile s k (R s p)).isSome = true) :
    Case (.fup s k hk p hp hmem hin) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (fupTile s k)
      u e at hpos
  obtain ⟨label, -, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨p', hp', h⟩ := Tile.Construction.Passes.Fup.Contact.fup_positive_contact s k hk u e hu
      hpos
  rw [hp] at hp'
  cases hp'
  rcases h with ⟨h, -⟩ | ⟨k', q, hk', hq, hx, hd⟩ | ⟨s', l, hfan, -, hl, hlab⟩
  · exact Or.inl h
  · subst hx
    refine Or.inr (Or.inl ⟨.fup s k' hk' q hq hu ?_, rfl, hd⟩)
    rw [← hd, hT]
    rfl
  · exact Or.inr (Or.inr ⟨s, s', l, hfan, hl, hlab⟩)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .fup s k hk p hp hmem hin => fup_case s k hk p hp hmem hin

end Tile.Construction.Orientation.Fup

#print axioms Tile.Construction.Orientation.Fup.face_not_port
#print axioms Tile.Construction.Orientation.Fup.hinOK
#print axioms Tile.Construction.Orientation.Fup.tile_mem
#print axioms Tile.Construction.Orientation.Fup.fup_case
#print axioms Tile.Construction.Orientation.Fup.case

-- Omit this namespace only from Lean 4.33's optional theorem-suggestion index;
-- its exporter exceeds the default recursion depth. All proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "Fup"
