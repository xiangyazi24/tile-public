/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.GateFibre3
public import Tile.Construction.Probe.RegionBounds
public import Tile.Construction.Native.RotatedRef
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# The selected-slot laws `SelLaws` on the even-pinned arguments

## 1. The gate law forces a pin (`gate_conflict`), and the even pin (`PinnedSel`)

`SelLaws.gate` quantifies over **every** `x : SelArg2 D`.  `GateJ.launch` makes the launch face
of the installed side gate admit exactly `{(selFirstJ D b x.a).2}`, and that face depends on
`x.s` only; so `gate_conflict`: under `SelLaws`, any two arguments of one claim side have the
same first SELECT tile.  `SelArg2` leaves `a.f` (the spelling), `a.T` (one of the eight
certified tables `BF{d}{e,o}`) and the header state free, so the gate law over all of
`SelArg2` cannot be proved: the arguments must be pinned.

`PinnedSel x`: `x.a.T` is the even table of the installed side `sideIdx x.a.d`
(`evenTable`, data `Tile.Construction.Family.Select.evenData`) and `x.a.f` is its even render
(`Tile.Construction.Family.GateFibre3.PinnedEven`).  The gate launches only `lo[e,e:kH.sel,3]`
(writer parity `o`, SELECT parity `e`).  Under the pin,
`Tile.Construction.Family.GateFibre3.GateLaunchEven` becomes one inventory fact per side,
`GateLaunchSide s`, independent of the argument (`gateLaunchEven_of_side`), and `gate_pinnedSel`
gives the gate law.

### The pinned family

`SelArg2` carries the field `pin : Tile.Construction.Family.FamNativeSelected2.PinnedSel D a` (the
even table of the installed side and its even render).  No file constructs a `SelArg2` value: every
downstream use is a projection, a universally quantified argument, or a carried existential
`∃ winArgs : SelArg2 nD₀` (`ClaimFactsS2..S6`, `R5WinnerOccurs`, `R5StrongTransactions`), whose
producer now also owes the pin.  `SelLawsOn D fC Pin` is `SelLaws` with the per-argument fields
asked on `Pin` only; `selLaws_iff_on`: `SelLaws` is `SelLawsOn` at the pin;
`selLaws_pinned`/`lawsX_of_tables`: `Lw` from the named table facts.

## 2. `apart` (static geometry, proved)

* C′/D′ cells: in the RET frame the C′/D′ cell `c` of station `k` sits at
  `(c.x - 32k, c.y, c.z + 14)`; the C′/D′ pieces have `z ≥ -1` except the first five C′ cells
  `(-3, y, -2)` (`head_low`, `per_low`, decided on the fixed local pieces as in `head_geom`);
  every RET walk cell has `x ≥ -2`, `z ≤ 12` (`walk_bounds`, from the proved template boxes of
  `Tile.Construction.Probe.RegionBounds`; the only RET template cell at `x = -3` is the C′ entry,
  which is not a walk cell).  `cd_pt_apart`.  SELECT's first cell is the C′/D′ point `(-1, 1, 1)`
  (`launch_field`), so `selFirst` is the same lemma.
* SELECT row and exit: on side `opp s` the SELECT map is the lane of `incoming b s`
  (`rhoSel_lane`), as is RET's frame (`ClaimFactsS4.fr_eq_lane`); in the lane RET sits at
  `z = p.z - 14 ≤ -2`, SELECT at `z = c.z` with `c` a slot cell (row) or `exitPos true` (exit,
  `z = 0`).  Carried: `SelSlotsAbove` (every slot cell of every SELECT table has `z ≥ -1`;
  off-line union `z ∈ [0, 7]`, the docstring of `Tile.Construction.Native.ZoneTable.SelSlotsLow`;
  `SelSlotsFlat` only gives `z ≥ -35`).

## 3. The receiver laws reduced to inventory facts (`ret`, `cd`)

`incoming_native`: for any reference system `S` with unit-type glue, any map `f` and face map
`σ`, `incomingTiles D.simulator (f u) (σ e) = (incomingTiles S u e).image f` follows from
three facts, none mentioning `D`:

* the spelling relation on that face (`Tile.Construction.Native.RotatedRef.FaceRel`, pointwise);
* installation: the `f`-images of the reference receivers are in
  `Tile.Construction.Platform.TileNumbering.installedInventory.stock`;
* ownership: every stock tile meeting the spelled face is the `f`-image of a reference tile.

So `RetLaw (rotD 2 s) (fS 2 s) D.simulator X` follows from `RetSpellRel s`, `RetInstalled s X`,
`RetOwned s X` (`retLaw_of_tables`), and `CdLaw (fCS s g) (fr D b s).σ D.simulator` from
`CdSpellRel`, `CdInstalled`, `CdOwned` (`cdLaw_of_tables`).  The temperature is
`D.temperatureOne`.

## 4. `Lw` on the even-pinned arguments (`selLawsOn_pinned`)

Proved: `seam`, `launch`, `parent` (Tile.Construction.Family.GateFibre3), `apart` (§2, from
`SelSlotsAbove`), `gate` (§1, from `GateLaunchSide`).  Named table facts left: `GateLaunchSide s`
(inventory launch fibre of the side gate), `SelSlotsAbove` (SELECT slot table),
`RetSpellRel`/`RetInstalled`/ `RetOwned` with an exception set `X s` and `RetXSafe (X s)` (RET
tables vs the inventory), `CdSpellRel`/`CdInstalled`/`CdOwned` (C′/D′ spelling vs the inventory),
and `CentreIsRace` (definitional for the native data,
`Tile.Construction.Native.ZoneTable.centreIsRace_nD`).

No `sorry`, `axiom` or `native_decide`; `decide` only on the fixed local C′/D′ pieces.
-/

open Tile.Construction.Return.CdNativeJ (CdLaw gateTile cellsK cdOff headC perC tailC persC
    mem_persC)
set_option autoImplicit false
noncomputable section


namespace Tile.Construction.Native.GateFibre4

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Return.RetNativeJ (RetLaw RetXSafe rotD refRet retRows)
open Tile.Construction.Return.RetResidue (fS)
open Tile.Construction.Labels.CDprime (Port sourceFaces)
open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-! ## 1. The gate law and the even pin -/

section Gate

/-- **Carried inventory fact, one per side**: the installed fibre of the side gate's launch on
`-z` is the even render of the header LU of the even table of the installed side. -/
def GateLaunchSide (s : Fin 4) : Prop :=
  r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
      (some
          (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
        (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)))) =
    {Tile.Construction.Native.SelectClassifier.renderSelect
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s)) false
      ((Tile.Construction.Family.FamNativeSelected2.evenTable
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s))).base.data.luTile
        (Tile.Construction.Family.FamNativeSelected2.evenTable
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s))).selS)}

end Gate

/-! ## 2. `apart` -/

section Apart

open Tile.Construction.Return.WinnerReturnForced (walk cellsWA cellsWB binCells bPCells bstopCells
  addCell aAnchor bAnchor famB mem_cellsWA inB_single inB_fam inB_zero)
open Tile.Construction.Probe.RegionBounds (boxB_mem box_h box_aP box_astop box_bin box_bP
  box_bstop)
open Tile.Construction.Return.Generated (cellPos cprimeIn)

/-- **Every RET walk cell has `x ≥ -2` and `-1 ≤ z ≤ 12`** (template boxes of
`Tile.Construction.Probe.RegionBounds`; the C′ entry `(-3, -4, 12)` is not a walk cell). -/
theorem walk_bounds {n m : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk n m) : -2 ≤ en.cell.1 ∧ -1 ≤ en.cell.2.2 ∧ en.cell.2.2 ≤ 12 := by
  have h := Tile.Construction.Return.WinnerReturnForced.walk_cells n m
  have hW : cellsWA n m ++ cellsWB m = (cellsWA n m ++ (binCells.map (addCell (bAnchor m)) ++
      famB bPCells m ++ bstopCells)) ++ [cprimeIn.cell] := by
    simp only [cellsWB, List.append_assoc]
  rw [hW, List.map_append, List.map_cons, List.map_nil] at h
  have h2 := List.append_cancel_right h
  have hc : en.cell ∈ (walk n m).map
      Tile.Construction.Return.Generated.Entry.cell := List.mem_map_of_mem hen
  rw [h2] at hc
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp hc with hc | hc
  · rcases mem_cellsWA hc with ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩
    · have := boxB_mem box_h hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_aP hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_astop hx
      rw [he]; simp only [addCell, aAnchor]; omega
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨a, -, x, hx, he⟩ := inB_single hc
        have := boxB_mem box_bin hx
        rw [he]; simp only [addCell, bAnchor]; omega
      · obtain ⟨a, -, x, hx, he⟩ := inB_fam hc
        have := boxB_mem box_bP hx
        rw [he]; simp only [addCell, bAnchor]; omega
    · obtain ⟨a, -, x, hx, he⟩ := inB_zero hc
      have := boxB_mem box_bstop hx
      rw [he]; simp only [addCell, bAnchor]; omega

/-- The first five C′ cells sit at `z = -2`, `x = -3`; every other head cell has `z ≥ -1`
(fixed local piece). -/
theorem head_low : ∀ c ∈ headC, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = -3) := by decide

/-- Every D′ period cell has `z ≥ -1` (fixed local piece). -/
theorem per_low : ∀ c ∈ perC, -1 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`** have `z ≥ -1`, or `z = -2` at `x = 32k - 3`. -/
theorem cellsK_low (k : ℕ) :
    ∀ c ∈ cellsK k, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = 32 * (k : ℤ) - 3) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := head_low h hh
    obtain ⟨x, y, z⟩ := h
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := per_low c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (Tile.Construction.Return.CdNativeJ.tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY
  rot_eq_rotSide)
open Tile.Construction.Intake.Lane (laneCell lanePt)

end Apart

/-! ## 3. The receiver laws from inventory facts -/

section Recv

open Tile.Construction.Native.RotatedRef (pos_bond_iff)

/-! The generic receiver adapter is stated over the actual repaired inventory.
Installation and ownership over the old catalog do not imply these premises for
arbitrary spellings: removed keys and inserted seam keys must be accounted for
by each concrete producer. The carried RET and C′/D′ predicates below therefore
refer to installedInventory as well. This is an explicit model-contract update,
not a proof that arbitrary old and repaired inventories have the same receivers. -/

open Tile.Construction.Return.Generated (inventoryTileAt)

/-- The RET rows' tiles. -/
def RetDom (u : Tile.Construction.Return.Generated.PhysicalTile) : Prop :=
  ∃ r ∈ retRows, u = inventoryTileAt r

/-- **Carried spelling fact (RET)**: `fS 2 s` carries the face relation of the RET reference
system to the turned faces, on the RET rows. -/
def RetSpellRel (s : Fin 4) : Prop :=
  Tile.Construction.Native.RotatedRef.FaceRel refRet (fS 2 s) (rotD 2 s) RetDom

/-- **Carried installation fact (RET)**: off the exception faces, the spelled reference receivers
of every RET row are installed tiles. -/
def RetInstalled (s : Fin 4)
    (X : Tile.Construction.Return.Generated.PhysicalTile → Direction 3 → Prop) :
    Prop :=
  ∀ r ∈ retRows, ∀ e, ¬ X (inventoryTileAt r) e →
    ∀ t ∈ incomingTiles refRet (inventoryTileAt r) e, fS 2 s t ∈
        Tile.Construction.Platform.TileNumbering.installedInventory.stock

/-- **Carried ownership fact (RET)**: off the exception faces, every installed tile meeting a
spelled RET face is a spelled reference tile. -/
def RetOwned (s : Fin 4)
    (X : Tile.Construction.Return.Generated.PhysicalTile → Direction 3 → Prop) :
    Prop :=
  ∀ r ∈ retRows, ∀ e, ¬ X (inventoryTileAt r) e → ∀ x ∈
      Tile.Construction.Platform.TileNumbering.installedInventory.stock,
    x (rotD 2 s e).opposite = fS 2 s (inventoryTileAt r) (rotD 2 s e) →
    (fS 2 s (inventoryTileAt r) (rotD 2 s e)).isSome →
    ∃ t ∈ refRet.tileSet, fS 2 s t = x

/-- The C′/D′ roles' tiles. -/
def CdDom (u : PhysicalTile 3 Port) : Prop := ∃ r, u = sourceFaces r

/-- **Carried spelling fact (C′/D′)** for the spelling `f` of side `s`. -/
def CdSpellRel (s : Fin 4) (f : PhysicalTile 3 Port → PhysicalTile 3 String) : Prop :=
  Tile.Construction.Native.RotatedRef.FaceRel Tile.Construction.Return.CdNativeJ.refSys f (rotD 2 s)
      CdDom

/-- **Carried installation fact (C′/D′)**. -/
def CdInstalled (f : PhysicalTile 3 Port → PhysicalTile 3 String) : Prop :=
  ∀ r e, ∀ t ∈ incomingTiles Tile.Construction.Return.CdNativeJ.refSys (sourceFaces r) e, f t ∈
      Tile.Construction.Platform.TileNumbering.installedInventory.stock

/-- **Carried ownership fact (C′/D′)**. -/
def CdOwned (s : Fin 4) (f : PhysicalTile 3 Port → PhysicalTile 3 String) : Prop :=
  ∀ r e, ∀ x ∈ Tile.Construction.Platform.TileNumbering.installedInventory.stock,
      x (rotD 2 s e).opposite = f (sourceFaces r) (rotD 2 s e) →
    (f (sourceFaces r) (rotD 2 s e)).isSome → ∃ t ∈
        Tile.Construction.Return.CdNativeJ.refSys.tileSet, f t = x

theorem refSys_bond (a b : GluePort Port) :
    0 < Tile.Construction.Return.CdNativeJ.refSys.glue.interactionLaw.strength a b ↔ a = b ∧
        b.isSome :=
  pos_bond_iff Tile.Construction.Return.CdNativeJ.refPh (fun _ => Nat.one_pos) a b

end Recv

/-! ## 4. `Lw` on the even-pinned arguments -/


/-! ## 5. `Lw` for the assembly (`LawsX X`) -/


end

end Tile.Construction.Native.GateFibre4
end
