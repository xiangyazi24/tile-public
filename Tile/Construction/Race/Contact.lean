/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Race.RetFibre
import Tile.Construction.Orientation.Projection

/-!
# RACE55: whole-U* positive contact of every serial role, every frame and side

For a RACE55 serial role `r` (bridge apex, claim, RET_START row, AIN0) at outer frame `j` and
side `s`, `X = raceTile j s r`, and any U* stock tile `B` with positive bond on a face `e` of `X`:

* either `e` is `X`'s input face `θ(din r)` (the bond is the forced input), or
* `B` is exactly `X`'s successor and `e.opposite` is the successor's input face.

The successors are: `apex p k → apex p (k+1)` (`k < 54`), `apex p 54 → claim`,
`claim → start 0`, `start k → start (k+1)` (`k < 91`), `start 91 → ain0`, and
`ain0 → fN j s (inventoryTileAt 150)`, the repaired RET row 150 (AIN1), the one RACE55 child
outside the family.  Its own input orientation belongs to the RET family.

The statements have the shape of the earlier draft's `R5StarHeadContacts.source_positive_contact`.
Each is the generic `serial_contact` applied to a receiver-fibre theorem
(`Tile.Construction.Race.ApexFibre.apexEdge_star`, `centre_star`,
`Tile.Construction.Race.RetFibre.climb_star`, `startEdge_star`, `aEntry_star`, `ainEdge0_star`) and
to the geometric link `dout.opposite = din(child)` of the two serial routes.

The fork (`Race55Source.Role.fork`) has three outgoing faces and is not a serial role; the
orientation plan (`docs/r5-orientation-close-plan.md` §2) keeps it outside the forced cone,
since a non-cone producer feeding a cone tile's input face is admissible.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile aIn aOut aInLabel aOutLabel sIn
    sOut
  sInLabel sOutLabel)
open Tile.Construction.Return.Generated (inventoryTileAt)
open Tile.Construction.Return.RetNativeJ (fN)
open Tile.Construction.Race.Labels
open Tile.Construction.Race.ApexFibre
open Tile.Construction.Race.RetFibre
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-! ## The generic serial contact -/

/-- **Generic serial contact.**  If every port of `r` is its input face `din` or its output
`(dout, bout)`, and the U* fibre of `bout` on the successor face `θ(cin)` (with
`dout.opposite = cin`) is at most `child`, then every positive bond of `raceTile j s r` is its
input or is `child` on `θ(cin)`. -/
theorem serial_contact {j s : Fin 4} {r : Role} {din dout cin : Direction 3} {bout : BaseLabel}
    {child : PhysicalTile 3 String}
    (hports : ∀ d b, Race55Source.Port r d b → d = din ∨ (d = dout ∧ b = bout))
    (hlink : dout.opposite = cin)
    (hfib : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (theta j s cin)
      (some (raceLabel j s bout)) ⊆ {child})
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (raceTile j s r) tile e) :
    (e = theta j s din ∧ ∃ label : String, raceTile j s r (theta j s din) = some label ∧
      tile (theta j s din).opposite = some label) ∨
    (tile = child ∧ e.opposite = theta j s cin) := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, theta j s d = e := ⟨_, theta_surjective j s e⟩
  have hX' := hX
  rw [raceTile_theta] at hX'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hX'
  rcases hports d b ((Race55Source.nativeTile_some_iff _ _ _).mp hb) with rfl | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, _, hX, hT⟩
  · right
    have he : (theta j s d).opposite = theta j s cin := by rw [← theta_opposite, hlink]
    refine ⟨?_, he⟩
    rw [he] at hT
    exact Finset.mem_singleton.mp (hfib (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hT⟩))

/-! ## Geometric links of the serial routes -/

theorem apex_link (k : ℕ) (hk : k + 1 < 55) :
    (aOut ⟨k, by omega⟩).opposite = aIn ⟨k + 1, hk⟩ := by
  unfold aOut aIn
  split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | decide | omega

theorem apex54_link : (aOut ⟨54, by omega⟩).opposite = Race55Source.ym := by decide

theorem claim_link : Race55Source.zp.opposite = sIn ⟨0, by omega⟩ := by decide

theorem start_link (k : ℕ) (hk : k < 91) :
    (sOut ⟨k, by omega⟩).opposite = sIn ⟨k + 1, by omega⟩ := by
  unfold sOut sIn
  split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | decide | omega

theorem start91_link : (sOut ⟨91, by omega⟩).opposite = Race55Source.xp := by decide

/-! ## The six serial contacts -/

set_option linter.constructorNameAsVariable false in
/-- **Bridge apex `k < 54`**: the successor is `apex p (k+1)` on its input face. -/
theorem apex_positive_contact (j s : Fin 4) (p : Bool) (k : ℕ) (hk : k + 1 < 55)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (raceTile j s (.apex p ⟨k, by omega⟩)) tile e) :
    (e = theta j s (aIn ⟨k, by omega⟩) ∧ ∃ label : String,
      raceTile j s (.apex p ⟨k, by omega⟩) (theta j s (aIn ⟨k, by omega⟩)) = some label ∧
      tile (theta j s (aIn ⟨k, by omega⟩)).opposite = some label) ∨
    (tile = raceTile j s (.apex p ⟨k + 1, hk⟩) ∧ e.opposite = theta j s (aIn ⟨k + 1, hk⟩)) := by
  refine serial_contact (dout := aOut ⟨k, by omega⟩) (bout := .apexEdge p ⟨k, by omega⟩)
    ?_ (apex_link k hk) ?_ tile e ht hpos
  · intro d b hp
    cases hp with
    | apexIn => exact Or.inl rfl
    | apexOut =>
      right
      refine ⟨rfl, ?_⟩
      unfold aOutLabel
      rw [dif_neg (by simp only [Fin.val_mk]; omega)]
  · rw [← apex_link k hk, theta_opposite]
    exact apexEdge_star j s p k hk

set_option linter.constructorNameAsVariable false in
/-- **Bridge apex `54`**: the successor is the claim on `θ(ym)`. -/
theorem apex54_positive_contact (j s : Fin 4) (p : Bool)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (raceTile j s (.apex p ⟨54, by omega⟩)) tile e) :
    (e = theta j s (aIn ⟨54, by omega⟩) ∧ ∃ label : String,
      raceTile j s (.apex p ⟨54, by omega⟩) (theta j s (aIn ⟨54, by omega⟩)) = some label ∧
      tile (theta j s (aIn ⟨54, by omega⟩)).opposite = some label) ∨
    (tile = raceTile j s .claim ∧ e.opposite = theta j s Race55Source.ym) := by
  refine serial_contact (dout := aOut ⟨54, by omega⟩) (bout := .centre)
    ?_ apex54_link (centre_star j s) tile e ht hpos
  intro d b hp
  cases hp with
  | apexIn => exact Or.inl rfl
  | apexOut => exact Or.inr ⟨rfl, rfl⟩

set_option linter.constructorNameAsVariable false in
/-- **Claim**: the successor is `start 0` on its input face. -/
theorem claim_positive_contact (j s : Fin 4)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (raceTile j s .claim) tile e) :
    (e = theta j s Race55Source.ym ∧ ∃ label : String,
      raceTile j s .claim (theta j s Race55Source.ym) = some label ∧
      tile (theta j s Race55Source.ym).opposite = some label) ∨
    (tile = raceTile j s (.start ⟨0, by omega⟩) ∧ e.opposite = theta j s (sIn ⟨0, by omega⟩)) := by
  refine serial_contact (dout := Race55Source.zp) (bout := .climb) ?_ claim_link ?_ tile e ht hpos
  · intro d b hp
    cases hp with
    | claimIn => exact Or.inl rfl
    | claimOut => exact Or.inr ⟨rfl, rfl⟩
  · rw [← claim_link]
    exact climb_star j s

set_option linter.constructorNameAsVariable false in
/-- **RET_START `k < 91`**: the successor is `start (k+1)` on its input face. -/
theorem start_positive_contact (j s : Fin 4) (k : ℕ) (hk : k < 91)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (raceTile j s (.start ⟨k, by omega⟩)) tile e) :
    (e = theta j s (sIn ⟨k, by omega⟩) ∧ ∃ label : String,
      raceTile j s (.start ⟨k, by omega⟩) (theta j s (sIn ⟨k, by omega⟩)) = some label ∧
      tile (theta j s (sIn ⟨k, by omega⟩)).opposite = some label) ∨
    (tile = raceTile j s (.start ⟨k + 1, by omega⟩) ∧
      e.opposite = theta j s (sIn ⟨k + 1, by omega⟩)) := by
  refine serial_contact (dout := sOut ⟨k, by omega⟩) (bout := .startEdge ⟨k, hk⟩)
    ?_ (start_link k hk) ?_ tile e ht hpos
  · intro d b hp
    cases hp with
    | startIn => exact Or.inl rfl
    | startOut =>
      right
      refine ⟨rfl, ?_⟩
      unfold sOutLabel
      rw [dif_neg (by simp only [Fin.val_mk]; omega)]
  · rw [← start_link k hk]
    exact startEdge_star j s k hk

set_option linter.constructorNameAsVariable false in
/-- **RET_START `91`**: the successor is `ain0` on `θ(xp)`. -/
theorem start91_positive_contact (j s : Fin 4)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (raceTile j s (.start ⟨91, by omega⟩)) tile e) :
    (e = theta j s (sIn ⟨91, by omega⟩) ∧ ∃ label : String,
      raceTile j s (.start ⟨91, by omega⟩) (theta j s (sIn ⟨91, by omega⟩)) = some label ∧
      tile (theta j s (sIn ⟨91, by omega⟩)).opposite = some label) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Race55Source.xp) := by
  refine serial_contact (dout := sOut ⟨91, by omega⟩) (bout := .aEntry)
    ?_ start91_link ?_ tile e ht hpos
  · intro d b hp
    cases hp with
    | startIn => exact Or.inl rfl
    | startOut => exact Or.inr ⟨rfl, rfl⟩
  · rw [← start91_link]
    exact aEntry_star j s

set_option linter.constructorNameAsVariable false in
/-- **AIN0**: the successor is the repaired RET row 150 on `θ(xp)`. -/
theorem ain0_positive_contact (j s : Fin 4)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (raceTile j s .ain0) tile e) :
    (e = theta j s Race55Source.xp ∧ ∃ label : String,
      raceTile j s .ain0 (theta j s Race55Source.xp) = some label ∧
      tile (theta j s Race55Source.xp).opposite = some label) ∨
    (tile = fN j s (inventoryTileAt 150) ∧ e.opposite = theta j s Race55Source.xp) := by
  refine serial_contact (dout := Race55Source.xm) (bout := .ainEdge0) ?_ (by decide) ?_
    tile e ht hpos
  · intro d b hp
    cases hp with
    | ainIn => exact Or.inl rfl
    | ainOut => exact Or.inr ⟨rfl, rfl⟩
  · have h : Race55Source.xp = Race55Source.xm.opposite := by decide
    rw [h]
    exact ainEdge0_star j s

end Tile.Construction.Race.Contact

#print axioms Tile.Construction.Race.Contact.serial_contact
#print axioms Tile.Construction.Race.Contact.apex_positive_contact
#print axioms Tile.Construction.Race.Contact.apex54_positive_contact
#print axioms Tile.Construction.Race.Contact.claim_positive_contact
#print axioms Tile.Construction.Race.Contact.start_positive_contact
#print axioms Tile.Construction.Race.Contact.start91_positive_contact
#print axioms Tile.Construction.Race.Contact.ain0_positive_contact
