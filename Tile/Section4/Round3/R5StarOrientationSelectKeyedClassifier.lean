/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles
import Tile.Section4.Round3.R5StarOrientationSelectFibre

/-!
# Actual installed receivers of any nonlaunch keyed port

The source constructor supplies its BF namespace directly. The actual
inventory union supplies even, odd, keyed and foreign provenance, retaining
raw spelling equality and full physical tile identity. No spelling inverse,
receiver closure, reachability condition or Valid field is assumed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect (Label PTile)
open FamilySelectSpelling (spell)
open R5NativeSelectClassifier (renderSelect)
open R5SelectFibres (render_face_opp)
open R5SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF cbp_face_class)
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open FamilySelectKeyedRouteStructural (Key Port Index)
open DelayDepositRepairStock

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

def queryLabel (k : Fin 4) (parity : Bool) (key : Key) (p : Port) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex k)
    (FamilySelectKeyedRouteStructural.spell k parity key p)

/-- No foreign BF census label has the edge/reset stem of a nonlaunch
keyed Port. Only the literal second tail character is inspected. -/
theorem nonlaunch_not_foreign (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) (e : Direction 3) :
    ¬ R5BFNamespaceCensus.ForeignBF e (queryLabel k parity key p) := by
  rintro ⟨d, frame, tail, htail, heq, _⟩
  have ht : ∃ rest : List Char, tail.toList = ':' :: 'n' :: rest := by
    rcases R5CertSelNativeProved.bfTails_cases tail htail with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl⟩
  obtain ⟨rest, ht⟩ := ht
  obtain ⟨ck, hk⟩ := SelectStoreSpelling.toString_fin4 k
  obtain ⟨cd, hd⟩ := SelectStoreSpelling.toString_fin4 d
  have hs : ∀ t : String, toString t = t := fun _ => rfl
  have hchars := congrArg String.toList heq
  simp only [queryLabel, FrozenFrames.label, String.toList_append,
    List.append_assoc, ht] at hchars
  cases p
  case launch => exact hp rfl
  all_goals
    simp [FamilySelectKeyedRouteStructural.spell,
      FamilySelectKeyedRouteStructural.stem, hs, String.toList_append,
      List.append_assoc, hk, hd] at hchars

/-- Exact full-tile provenance of all four actual inventory alternatives. -/
def Receiver (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (e : Direction 3) (u : PhysicalTile 3 String) : Prop :=
  (∃ s ∈ (FamilySelect.evenData k).stock, ∃ l : Label,
    s e.opposite = some l ∧
    FamilySelectSpelling.spell k (false, l) =
      FamilySelectKeyedRouteStructural.spell k parity key p ∧
    u = renderSelect k false s) ∨
  (∃ s ∈ (FamilySelect.oddData k).elbow.stock, ∃ l : Label,
    s e.opposite = some l ∧
    FamilySelectSpelling.spell k (true, l) =
      FamilySelectKeyedRouteStructural.spell k parity key p ∧
    u = renderSelect k true s) ∨
  (∃ (idx : Index) (q : Port),
    FamilySelectKeyedRouteStructural.sourceFaces idx.role e.opposite = some q ∧
    FamilySelectKeyedRouteStructural.spell k idx.parity idx.key q =
      FamilySelectKeyedRouteStructural.spell k parity key p ∧
    u = renderKeyed k idx) ∨
  (∃ f : R5Inventory.Fam, (∀ s, f ≠ .cbp s) ∧
    u ∈ (R5Inventory.r5Inventory.family f).stock ∧
    R5BFNamespaceCensus.ForeignBF (σk k e).opposite (queryLabel k parity key p))

/-- Every actual old-inventory receiver of a nonlaunch keyed spelling has
source provenance. Census facts are discharged by existing source theorems. -/
theorem receiver_U0 (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hp : p ≠ .launch) (e : Direction 3) (u : PhysicalTile 3 String)
    (hu : u ∈ R5Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (queryLabel k parity key p)) :
    Receiver k parity key p e u := by
  have hLd : DigitBF k (queryLabel k parity key p) :=
    (R5StarOrientationSelectKeyedRoles.nonlaunch_digitBF k parity key p hp).append _
  obtain ⟨fam, hfam⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := u)).1 hu
  by_cases hf : ∃ k', fam = .cbp k'
  · obtain ⟨k', rfl⟩ := hf
    by_cases hk : k' = k
    · subst hk
      have hfam' : u ∈ (FamilySelect.physicalFamily k').stock := hfam
      have hfam'' := hfam'
      rw [FamilySelect.stock_physicalFamily] at hfam''
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
      rw [FamilySelect.stringFamily, Family.stock_union, Finset.mem_union] at hv
      rcases hv with hv | hv
      · rw [FamilySelect.stationStringFamily, Family.stock_lift, FamilySelect.cbp_data,
          CBPElbow.stock_cbpFamily] at hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_union.mp hw with hw | hw
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k' false s' :=
            (render_eq k' s').symm
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          have hsp := FrozenFrames.label_injective _ hL'
          exact Or.inl ⟨s', hs', l', hl', hsp, rfl⟩
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k' true s' := by
            rw [liftTile_comp] <;> rfl
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          exact Or.inr (Or.inl ⟨s', hs', l', hl', FrozenFrames.label_injective _ hL', rfl⟩)
      · obtain ⟨idx, hidx⟩ := Family.mem_stock.mp hv
        subst hidx
        rw [σk_opp, FrozenFrames.tile_apply, σk_symm] at hul
        change ((FamilySelectKeyedRouteStructural.sourceFaces idx.role e.opposite).map
          (FamilySelectKeyedRouteStructural.spell k' idx.parity idx.key)).map
          (FrozenFrames.label (CBPElbow.cbpFrameIndex k')) = some (queryLabel k' parity key p) at hul
        obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
        obtain ⟨pt, hpt, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact Or.inr (Or.inr (Or.inl ⟨idx, pt, hpt,
          FrozenFrames.label_injective _ hL', rfl⟩))
    · exfalso
      obtain ⟨i, rfl⟩ := Family.mem_stock.mp hfam
      rcases cbp_face_class R5CodebookPremisesProved.cbpCodebookNamespaced k' i _ _ hul with h1 | h1
      · exact hk (h1.inj hLd)
      · exact h1.not_BFNs hLd.BFNs
  · have hne : ∀ s, fam ≠ .cbp s := fun s h => hf ⟨s, h⟩
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hfam
    have hbf : R5BFNamespaceCensus.BFNs (queryLabel k parity key p) := hLd.BFNs
    exact Or.inr (Or.inr (Or.inr ⟨fam, hne, hfam,
      R5BFNamespaceCensus.bf_census R5CodebookPremisesProved.q6eCodebookBF R5CodebookPremisesProved.retCodebookBF fam hne i _ _ hul hbf⟩))

/-- The query is the actual source face after the installed CBP frame. -/
theorem rendered_face (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : FamilySelectKeyedRouteStructural.sourceFaces idx.role e = some p) :
    renderKeyed k idx (σk k e) = some (queryLabel k idx.parity idx.key p) := by
  rw [renderKeyed, FrozenFrames.tile_apply, σk_symm]
  change ((FamilySelectKeyedRouteStructural.sourceFaces idx.role e).map
    (FamilySelectKeyedRouteStructural.spell k idx.parity idx.key)).map
    (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) = _
  rw [h] <;> rfl

private def reference (k : Fin 4) (idx : Index) : System 3 String :=
  TravelTdnJ.oneTileSystem R5Platform.glue P5SeamRepair.r5InventorySeam.stock
    (renderKeyed k idx) (R5StarOrientationSelectKeyedRoles.member_U5 k idx)

/-- Exact whole-U* receiver fibre at any actual nonlaunch keyed face.
The subtraction E is retained; no unsupported old-receiver survival claim
or source-family closure premise is introduced. -/
theorem nonlaunch_star_fibre (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (hp : p ≠ .launch)
    (h : FamilySelectKeyedRouteStructural.sourceFaces idx.role e = some p) :
    starInventory.fibre (σk k e).opposite
      (some (queryLabel k idx.parity idx.key p)) =
      R5Inventory.r5Inventory.fibre (σk k e).opposite
        (some (queryLabel k idx.parity idx.key p)) \ E := by
  have hface := rendered_face k idx e p h
  have hbf : R5BFNamespaceCensus.BFNs (queryLabel k idx.parity idx.key p) :=
    ((R5StarOrientationSelectKeyedRoles.nonlaunch_digitBF
      k idx.parity idx.key p hp).append _).BFNs
  have h5 := P5SeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    (reference k idx) rfl (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface
  have h0 := R5SelExhaustion.installed_incoming_eq_oldFibre (reference k idx) rfl
    (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface hbf
  have hU5 := h5.symm.trans h0
  rw [DelayDepositRepairFibres.star_fibre, hU5,
    R5StarOrientationSelectFibre.new_fibre_empty_of_cbp_owned k (renderKeyed k idx)
      (R5StarOrientationSelectKeyedFibre.keyed_owning k idx) (σk k e)
      (queryLabel k idx.parity idx.key p) hface, Finset.union_empty]

/-- The classifier applies to every actual whole-U* matching tile, including
all physical aliases. Only actual source-face and contact data are premises. -/
theorem receiver_star (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (hp : p ≠ .launch)
    (h : FamilySelectKeyedRouteStructural.sourceFaces idx.role e = some p)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hul : u (σk k e).opposite = some (queryLabel k idx.parity idx.key p)) :
    Receiver k idx.parity idx.key p e u := by
  have hf : u ∈ starInventory.fibre (σk k e).opposite
      (some (queryLabel k idx.parity idx.key p)) := Inventory.mem_fibre.mpr ⟨hu, hul⟩
  rw [nonlaunch_star_fibre k idx e p hp h] at hf
  have hold : u ∈ R5Inventory.r5Inventory.stock :=
    (Inventory.mem_fibre.mp (Finset.mem_sdiff.mp hf).1).1
  exact receiver_U0 k idx.parity idx.key p hp e u hold hul

end Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier.nonlaunch_not_foreign
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier.nonlaunch_star_fibre
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier.receiver_star
