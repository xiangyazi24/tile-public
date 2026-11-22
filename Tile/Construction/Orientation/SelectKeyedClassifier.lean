/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedRoles
import Tile.Construction.Orientation.SelectFibre

/-!
# Actual installed receivers of any nonlaunch keyed port

The source constructor supplies its BF namespace directly. The actual
inventory union supplies even, odd, keyed and foreign provenance, retaining
raw spelling equality and full physical tile identity. No spelling inverse,
receiver closure, reachability condition or Valid field is assumed.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select (Label PTile)
open Tile.Construction.Family.SelectSpelling (spell)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Fibres (render_face_opp)
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF
    cbp_face_class)
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)
open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def queryLabel (k : Fin 4) (parity : Bool) (key : Key) (p : Port) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)

/-- No foreign BF census label has the edge/reset stem of a nonlaunch
keyed Port. Only the literal second tail character is inspected. -/
theorem nonlaunch_not_foreign (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) (e : Direction 3) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF e (queryLabel k parity key p) := by
  rintro ⟨d, frame, tail, htail, heq, _⟩
  have ht : ∃ rest : List Char, tail.toList = ':' :: 'n' :: rest := by
    rcases Tile.Construction.Orientation.CertSelNativeProved.bfTails_cases tail htail with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl⟩
  obtain ⟨rest, ht⟩ := ht
  obtain ⟨ck, hk⟩ := Tile.Construction.Select.StoreSpelling.toString_fin4 k
  obtain ⟨cd, hd⟩ := Tile.Construction.Select.StoreSpelling.toString_fin4 d
  have hs : ∀ t : String, toString t = t := fun _ => rfl
  have hchars := congrArg String.toList heq
  simp only [queryLabel, Tile.Construction.Frames.Frozen.label, String.toList_append,
    List.append_assoc, ht] at hchars
  cases p
  case launch => exact hp rfl
  all_goals
    simp [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.stem, hs, String.toList_append,
      List.append_assoc, hk, hd] at hchars

/-- Exact full-tile provenance of all four actual inventory alternatives. -/
def Receiver (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (e : Direction 3) (u : PhysicalTile 3 String) : Prop :=
  (∃ s ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ l : Label,
    s e.opposite = some l ∧
    Tile.Construction.Family.SelectSpelling.spell k (false, l) =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderSelect k false s) ∨
  (∃ s ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock, ∃ l : Label,
    s e.opposite = some l ∧
    Tile.Construction.Family.SelectSpelling.spell k (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderSelect k true s) ∨
  (∃ (idx : Index) (q : Port),
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e.opposite = some q ∧
    Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key q =
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ∧
    u = renderKeyed k idx) ∨
  (∃ f : Tile.Construction.Labels.Inventory.Fam, (∀ s, f ≠ .cbp s) ∧
    u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock ∧
    Tile.Construction.Labels.BFNamespaceCensus.ForeignBF (σk k e).opposite
        (queryLabel k parity key p))

/-- The query is the actual source face after the installed CBP frame. -/
theorem rendered_face (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p) :
    renderKeyed k idx (σk k e) = some (queryLabel k idx.parity idx.key p) := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e).map
    (Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) = _
  rw [h] <;> rfl

end Tile.Construction.Orientation.SelectKeyedClassifier

#print axioms Tile.Construction.Orientation.SelectKeyedClassifier.nonlaunch_not_foreign
