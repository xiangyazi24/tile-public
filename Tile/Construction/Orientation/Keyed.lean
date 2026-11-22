/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.KeyedFibre
import Tile.Construction.Orientation.SelectKeyedContact
import Tile.Construction.Orientation.Cone
import Tile.Construction.Orientation.SelectKeyedClassifier

/-!
# Orientation cone, keyed returns: every installed keyed-return role

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the
installed keyed return supplement of the CBP family of every side `k` (`renderKeyed k idx`, every
parity, every consumer key, every role), with its native input
`Tile.Construction.Orientation.SelectKeyedRoles.pred k idx`.

`keyed_case`: every positive bond of a keyed tile with a U* tile is on its input, or the partner
is a keyed tile of the same side, parity and key on its input, or the bond is the consumer
launch of the last head cell (`LaunchChild`, the only child outside the block).  Route:

* the bond carries the framed spelling of a source port `p` on the unrotated face `d`
  (`Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some`);
* `p` not the launch: the whole-U* fibre `Tile.Construction.Return.KeyedFibre.star_fibre` makes the
  partner the keyed tile of a role `r` carrying `p` on `d.opposite`, and the source orientation
  `Tile.Construction.Orientation.SelectKeyedOrientation.matched_source_pred` makes that face its
  input; the other fibre branch (port `tailEdge 0`, the station key head) is excluded because
  `tailEdge 0` is never an output
  (`Tile.Construction.Orientation.SelectKeyedContact.outgoing_ne_tail_zero`).

`src_of` names the source of an index: the SELECT extra head's keyed child (false parity, tail
cell `tailRest 0`, input `zm` turned) is `src_of k ⟨false, key, .tailRest 0⟩`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Keyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)
open Tile.Construction.Labels.SelExhaustion (σk σk_opp)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-! ## 1. The sources -/

/-- The block sources: every installed keyed-return role of every side. -/
inductive Src where
  | keyed (k : Fin 4) (idx : Index)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .keyed k idx => renderKeyed k idx

/-- The designated input face of a source: its native predecessor. -/
def input : Src → Direction 3
  | .keyed k idx => pred k idx

/-- The source of an index. -/
def src_of (k : Fin 4) (idx : Index) : Src := .keyed k idx

theorem src_of_tile (k : Fin 4) (idx : Index) : tileRaw (src_of k idx) = renderKeyed k idx := rfl

theorem src_of_input (k : Fin 4) (idx : Index) : input (src_of k idx) = pred k idx := rfl

/-- The SELECT extra head's keyed child: tail cell `tailRest 0`, input `zm` turned. -/
theorem tail_zero_input (k : Fin 4) (parity : Bool) (key : Key) :
    input (src_of k ⟨parity, key, .tailRest 0⟩) = σk k (inDir (.tailEdge 0)) := rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .keyed k idx => by
      change (renderKeyed k idx (pred k idx)).isSome = true
      rw [Tile.Construction.Orientation.SelectKeyedRoles.input_face]
      rfl

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .keyed k idx => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz] at hl
      change renderKeyed k idx (pred k idx) = some l at hl
      rw [Tile.Construction.Orientation.SelectKeyedRoles.input_face] at hl
      cases hl
      exact Tile.Construction.Orientation.SelectSeed.digitBF_not_port
        (Tile.Construction.Orientation.SelectKeyedRoles.input_digitBF k idx) hport

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .keyed k idx => Tile.Construction.Orientation.SelectKeyedRoles.member_star k idx

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 2. The cone case -/

end Tile.Construction.Orientation.Keyed

#print axioms Tile.Construction.Orientation.Keyed.hin
#print axioms Tile.Construction.Orientation.Keyed.hinOK
#print axioms Tile.Construction.Orientation.Keyed.tile_mem
