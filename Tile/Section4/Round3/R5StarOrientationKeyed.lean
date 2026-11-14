/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarKeyedFibre
import Tile.Section4.Round3.R5StarOrientationSelectKeyedContact
import Tile.Section4.Round3.R5StarOrientationCone
import Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier

/-!
# Orientation cone, keyed returns: every installed keyed-return role

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`): the installed keyed
return supplement of the CBP family of every side `k` (`renderKeyed k idx`, every parity, every
consumer key, every role), with its native input `R5StarOrientationSelectKeyedRoles.pred k idx`.

`keyed_case`: every positive bond of a keyed tile with a U* tile is on its input, or the partner
is a keyed tile of the same side, parity and key on its input, or the bond is the consumer
launch of the last head cell (`LaunchChild`, the only child outside the block).  Route:

* the bond carries the framed spelling of a source port `p` on the unrotated face `d`
  (`R5StarOrientationSelectKeyedContact.rendered_face_some`);
* `p` not the launch: the whole-U* fibre `R5StarKeyedFibre.star_fibre` makes the partner the
  keyed tile of a role `r` carrying `p` on `d.opposite`, and the source orientation
  `R5StarOrientationSelectKeyedOrientation.matched_source_pred` makes that face its input; the
  other fibre branch (port `tailEdge 0`, the station key head) is excluded because `tailEdge 0` is
  never an output (`R5StarOrientationSelectKeyedContact.outgoing_ne_tail_zero`).

`src_of` names the source of an index: the SELECT extra head's keyed child (false parity, tail
cell `tailRest 0`, input `zm` turned) is `src_of k ⟨false, key, .tailRest 0⟩`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationKeyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural (Key Port Role Index sourceFaces)
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationSelectKeyedRoles (inputPort pred)
open R5SelExhaustion (σk σk_opp)
open R5OutBtermLiftJ (inDir)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N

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
      rw [R5StarOrientationSelectKeyedRoles.input_face]
      rfl

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .keyed k idx => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz] at hl
      change renderKeyed k idx (pred k idx) = some l at hl
      rw [R5StarOrientationSelectKeyedRoles.input_face] at hl
      cases hl
      exact R5StarOrientationSelectSeed.digitBF_not_port
        (R5StarOrientationSelectKeyedRoles.input_digitBF k idx) hport

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .keyed k idx => R5StarOrientationSelectKeyedRoles.member_star k idx

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 2. The cone case -/

/-- The child outside the block: a tile receiving the framed consumer launch of a keyed return. -/
def LaunchChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (parity : Bool) (key : Key), u e.opposite =
    some (R5StarOrientationSelectKeyedClassifier.queryLabel k parity key .launch)

/-- The `ConeLaw` clause of one source, with the launch child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ LaunchChild u e

/-- **The keyed-return contact law, every side, parity, key and role.** -/
theorem keyed_case (k : Fin 4) (idx : Index) : Case (.keyed k idx) := by
  intro u e hu hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw (renderKeyed k idx) u e at hpos
  obtain ⟨L, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  obtain ⟨d, rfl⟩ : ∃ d, σk k d = e := ⟨perm.symm e, Equiv.apply_symm_apply perm e⟩
  obtain ⟨p, hp, hpl⟩ :=
    R5StarOrientationSelectKeyedContact.rendered_face_some k idx d L hs
  by_cases hin : d = inDir (inputPort idx.role)
  · exact Or.inl (by rw [hin]; rfl)
  subst hpl
  by_cases hl : p = .launch
  · subst hl
    exact Or.inr (Or.inr ⟨k, idx.parity, idx.key, hr⟩)
  · have hr' : u (σk k d.opposite) =
        some (R5StarKeyedFibre.keyedLabel k idx.parity idx.key p) := by
      rw [← σk_opp]; exact hr
    rcases R5StarKeyedFibre.star_fibre k idx.parity idx.key p hl u hu _ hr' with
      ⟨r, hrf, rfl⟩ | ⟨rfl, -⟩
    · have hq : (R5StarKeyedFibre.σ k).symm (σk k d.opposite) = d.opposite :=
        Equiv.symm_apply_apply _ _
      rw [hq] at hrf
      have hpred := R5StarOrientationSelectKeyedOrientation.matched_source_pred k idx
        ⟨idx.parity, idx.key, r⟩ d p hp hin hrf
      exact Or.inr (Or.inl ⟨.keyed k ⟨idx.parity, idx.key, r⟩, rfl, hpred.symm⟩)
    · exact absurd rfl
        (R5StarOrientationSelectKeyedContact.outgoing_ne_tail_zero idx.role d _ hp hin)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .keyed k idx => keyed_case k idx

end Tile.Section4.Round3.R5StarOrientationKeyed

#print axioms Tile.Section4.Round3.R5StarOrientationKeyed.hin
#print axioms Tile.Section4.Round3.R5StarOrientationKeyed.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationKeyed.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationKeyed.keyed_case
#print axioms Tile.Section4.Round3.R5StarOrientationKeyed.case
