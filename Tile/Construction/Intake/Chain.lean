/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Bands
import Tile.Construction.Intake.ReceiverCube
import Tile.Construction.Passes.Lift.SemanticWord
import Tile.Construction.Family.OwnedFrame
import Tile.Construction.Intake.OwnIntakeRet

/-! # M4 §2.2: the intake list is one positive chain (`IntakeParents`)

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7, "every tile has an earlier prescribed
positive parent or the actual gate root"). Every non-first entry of the intake
script `I(c)` has its immediate predecessor in the script at a face neighbour,
with a positive bond: the script is a positive chain, and its first entry is
the HEAD.

The chain is assembled family by family in the lane frame of the incoming edge:
a rigid lane placement and the frozen frame of the same turn carry positive
bonds (`frame_link`).

* Q6: the receiver Q6 columns are exactly the structural Q6 chronology
  `Tile.Construction.Passes.Lift.SemanticWord.word` on the delivered word, which is one positive
  chain (`word_chain`: station chains and the station-to-station seams). -/
set_option autoImplicit false
namespace Tile.Construction.Intake.Chain
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Gadgets.Competition (PositiveBond)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Links and the lane frame -/

/-- The parent `a` lies on face `e` of the child `b`, with a positive bond in the
installed system (the relation of `IntakeParents`). -/
def Link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (a b : Position 3 × TileType 3 (GluePort String)) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    0 < bondStrength (simulator code hcode hseed).glue.interactionLaw b.2 a.2 e

theorem strength_pos (l : String) : 0 < (simulator code hcode hseed).glue.strength l := by
  have h := Tile.Construction.Platform.Platform.glue_positive l
  rw [show (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue from
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []]
  exact h

/-- The lane placement and frozen frame of a receiver context. -/
def frame (c : ReceiverContext code) (pl : (simulator code hcode hseed).Placement) :
    Position 3 × TileType 3 (GluePort String) :=
  (c.place pl.position,Tile.Construction.Frames.Frozen.tile c.turn pl.tile)

theorem place_step (c : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    c.place (Position.translate d.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step (c.place p) :=
  (Tile.Construction.Family.FamNativeIntake.laneFrame code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)).step p d

/-- **A rigid lane placement with the frozen frame of the same turn keeps a
positive bond.** -/
theorem frame_link (c : ReceiverContext code) {a b : (simulator code hcode hseed).Placement}
    (h : PositiveBond (simulator code hcode hseed) a b) :
    Link hcode hseed (frame c a) (frame c b) := by
  obtain ⟨e,hp,hb⟩ := h
  obtain ⟨l,hl,hr,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn e,?_,?_⟩
  · change Position.translate _ (c.place b.position) = c.place a.position
    rw [← place_step,hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn l,?_,?_,strength_pos _⟩
    · change Tile.Construction.Frames.Frozen.tile c.turn b.tile
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e) = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face,hl]
      rfl
    · change Tile.Construction.Frames.Frozen.tile c.turn a.tile
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e).opposite = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face_opp,hr]
      rfl

theorem frame_chain (c : ReceiverContext code) {l : List (simulator code hcode hseed).Placement}
    (h : List.IsChain (PositiveBond (simulator code hcode hseed)) l) :
    List.IsChain (Link hcode hseed) (l.map (frame c)) :=
  (List.isChain_map _).mpr (h.imp fun _ _ hab => frame_link c hab)

/-! ## 2. Q6: the structural chronology -/

/-- Column origins of the structural chronology. -/
def colOrigin (k : ℕ) : Position 3 := Tile.Checker.TreeStock.pos (32*k) 0 0

theorem colOrigin_succ (k : ℕ) :
    colOrigin (k+1) = Tile.Construction.Passes.Lift.SemanticWord.nextOrigin (colOrigin k) := by
  funext i
  fin_cases i <;>
    simp [colOrigin,Tile.Construction.Passes.Lift.SemanticWord.nextOrigin,Position.translate_apply,
      Tile.Checker.TreeStock.pos] <;> ring

/-- The flattened columns of the structural chronology are the chronology. -/
theorem flat_word (T : System 3 String) :
    ∀ (w : List Bool) (U : ℕ → Position 3) (s : Tile.Construction.Prefix.State.State),
      (∀ k, U (k+1) = Tile.Construction.Passes.Lift.SemanticWord.nextOrigin (U k)) →
      (List.finRange w.length).flatMap (fun col =>
          Tile.Construction.Passes.Lift.SemanticWord.station T (U col.val)
              (q6Run s (w.take col.val)).2 (w.get col)) =
        Tile.Construction.Passes.Lift.SemanticWord.word T (U 0) s w
  | [], U, s, _ => rfl
  | b :: w, U, s, hU => by
    show (List.finRange (w.length+1)).flatMap (fun col : Fin (w.length+1) =>
        Tile.Construction.Passes.Lift.SemanticWord.station T (U col.val)
            (q6Run s ((b :: w).take col.val)).2
          ((b :: w).get col)) = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have ih := flat_word T w (fun k => U (k+1)) (Tile.Construction.Prefix.Transition.step s b).2
      (fun k => hU (k+1))

    rw [Tile.Construction.Passes.Lift.SemanticWord.word,← hU 0,← ih]
    rfl

theorem stationOrigin_eq (L k : ℕ) (hk : k < L) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L k = colOrigin k := by
  funext i
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords L k hk 0
  fin_cases i
  · have := c0
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c1
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c2
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this

theorem q6Moves_eq (c : ReceiverContext code) (col : Fin c.original.bits.length) :
    c.q6Moves col = (Tile.Construction.Passes.Lift.SemanticWord.station (simulator code hcode hseed)
        (colOrigin col.val)
      (q6Run .head (c.original.bits.take col.val)).2 (c.original.bits.get col)).map (frame c) := by
  rw [← stationOrigin_eq _ _ col.isLt]
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece,if_true,Tile.Construction.Passes.Lift.SemanticWord.station,List.map_map]
  rfl

/-- The receiver Q6 columns, flattened, are the framed structural chronology. -/
theorem q6_flat (c : ReceiverContext code) :
    (List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col) =
      (Tile.Construction.Passes.Lift.SemanticWord.word (simulator code hcode hseed)
          (colOrigin 0) .head
        c.original.bits).map (frame c) := by
  rw [← flat_word _ c.original.bits colOrigin .head colOrigin_succ,List.map_flatMap]
  congr 1
  funext col
  exact q6Moves_eq c col

/-- **The Q6 part of the intake script is a positive chain.** -/
theorem q6_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed)
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) := by
  rw [q6_flat]
  exact frame_chain c (Tile.Construction.Passes.Lift.SemanticWord.word_chain _ strength_pos _ _ _)

end

#print axioms Tile.Construction.Intake.Chain.frame_link
#print axioms Tile.Construction.Intake.Chain.q6_flat
#print axioms Tile.Construction.Intake.Chain.q6_chain

end Tile.Construction.Intake.Chain
