/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIntakeBands
import Tile.Section4.Round3.R5StarReceiverCube
import Tile.Section4.Round3.G1SemanticWord
import Tile.Section4.Round3.OwnedFrame
import Tile.Section4.Round3.R5StarOwnIntakeRet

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
  `G1SemanticWord.word` on the delivered word, which is one positive chain
  (`word_chain`: station chains and the station-to-station seams). -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarIntakeChain
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseHeadNoClaim
open Tile.Gadgets.Competition (PositiveBond)
noncomputable section

attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Links and the lane frame -/

/-- The parent `a` lies on face `e` of the child `b`, with a positive bond in the
installed system (the relation of `IntakeParents`). -/
def Link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (a b : Position 3 × TileType 3 (GluePort String)) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    0 < bondStrength (simulator code hcode hseed).glue.interactionLaw b.2 a.2 e

theorem strength_pos (l : String) : 0 < (simulator code hcode hseed).glue.strength l := by
  have h := R5StarPlatform.glue_positive l
  rw [show (simulator code hcode hseed).glue = R5Platform.glue from
    R5StarConstruction.simulator_glue code hcode hseed 0 []]
  exact h

/-- The lane placement and frozen frame of a receiver context. -/
def frame (c : ReceiverContext code) (pl : (simulator code hcode hseed).Placement) :
    Position 3 × TileType 3 (GluePort String) :=
  (c.place pl.position,FrozenFrames.tile c.turn pl.tile)

theorem place_step (c : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    c.place (Position.translate d.step p) =
      Position.translate (OwnedFrame.turnJ c.turn d).step (c.place p) :=
  (R5FamNativeIntake.laneFrame code.tiles.length
    (R5ServiceInstallLayout.incoming c.receiver c.side)).step p d

/-- **A rigid lane placement with the frozen frame of the same turn keeps a
positive bond.** -/
theorem frame_link (c : ReceiverContext code) {a b : (simulator code hcode hseed).Placement}
    (h : PositiveBond (simulator code hcode hseed) a b) :
    Link hcode hseed (frame c a) (frame c b) := by
  obtain ⟨e,hp,hb⟩ := h
  obtain ⟨l,hl,hr,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine ⟨OwnedFrame.turnJ c.turn e,?_,?_⟩
  · change Position.translate _ (c.place b.position) = c.place a.position
    rw [← place_step,hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label c.turn l,?_,?_,strength_pos _⟩
    · change FrozenFrames.tile c.turn b.tile (OwnedFrame.turnJ c.turn e) = _
      rw [OwnedFrame.tile_face,hl]
      rfl
    · change FrozenFrames.tile c.turn a.tile (OwnedFrame.turnJ c.turn e).opposite = _
      rw [OwnedFrame.tile_face_opp,hr]
      rfl

theorem frame_chain (c : ReceiverContext code) {l : List (simulator code hcode hseed).Placement}
    (h : List.IsChain (PositiveBond (simulator code hcode hseed)) l) :
    List.IsChain (Link hcode hseed) (l.map (frame c)) :=
  (List.isChain_map _).mpr (h.imp fun _ _ hab => frame_link c hab)

/-! ## 2. Q6: the structural chronology -/

/-- Column origins of the structural chronology. -/
def colOrigin (k : ℕ) : Position 3 := Tile.Checker.TreeStock.pos (32*k) 0 0

theorem colOrigin_succ (k : ℕ) :
    colOrigin (k+1) = G1SemanticWord.nextOrigin (colOrigin k) := by
  funext i
  fin_cases i <;>
    simp [colOrigin,G1SemanticWord.nextOrigin,Position.translate_apply,
      Tile.Checker.TreeStock.pos] <;> ring

/-- The flattened columns of the structural chronology are the chronology. -/
theorem flat_word (T : System 3 String) :
    ∀ (w : List Bool) (U : ℕ → Position 3) (s : Q6StructuralState.State),
      (∀ k, U (k+1) = G1SemanticWord.nextOrigin (U k)) →
      (List.finRange w.length).flatMap (fun col =>
          G1SemanticWord.station T (U col.val) (q6Run s (w.take col.val)).2 (w.get col)) =
        G1SemanticWord.word T (U 0) s w
  | [], U, s, _ => rfl
  | b :: w, U, s, hU => by
    show (List.finRange (w.length+1)).flatMap (fun col : Fin (w.length+1) =>
        G1SemanticWord.station T (U col.val) (q6Run s ((b :: w).take col.val)).2
          ((b :: w).get col)) = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have ih := flat_word T w (fun k => U (k+1)) (Q6StructuralTransition.step s b).2
      (fun k => hU (k+1))

    rw [G1SemanticWord.word,← hU 0,← ih]
    rfl

theorem stationOrigin_eq (L k : ℕ) (hk : k < L) :
    R5StarOutgoingSource.stationOrigin PassDriverQ6ser.q6serDriver L k = colOrigin k := by
  funext i
  obtain ⟨c0,c1,c2⟩ := R5StarReceiverCube.q6_station_coords L k hk 0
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
    c.q6Moves col = (G1SemanticWord.station (simulator code hcode hseed) (colOrigin col.val)
      (q6Run .head (c.original.bits.take col.val)).2 (c.original.bits.get col)).map (frame c) := by
  rw [← stationOrigin_eq _ _ col.isLt]
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece,if_true,G1SemanticWord.station,List.map_map]
  rfl

/-- The receiver Q6 columns, flattened, are the framed structural chronology. -/
theorem q6_flat (c : ReceiverContext code) :
    (List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col) =
      (G1SemanticWord.word (simulator code hcode hseed) (colOrigin 0) .head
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
  exact frame_chain c (G1SemanticWord.word_chain _ strength_pos _ _ _)

end

#print axioms Tile.Section4.Round3.R5StarIntakeChain.frame_link
#print axioms Tile.Section4.Round3.R5StarIntakeChain.q6_flat
#print axioms Tile.Section4.Round3.R5StarIntakeChain.q6_chain

end Tile.Section4.Round3.R5StarIntakeChain
