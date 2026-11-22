/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.TrunkConsistent
import Tile.Construction.Arm.Geometry
import Tile.Construction.Arm.Consistent
import Tile.Construction.Arm.RootApart
import Tile.Construction.Passes.Fan.OutApart

/-! Exact source and frame reductions for comparing the original delivery
with its original outgoing arm. Both full tiles are retained. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryArmConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Intake.SourceSelection (SourceSelection)
open Tile.Construction.Intake.DeliveryMoves (delivery placed)
open Tile.Construction.Select.TrunkConsistent (deliveryLevelMoves)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Select.TrunkConsistent Tile.Construction.Select.ContinuationConsistent
open Tile.Construction.Passes.Cbp.GridNodup

/-- Every full move of the complete original delivery misses every full move
of its original arm. The final FAN/OUT comparison uses the actual FAN output
and OUT read coupling; the remaining passes miss the checked root box. -/
theorem delivery_arm_ne (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        {a b : Tile.Construction.Intake.DeliveryLinks.Move}
    (ha : a ∈ delivery sel bay) (hb : b ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork) :
    a.1 ≠ b.1 := by
  obtain ⟨o,⟨hanchor,hcanon,s,hs,idx,i,hA⟩,hpos,-⟩ :=
    Tile.Construction.Arm.Geometry.armMoves_O sel.anchored sel.canonical bay fork hb
  have hm : o.localMove ∈ o.source.moves o.frame.turn := List.getElem_mem o.index.isLt
  have hn := Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_n sel.canonical
  intro he
  have hsite : a.1 = o.frame.place o.localMove.1 := he.trans hpos.symm
  rcases Tile.Construction.Intake.DeliveryRootBox.delivery_rpt sel bay a ha with hr | hf
  · rw [hn] at hr
    exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm rfl hs
      (Or.inl le_rfl) hr hsite
  · by_cases hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .out
    · exact Tile.Construction.Passes.Fan.OutApart.fan_out_apart sel.anchored sel.canonical bay bay
        hs
        hA hout hm a hf hsite
    · have hr := Tile.Construction.Intake.DeliveryRootBox.fanMoves_rpt sel.anchored bay a hf
      rw [hn] at hr
      exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm rfl hs
        (Or.inr ⟨hout,le_rfl⟩) hr hsite

/-- The exact cross-list full-tile agreement needed by SiteConsistent on
`pre = delivery ++ armMoves`, with no additional source or geometry premise. -/
theorem delivery_arm_cross (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    ∀ a ∈ delivery sel bay, ∀ b ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork,
      a.1 = b.1 → a.2 = b.2 := by
  intro a ha b hb he
  exact False.elim (delivery_arm_ne sel bay fork ha hb he)


end
#check @delivery_arm_ne
#print axioms delivery_arm_ne
#check @delivery_arm_cross
#print axioms delivery_arm_cross
end Tile.Construction.Intake.DeliveryArmConsistent
