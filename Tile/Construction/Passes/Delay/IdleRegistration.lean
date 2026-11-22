/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.TailRegistration
import Tile.Construction.Passes.Delay.PrefixConsumer
import Tile.Construction.Passes.Delay.ContinuingConsumer
import Tile.Construction.Passes.Delay.StemClash

/-! Original DELAY idle-parent registration. The unmodified source prefix
and retained continuation share the original word, control and frame.
All receiving fibres and blockers are derived from their actual generators
and earlier registrations, with no independent ownership or readiness input. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.IdleRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Select.SeamLifts
noncomputable section
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

private abbrev edgeLabel (mu : Mode) (p : Parity) (phase n : Nat) : Label :=
  .route mu p (.idle phase) (.tailEdge n)
private abbrev Away (s : String) : Prop :=
  ∀(mu : Mode)(p : Parity)(phase n : Nat)(r j : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (edgeLabel mu p phase n)
        r≠Tile.Construction.Labels.SourceSpell.frame s j
private abbrev TileAway (t : PhysicalTile 3 String) : Prop :=
  ∀e l,t e=some l→Away l

private theorem edge_frame (mu : Mode) (p : Parity) (phase n : Nat) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (edgeLabel mu p phase n) j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell
          (edgeLabel mu p phase n)) j := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell,edgeLabel]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j

private theorem edge_closed_apart (s : String) (closed :
    Tile.Construction.Labels.SourceLabelGrammar.Closed s) : Away s := by
  intro mu p phase n r j equal
  rw [edge_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p (.tailEdge n)++"#"++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell (.idle phase)) mu s closed r j equal

private theorem edge_side_apart (s : String) (side : Fin 4) :
    Away (Tile.Construction.Labels.SourceSpell.side s side) := by
  intro mu p phase n r j equal
  rw [edge_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p (.tailEdge n)++"#"++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell (.idle phase)) mu s r j side equal

private theorem trv_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Travel.TrvFamily.trvFamily.stock) : TileAway t := by
  intro e l face mu p phase n r j
  exact Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart t owned e l face
    (edgeLabel mu p phase n) (by trivial) r j
private theorem tdm_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) : TileAway t := by
  intro e l face mu p phase n r j
  exact Tile.Construction.Passes.Delay.TailRegistration.tdm_source_apart t owned e l face
    (edgeLabel mu p phase n) (by trivial) r j
private theorem tdn_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Family.F0Tdn.componentFamily.stock) : TileAway t := by
  intro e l face mu p phase n r j
  exact Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart t owned e l face
    (edgeLabel mu p phase n) (by trivial) r j

private theorem edge_has_Y (mu : Mode) (p : Parity) (phase n : Nat) :
    'Y'∈(Tile.Construction.Passes.Delay.Spelling.spell (edgeLabel mu p phase n)).toList := by
  unfold edgeLabel Tile.Construction.Passes.Delay.Spelling.spell
      Tile.Construction.Passes.Delay.Spelling.routeSpell
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inl (Or.inr (by
    simp [Tile.Construction.Passes.Delay.WestSpelling.keySpell,String.toList_append])))
private theorem noY_nat (n : Nat) : 'Y'∉(toString n).toList := by
  intro member
  have digit:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'Y'
      (by simpa using member)
  exact (by decide : ('Y' : Char).isDigit≠true) digit
private theorem noY_frame (s : String) (clean : 'Y'∉s.toList) (j : Fin 4) :
    'Y'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using clean
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨clean,⟨by decide,noY_nat j.val⟩⟩
private theorem lft_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : TileAway t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t owned
  have receiving : ∃d,Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft l d := by
    by_cases same : e=d
    · subst e;exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hd⟩:=receiving
  have clean : 'Y'∉l.toList:=Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y'
      (Or.inr rfl) hd
  intro mu p phase n r j equal
  have query : 'Y'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (edgeLabel mu p phase n) r).toList := by
    rw [edge_frame,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (edge_has_Y mu p phase n)
  apply noY_frame l clean j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,←equal]
  exact query

private def heads : List String := ["c43-r1-edge[tail,"]
private theorem edge_head (mu : Mode) (p : Parity) (phase n : Nat) (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (edgeLabel mu p phase n)
          j) := by
  rw [edge_frame]
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  have head : Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-edge[tail,"++Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by
    refine ⟨"c43-r1-edge[tail,",by simp [heads],?_⟩
    rw [String.toList_append]
    exact List.prefix_append _ _
  exact (((((((head.append ",").append (toString n)).append "]").append "#").append
    (Tile.Construction.Passes.Delay.WestSpelling.keySpell (.idle phase))).append "~").append
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
private theorem seam_sep : ∀p∈Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p heads := by decide
private theorem grammar_empty {P : List String} {k : Tile.Construction.Labels.Inventory.Fam}
    (grammar : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (sep : ∀p∈P,Tile.Construction.Family.OwnedCore.Sep p heads)
    (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar grammar sep seam_sep
    t stock e _ face (edge_head mu p phase n r)
private theorem catalog_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  cases k with
  | bgate j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j)
                  (by stem_sep) mu p phase n r e
  | bgateSide s j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar
                      s j) (by stem_sep) mu p phase n r e
  | cbp s => exact grammar_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s) (by stem_sep)
              mu p phase n r e
  | cdprime j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
                  (by stem_sep) mu p phase n r e
  | drp j => exact grammar_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
              (by stem_sep) mu p phase n r e
  | fan s => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
              (by stem_sep) mu p phase n r e
  | fup s => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
              (by stem_sep) mu p phase n r e
  | leg j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
              (by stem_sep) mu p phase n r e
  | originGate j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar
                      j) (by stem_sep) mu p phase n r e
  | originProbeRace j =>
      exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
          (by stem_sep) mu p phase n r e
  | originRetCd j =>
      exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
          (by stem_sep) mu p phase n r e
  | originSeal j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar
                      j) (by stem_sep) mu p phase n r e
  | q6d j => exact grammar_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j)
              (by stem_sep) mu p phase n r e
  | q6eStitch j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
                      (by stem_sep) mu p phase n r e
  | race55 j => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j)
                  (by stem_sep) mu p phase n r e
  | ret j => exact grammar_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j) (by stem_sep)
              mu p phase n r e
  | retSide s j => exact grammar_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j)
                      (by stem_sep) mu p phase n r e
  | seed => exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar) (by stem_sep)
              mu p phase n r e
  | f j | q6e j | z10b j => cases hk

private theorem q6e_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat)
    (e : Direction 3) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨u,hu,d,a,ha,equal⟩:=Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _ face
  have rendered : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (edgeLabel mu p phase n) r=Tile.Construction.Labels.SourceSpell.frame a j := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed u hu d a ha with closed | ⟨b,rfl⟩
  · exact edge_closed_apart a closed mu p phase n r j rendered
  · have side : b++"#side0"=Tile.Construction.Labels.SourceSpell.side b (0 : Fin 4) := by
      simp
          [Tile.Construction.Labels.SourceSpell.side,
          Tile.Construction.Labels.SourceSpell.suffix];rfl
    rw [side] at rendered
    exact edge_side_apart b 0 mu p phase n r j rendered

private theorem z10_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat)
    (e : Direction 3) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨a,ha,equal⟩:=Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e _
      face
  have away : Away a := by
    intro nu q ph m j' k
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Tile.Construction.Passes.Delay.TailRegistration.z10_seed_apart i _ a hi
        (edgeLabel nu q ph m) (by trivial) j' k
    · exact Tile.Construction.Passes.Delay.TailRegistration.z10_drop_apart i _ a hi
        (edgeLabel nu q ph m) (by trivial) j' k
    · exact Tile.Construction.Passes.Delay.TailRegistration.z10_core_apart i _ a hi
        (edgeLabel nu q ph m) (by trivial) j' k
  apply away mu p phase n r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

private theorem framed_empty (F A : Tile.Construction.Family.Family String) (j : Fin 4)
    (stock : F.stock=A.stock.image (Tile.Construction.Frames.Frozen.tile j))
    (apart : ∀t∈A.stock,TileAway t)
    (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4) (e : Direction 3) :
    F.fibre e (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨owned,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [stock] at owned
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp owned
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply apart u hu _ l hl mu p phase n r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

private theorem trv_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ :=
  framed_empty _ _ j (Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock j)
      trv_apart mu p phase n r e
private theorem lft_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ :=
  framed_empty _ _ j (Tile.Construction.Passes.Lift.Lft1ComponentOrient.lft_component_stock j)
      lft_apart mu p phase n r e
private theorem tdn_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ :=
  framed_empty _ _ j (Tile.Construction.Passes.Tdn.ComponentOrient.tdn_component_stock j) tdn_apart
      mu p phase n r e
private theorem tdm_empty (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  have faces : (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun _ s=>∃a,Away a ∧ Tile.Construction.Labels.SourceSpell.frame a j=s) := by
    intro i e s face
    change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e=some s at face
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
        Tile.Construction.Frames.Frozen.tile_apply] at face
    obtain ⟨a,ha,equal⟩:=Option.map_eq_some_iff.mp face
    exact ⟨a,tdm_apart _ (Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily i) _ a ha,
      by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
          equal⟩
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn faces e _
  rintro ⟨a,away,equal⟩
  exact away mu p phase n r j equal.symm

private theorem F_edge_eq (j r : Fin 4) (mu : Mode) (p : Parity) (phase n : Nat) (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r)) ∪
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r))=_
  rw [trv_empty j r mu p phase n e,lft_empty j r mu p phase n e,
    tdm_empty j r mu p phase n e,tdn_empty j r mu p phase n e]
  simp
  rfl

private theorem edge_ne_oldFork (mu : Mode) (p : Parity) (phase n : Nat)
    (r j : Fin 4) (q : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q e≠
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces j q e _ face with
      equal | equal | equal
  · exact edge_closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.guide_closed
      q) mu p phase n r j equal
  · exact edge_side_apart _ 0 mu p phase n r j equal
  · exact edge_closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.launch_closed
      q) mu p phase n r j equal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private theorem U5_edge_eq (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r)) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j q _
    exact edge_ne_oldFork mu p phase n r j q e
  · intro j q _
    unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
    split_ifs
    · intro face
      exact edge_side_apart _ (j+2) mu p phase n r 2
        (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.seamLabel_eq] using
                (Option.some.inj face).symm)
    · exact edge_ne_oldFork mu p phase n r j q e

private theorem old_edge_fibre (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4)
    (e : Direction 3) (t : PhysicalTile 3 String) :
    t∈Tile.Construction.Labels.Inventory.r5Inventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some (edgeLabel mu p phase n)),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp member
    obtain ⟨k,owned⟩:=(Tile.Construction.Family.Inventory.mem_stock
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp stock
    have familyMember : t∈(Tile.Construction.Labels.Inventory.r5Inventory.family k).fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (edgeLabel mu p phase n) r)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨owned,face⟩
    have notDeleted : ¬Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
      intro deleted
      obtain ⟨j,q,_,rfl⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp deleted
      exact edge_ne_oldFork mu p phase n r j q _ face
    have installed:=Tile.Construction.Family.ExemptWorld.mem_installed_family_of_old owned
        notDeleted
    cases k with
    | f j =>
      change t∈(Tile.Construction.Family.F0.family j).fibre _ _ at familyMember
      rw [F_edge_eq j r mu p phase n] at familyMember
      obtain ⟨rfl,u,hu,equal⟩:=
        (Tile.Construction.Passes.Delay.TailRegistration.dly_route_fibre (edgeLabel mu p phase n)
            (by trivial) j r e t).mp familyMember
      exact ⟨u,hu,equal⟩
    | q6e j =>
      change t∈(Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre _ _ at familyMember
      rw [q6e_empty j r mu p phase n] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | z10b j =>
      rw [z10_empty j r mu p phase n] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | _ =>
      have occupied:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨installed,face⟩
      rw [catalog_empty _ trivial mu p phase n r] at occupied
      exact False.elim (Finset.notMem_empty t occupied)
  · rintro ⟨u,hu,rfl⟩
    have member:=(Tile.Construction.Passes.Delay.TailRegistration.dly_route_fibre
      (edgeLabel mu p phase n) (by trivial) r r e _).mpr ⟨rfl,u,hu,rfl⟩
    rw [← F_edge_eq r r mu p phase n] at member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f
        r,stock⟩,face⟩

private theorem prefixFinal_ne_edge (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (d : Direction 3) (l : Label)
    (last : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)=some (d,l))
    (mu : Mode) (p : Parity) (phase n : Nat) : l≠edgeLabel mu p phase n := by
  obtain ⟨ph,bit,first,final,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  rw [key] at last
  cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
                      Option.some.injEq,Prod.mk.injEq] at last
  all_goals obtain ⟨_,rfl⟩:=last
  all_goals intro equal;cases equal

private theorem removed_no_edge (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Delay.DepositRepairStock.E)
    (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4) (e : Direction 3) :
    t e≠some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (edgeLabel mu p phase n) r) := by
  intro face
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp owned
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i) e=_ at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  obtain ⟨rfl,_⟩:=Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage l
      (edgeLabel mu p phase n)
    (by trivial) j r equal
  obtain hin | hout | hfin:=Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ _ hl
  · obtain ⟨_,equal⟩:=hin
    obtain ⟨ph,bit,first,final,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
    rw [key] at equal
    split_ifs at equal <;> simp only
                            [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
                            at equal <;> cases equal
  · obtain ⟨_,_,equal⟩:=hout
    obtain ⟨ph,bit,first,final,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
    rw [key,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at equal
    cases equal
  · exact prefixFinal_ne_edge a _ _ hfin.2 mu p phase n rfl

private theorem new_edge_empty (mu : Mode) (p : Parity) (phase n : Nat) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairInternal.newFibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨owned,face⟩:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mp
      member
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      face with
    ⟨_,_,equal⟩ | ⟨m,equal⟩ | ⟨d,l,last,_,equal⟩
  · have contradiction:=(Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage _
      (edgeLabel mu p phase n)
      (by trivial) j r equal.symm).1
    cases contradiction
  · exact Tile.Construction.Passes.Delay.TailRegistration.fresh_ne_route _ j r
      (edgeLabel mu p phase n) (by trivial) equal.symm
  · have typed:=(Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage l
      (edgeLabel mu p phase n)
      (by trivial) j r equal.symm).1
    exact prefixFinal_ne_edge a d l last mu p phase n typed

/-- Whole original stock receiver projection for an idle prefix edge.
The native full tile and normalized physical frame are retained. -/
theorem star_idle_edge_fibre (mu : Mode) (p : Parity) (phase n : Nat)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (edgeLabel mu p phase n) r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some (edgeLabel mu p phase n)),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory) (t:=t)).mp member
    rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp stock with
        ⟨old,_⟩ | new
    · have member : t∈Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre _
        _:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨old,face⟩
      rw [U5_edge_eq mu p phase n r] at member
      exact (old_edge_fibre mu p phase n r e t).mp member
    · have member:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mpr
        ⟨new,face⟩
      rw [new_edge_empty mu p phase n r] at member
      exact False.elim (Finset.notMem_empty t member)
  · intro native
    have old:=(old_edge_fibre mu p phase n r e t).mpr native
    rw [← U5_edge_eq mu p phase n r] at old
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam) (t:=t)).mp old
    have notRemoved : t∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
      intro owned
      exact removed_no_edge t owned mu p phase n r _ face
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
      ⟨(Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mpr
          (Or.inl ⟨stock,notRemoved⟩),face⟩

private def statePhase (s : DState) : Nat :=
  match s.val with
  | .idle ph => ph.val
  | .output ph _ _ _ => ph.val
private theorem delta_phase (s : DState) (b : Bool) : statePhase (delta s b).2=statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v <;> rfl
private theorem run_phase (s : DState) : ∀w : List Bool,
    statePhase (Tile.Construction.Passes.Delay.Word.run s w).2=statePhase s
  | [] => rfl
  | b::w => (run_phase (delta s b).2 w).trans (delta_phase s b)
private theorem idle_phase (s : DState) (phase : Nat) (key : keyOf s=.idle phase) :
    phase=statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle ph => simpa only [keyOf,DKey.idle.injEq,statePhase] using key.symm
  | output ph first held seen =>
    simp only [keyOf] at key
    split at key <;> cases key
private theorem start_phase (phase : Nat) (first : Bool) :
    statePhase (startOf phase first)=phase%32 := by
  unfold startOf
  dsimp only
  split <;> rfl

/-- The actual idle phase comes from this same run's original control,
with arbitrary word length. No independent next word is assumed. -/
theorem actual_idle_phase (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    phase=run.generation%32 := by
  have key':=key
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at key'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
      (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2=.idle phase
        at key'
  have eq:=idle_phase _ phase key'
  rw [run_phase] at eq
  by_cases zero : run.generation=0
  · rw [zero] at eq ⊢
    exact eq.trans (start_phase 0 true)
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,zero,if_false] at eq
    exact eq.trans ((start_phase _ false).trans (Nat.mod_mod _ _))

private theorem idle_next_control (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState
        run.key=run.next.initial := by
  have phaseEq:=actual_idle_phase run phase key
  rw [key]
  change startOf ((phase+1)%32) false=Tile.Construction.Passes.Delay.Word.passStart
      (run.generation+1)
  rw [Tile.Construction.Passes.Delay.Word.passStart,if_neg (by omega),phaseEq]
  congr 1
  omega


open Tile.Construction.Passes.Delay.TailRegistration
private theorem star_singleton_of_native (mu : Mode) (p : Parity) (k : DKey) (n : Nat)
    (r : Fin 4) (e : Direction 3) (u : PhysicalTile 3 Label)
    (original : Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e
        (some (.route mu p k (.headEdge n)))={u}) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.route mu p k (.headEdge n)) r))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u} := by
  ext t
  rw [star_retained_fibre (.route mu p k (.headEdge n)) (by trivial) r e t,original]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨v,rfl,rfl⟩; rfl
  · intro h; exact ⟨u,rfl,h.symm⟩


private theorem idle_cont (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    Tile.Construction.Passes.Delay.West.continuing run.key=true := by rw [key];rfl
private abbrev native (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode run.parity
      run.key 0 0 run.word.bits.length
private abbrev idlePrefix (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity run.key
      (-1+32*(run.word.bits.length : Int)) 0
private abbrev prefixLength (run : DelayRun) := (idlePrefix run).length

private theorem source_length (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (j : Fin 4) :
    ((SourcePiece.delayIdle run phase key).moves j).length=(native run).length := by
  simp only [SourcePiece.moves,List.length_map,native,key]
private def sourceIndex (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key) : Fin (native run).length :=
  ⟨r.index.val,by
    have h:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [source_length] at h
    exact lt_of_lt_of_eq r.index.isLt h⟩
private theorem source_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key) :
    r.localMove=((native run)[(sourceIndex run phase key r source).val].1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[(sourceIndex run phase key r source).val].2) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map,native,key]
  rfl

open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

private theorem station_writer (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key)
    (column : Fin run.word.bits.length)
    (index : Fin ((SourcePiece.delayStation run column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a) (w : Occurrence),
      (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.delayStation run column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  have notOut : NotOutStation r.source := by rw [source];trivial
  exact route_station_writer T
    (Tile.Construction.Passes.Delay.StripWriters.delayFamily (code:=code) (hcode:=hcode)
        (hseed:=hseed) run)
    a ha r registered notOut
    (fun r' hr' h=>by simp only [IsEntry,hr',source] at h)
    (fun before joined=>by
      rw [source] at joined
      cases joined with
      | delayIdle _ c column _ _ => exact ⟨c,column,rfl⟩)
    column index

private theorem outgoing_stop_mem_Blk (r : Occurrence) :
    r.frame.place (pos (-1) 8 4) ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [hs]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩


private theorem station_guide_position (run : DelayRun) (column : Fin run.word.bits.length)
    (j : Fin 4) :
    ∃i : Fin ((SourcePiece.delayStation run column).moves j).length,
      (((SourcePiece.delayStation run column).moves j).get i).1=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
  let i : Fin 63:=⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by decide
  let s:=Engine.stateAt (.delay run.initial) run.word.bits column.val
  let bit:=run.word.bits[column.val]
  let tile:=Tile.Construction.Passes.Delay.Guide.guideTile run.mode run.parity (delta s bit).2 i
  have native : (pos 31 8 6,tile)∈Tile.Construction.Passes.Delay.Station.stationPiece run.mode
      run.parity s bit := by
    apply List.mem_append_left
    apply List.mem_append_right
    unfold Tile.Construction.Passes.Delay.Guide.guidePiece
    refine List.mem_map.mpr ⟨i,List.mem_finRange i,?_⟩
    rw [point]
  have member : (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6),
      delayTile j tile)∈(SourcePiece.delayStation run column).moves j := by
    exact List.mem_map.mpr ⟨(pos 31 8 6,tile),native,rfl⟩
  obtain ⟨index,he⟩:=List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst he⟩


private theorem tail_guide_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (column : Fin run.word.bits.length)
    (position : r.frame.place
      (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6))=
        (history.placement c).position) : False := by
  obtain ⟨index,hi⟩:=station_guide_position run column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩:=station_writer T a ha r registered run phase key source column index
  have wp:=writer_position w (.delayStation run column) r.frame index ws wf wi
  rw [hi] at wp
  have node:=(T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position:=(congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
      (earlier.trans (wp.trans position))


private theorem tail_choice_none (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) : r.choice=none := by
  have h:=r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]; rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h; cases h


private theorem tail_serial_target (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (more : r.index.val+1<(native run).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧
      after.predecessorLocal=r.localMove.1 ∧ after.index.val=r.index.val+1 ∧
          after.source=r.source := by
  have bound : r.index.val+1<(r.source.moves r.frame.turn).length := by
    have length:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [source_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Occurrence:=⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · unfold ChoiceStep
    rw [tail_choice_none run phase key cont r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1=0 then _ else _)=_
    rw [dif_neg (by omega)]
    rfl


private theorem tail_frame_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h


private theorem tail_input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d:=(Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply tail_frame_injective r.frame
    rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd


private abbrev tailSegments (run : DelayRun) (m : Nat) :=
  (List.range m).reverse.flatMap fun i =>
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1 : Nat) : Int)) 0


private abbrev tailHead (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece run.mode run.parity run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0


private theorem tailSegments_succ (run : DelayRun) (m : Nat) :
    tailSegments run (m+1)=
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0 ++
      tailSegments run m := by
  simp only [tailSegments,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]


private theorem tail_segment_length (run : DelayRun) (first : Bool) (x : Int) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first x 0).length=78 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift,List.length_map]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.length_append,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece,List.length_map,
        List.length_finRange,
    Tile.Construction.Passes.Delay.SegmentGeometry.lower_length,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.westPiece,List.length_singleton]


private theorem take_length_add_append {α : Type} (pre post : List α) (n : Nat) :
    (pre++post).take (pre.length+n)=pre++post.take n := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.take_succ_cons] using
      congrArg (List.cons x) ih


private theorem tail_native_prior (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (q : Position 3)
    (member : q∈((native run).take r.index.val).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Passes.Out.ReturnRegistration.prior_mem_Blk
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp member
  have moves : r.source.moves r.frame.turn=(native run).map fun m=>
      (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
    rw [source]
    simp only [SourcePiece.moves,native,key]
    rfl
  generalize r.index.val=k at hm ⊢
  rw [moves]
  change _∈(((native run).map fun m=>
    (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2)).take
        k).map _
  rw [← List.map_take,List.map_map]
  exact List.mem_map.mpr ⟨m,hm,rfl⟩


private theorem tail_segment_prefix (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (pre segment post : List (PhysicalMove 3 Label)) (n : Nat)
    (cut : native run=pre++segment++post)
    (index : r.index.val=pre.length+n) (bound : n ≤ segment.length)
    (q : Position 3) (member : q∈(pre++segment.take n).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_native_prior run phase key cont r source q
  rw [cut,index,List.append_assoc,take_length_add_append,
    List.take_append_of_le_length bound]
  exact member


private abbrev tailSegment (run : DelayRun) (m : Nat) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
      run.key
    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0


private abbrev TailSourceCut (run : DelayRun) (xs : List (PhysicalMove 3 Label)) (n : Nat) : Prop :=
  (∃m pre i, m<run.word.bits.length ∧ i<78 ∧
    xs=pre++tailSegment run m++tailSegments run m++tailHead run ∧
    n=pre.length+i ∧
    pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) ∨
  (∃pre i, i<(tailHead run).length ∧ xs=pre++tailHead run ∧
    n=pre.length+i ∧ pre.getLast?.map Prod.fst=some (pos (-1) 8 5))


private theorem tail_suffix_cut (run : DelayRun) (m : Nat) (hm : m≤run.word.bits.length)
    (pre : List (PhysicalMove 3 Label))
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*(m : Int)) 8 5))
    (n : Nat) (lower : pre.length≤n)
    (upper : n<(pre++tailSegments run m++tailHead run).length) :
    TailSourceCut run (pre++tailSegments run m++tailHead run) n := by
  induction m generalizing pre with
  | zero =>
    right
    refine ⟨pre,n-pre.length,?_,?_,by omega,?_⟩
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.append_nil,List.length_append] at upper
      omega
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.append_nil]
    · simpa only [Nat.cast_zero,mul_zero,add_zero] using previous
  | succ m ih =>
    have length : (tailSegment run m).length=78:=tail_segment_length run _ _
    have split : pre++tailSegments run (m+1)++tailHead run=
        (pre++tailSegment run m)++tailSegments run m++tailHead run := by
      rw [tailSegments_succ]
      simp only [List.append_assoc]
    by_cases inside : n<pre.length+78
    · left
      refine ⟨m,pre,n-pre.length,by omega,by omega,?_,by omega,previous⟩
      rw [tailSegments_succ]
      simp only [tailSegment,List.append_assoc]
    · have last := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_last run.mode
        run.parity run.key
        (decide (m+1=run.word.bits.length)) (m+1)
      have lastPoint : (tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?.map Prod.fst=_
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?=
          some (pos ((-1+32*((m+1 : Nat) : Int))-32) 8 5,
            Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile run.mode
                run.parity run.key) at last
        rw [last]
        simp only [Option.map_some,Prod.fst]
        congr 1
        funext axis
        fin_cases axis <;> simp [pos] <;> ring
      have previous' : (pre++tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        rw [List.getLast?_append]
        cases hlast : (tailSegment run m).getLast? with
        | none => rw [hlast] at lastPoint; cases lastPoint
        | some x => simpa only [hlast,Option.some_or,Option.map_some] using lastPoint
      have cut:=ih (by omega) (pre++tailSegment run m) previous'
          (by simp only [List.length_append,length]; omega)
        (by rwa [← split])
      rwa [← split] at cut



private theorem source_decomposition (run : DelayRun) :
    native run=idlePrefix run++
      [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)]++
      tailSegments run run.word.bits.length++tailHead run := by
  simp only
      [native,idlePrefix,Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,
    tailSegments,tailHead,zero_sub,zero_add,List.append_assoc]

private theorem tail_source_cut (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (afterFork : prefixLength run<r.index.val) : TailSourceCut run (native run) r.index.val := by
  let pre : List (PhysicalMove 3 Label):=idlePrefix run++
    [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
          run.key)]
  have upper:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at upper
  have split : native run=pre++tailSegments run run.word.bits.length++tailHead run:=by
    simpa only [pre,List.append_assoc] using source_decomposition run
  have previous : pre.getLast?.map Prod.fst=some (pos (-1+32*(run.word.bits.length : Int)) 8
      5) := by
    simp only [pre,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.map_some,
        Prod.fst]
  have cut:=tail_suffix_cut run run.word.bits.length le_rfl pre previous r.index.val
    (by simp only [pre,List.length_append,List.length_singleton]; change
            (idlePrefix run).length<r.index.val at afterFork; omega)
    (by rwa [←split])
  rwa [←split] at cut


private theorem segment_source_lookup (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n<78) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0)[n]?=
      some (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final n) := by
  have length:=tail_segment_length run first 31
  unfold Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
      Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves
  change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
      run.parity run.key first 31 0)[n]?=
    some (((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity run.key first 31 0 ++
      [Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
          run.finalState final])[n]?).getD _)
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl


private theorem tail_segment_shift (run : DelayRun) (m : Nat) :
    tailSegment run m=
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) 31 0).map (translateMove (pos (32*(m : Int)) 0 0)) := by
  rw [tailSegment,Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  congr 2
  funext axis
  fin_cases axis <;> simp [pos] <;> ring


private theorem tail_after_segment_head (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    (tailSegments run m++tailHead run).head?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
            run.finalState (decide (m=0)))) := by
  have h:=(Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0)) run.mode
        run.parity
    run.finalState cont run.word.bits.length m (by omega)).2
  change (tailSegments run m++tailHead run).head?=_ at h
  cases m with
  | zero =>
    simp only [ite_true] at h
    rw [h]
    congr 1
    exact (Tile.Construction.Passes.Delay.ReturnParents.final_exit_full run.mode run.parity
        run.finalState).symm
  | succ m =>
    have neq : decide (m+1=run.word.bits.length)=false:=by simp; omega
    simp only [Nat.add_eq_zero,Nat.one_ne_zero,and_false,ite_false,neq] at h
    rw [h]
    congr 1
    have he:=Tile.Construction.Passes.Delay.ReturnParents.nonfinal_exit_full run.mode run.parity
        run.finalState
      (m+2) (by omega)
    rw [show m+2-1=m+1 by omega] at he
    have nozero : decide (m+1=0)=false:=by simp
    rw [nozero,← he]
    change translateMove (pos ((-1+32*((m+2 : Nat) : Int))-31) 0 0) _=
      translateMove (pos (32*((m+1 : Nat) : Int)) 0 0) _
    congr 2
    push_cast
    ring


private theorem tail_segment_extended (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    ∃rest,tailSegment run m++tailSegments run m++tailHead run=
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
        (decide (m+1=run.word.bits.length)) (decide (m=0))).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
  obtain ⟨rest,post⟩:=List.head?_eq_some_iff.mp (tail_after_segment_head run cont m bound)
  refine ⟨rest,?_⟩
  rw [List.append_assoc,post,tail_segment_shift]
  simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves,List.map_append,
      List.map_singleton,
    List.singleton_append,List.append_assoc]
  rfl


private theorem tail_segment_native_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (m : Nat) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=
      (Position.translate (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n).1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (decide (m+1=run.word.bits.length)) (decide (m=0)) n).2) := by
  have length:=tail_segment_length run (decide (m+1=run.word.bits.length))
    (-1+32*((m+1 : Nat) : Int))
  have lookup : (native run)[r.index.val]?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n)) := by
    rw [cut,index]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change n<(tailSegment run m).length; exact hn.trans_le
                                        length.ge),
      tail_segment_shift,List.getElem?_map,segment_source_lookup run _ _ n hn]
    rfl
  have bound : r.index.val<(native run).length:=(sourceIndex run phase key r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [source_move run phase key r source]
  change ((native run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[r.index.val].2)=_
  rw [value]
  rfl



private theorem segment_range_prefix (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n≤78) (q : Position 3)
    (member : q∈(Finset.range n).image
      (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final j).1)) :
    q∈((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0).take n).map Prod.fst := by
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp member
  have bound : j<n:=Finset.mem_range.mp hj
  have length:=tail_segment_length run first 31
  let move:=Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final j
  refine List.mem_map.mpr ⟨move,?_,he⟩
  apply List.mem_take_iff_getElem.mpr
  refine ⟨j,by simp only [length]; omega,?_⟩
  exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
    (segment_source_lookup run first final j (by omega)))


private theorem tail_segment_occupied_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5))
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q∈Tile.Construction.Passes.Delay.SegmentConsumer.segmentOccupied run.mode run.parity
        run.finalState
      (decide (m+1=run.word.bits.length)) (decide (m=0)) n)
    (position : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0) q)=
      (history.placement c).position) : False := by
  change q∈Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial (decide (m=0)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
        run.mode run.parity
      run.finalState (decide (m+1=run.word.bits.length)) (decide (m=0)) j).1) at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · simp only [Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial,Finset.mem_insert,
      Finset.mem_singleton] at initial
    rcases initial with producer | guard
    · have mem : q=pos 31 8 5:=producer
      have pq : Position.translate (pos (32*(m : Int)) 0 0) q=
          pos (-1+32*((m+1 : Nat) : Int)) 8 5 := by
        rw [mem]
        funext axis
        fin_cases axis <;> simp [Position.translate_apply,pos] <;> ring
      have preMember : Position.translate (pos (32*(m : Int)) 0 0) q∈pre.map Prod.fst := by
        cases last : pre.getLast? with
        | none => rw [last] at previous; cases previous
        | some v =>
          rw [last] at previous
          have vp : v.1=pos (-1+32*((m+1 : Nat) : Int)) 8 5:=Option.some.inj previous
          exact List.mem_map.mpr ⟨v,List.mem_of_getLast? last,vp.trans pq.symm⟩
      have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run phase key
          cont r source pre (tailSegment run m)
        (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
        index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw
                    [len]; omega)
        _ (List.mem_map.mpr (by
          obtain ⟨v,hv,hpos⟩:=List.mem_map.mp preMember
          exact ⟨v,List.mem_append_left _ hv,hpos⟩))
      exact fresh (position ▸ blocked)
    · by_cases zero : m=0
      · have qzero : q=pos (-1) 8 4:=by simpa only [zero,decide_true,ite_true] using guard
        have blocked:=outgoing_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=pos (-1) 8 4 := by
          rw [qzero,zero]
          funext axis
          fin_cases axis <;> simp [Position.translate_apply,pos]
        rw [same] at position
        exact fresh (position ▸ blocked)
      · have qguide : q=pos (-1) 8 6:=by simpa only [zero,decide_false,Bool.false_eq_true,ite_false]
          using guard
        let column : Fin run.word.bits.length:=⟨m-1,by omega⟩
        have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
            (c:=column.val) column.isLt
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=
            Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
          rw [qguide,col]
          funext axis
          have mc : (m : Int)=(column.val : Int)+1:=by dsimp [column]; omega
          fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
        rw [same] at position
        exact tail_guide_not_birth T c hc a ha r registered run phase key cont source column
            position
  · have native:=segment_range_prefix run (decide (m+1=run.word.bits.length)) (decide (m=0)) n
      (by omega) q earlier
    have member : Position.translate (pos (32*(m : Int)) 0 0) q∈
        ((tailSegment run m).take n).map Prod.fst := by
      rw [tail_segment_shift,← List.map_take,List.map_map]
      obtain ⟨v,hv,hpos⟩:=List.mem_map.mp native
      exact List.mem_map.mpr ⟨v,hv,by rw [← hpos]; rfl⟩
    have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run phase key cont
        r source pre (tailSegment run m)
      (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
      index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                  (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw [len]; omega)
      _ (by
        obtain ⟨v,hv,hpos⟩:=List.mem_map.mp member
        exact List.mem_map.mpr ⟨v,List.mem_append_right _ hv,hpos⟩)
    exact fresh (position ▸ blocked)



private theorem tail_target_at (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (next : PhysicalMove 3 Label) (lookup : (native run)[r.index.val+1]?=some next) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(next.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
          r.frame.turn next.2) := by
  have more : r.index.val+1<(native run).length:=(List.getElem?_eq_some_iff.mp lookup).1
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,same⟩:=
    tail_serial_target run phase key cont r source ref more
  refine ⟨after,graph,href,hpar,none,frame,pred,?_⟩
  have afterSource : after.source=.delayIdle run phase key:=same.trans source
  have move:=source_move run phase key after afterSource
  have lookup' : (native run)[after.index.val]?=some next:=by rwa [index]
  have bound : after.index.val<(native run).length:=(sourceIndex run phase key after
      afterSource).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup')
  change after.localMove=((native run)[after.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile after.frame.turn
        (native run)[after.index.val].2) at move
  rw [value,frame] at move
  exact move


private theorem raw_tail_serial_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (out : Direction 3) (next : PhysicalMove 3 Label)
    (direction : (raw.parent c).direction.opposite=out)
    (lookup : (native run)[r.index.val+1]?=some next)
    (edge : nbr r.position out=r.frame.place next.1)
    (receiver : ∃g, r.tile out=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre out.opposite (some g)=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2}) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  obtain ⟨g,output,singleton⟩:=receiver
  have labelEq : label=g:=Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,frame,pred,move⟩:=tail_target_at run phase key cont r source
    (.birth (history.rank c)) next lookup
  have child : (history.placement c).tile=after.tile := by
    have hm:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq,singleton] at hm
    change _=after.localMove.2
    rw [move]
    exact Finset.mem_singleton.mp hm
  have afterEdge : nbr r.position out=after.position := by
    change nbr r.position out=after.frame.place after.localMove.1
    rw [move,frame]
    exact edge
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=out.opposite:=tail_input_of_neighbor after out.opposite
    (by rw [predecessor,← afterEdge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans afterEdge) child⟩
  · rw [incoming,← afterEdge]; exact nbr_nbr_opposite _ _
  · refine ⟨g,?_,?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming,Direction.opposite_opposite]; exact output


/-- The two segment flags of tail column `m`: last column of the word, first column. -/
private abbrev tailFirst (run : DelayRun) (m : Nat) : Bool := decide (m+1=run.word.bits.length)
private abbrev tailFinal (m : Nat) : Bool := decide (m=0)

private theorem tail_segment_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_segment_native_move run phase key cont r source m pre n hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState
    (tailFirst run m) (tailFinal m) n).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
      (tailFirst run m) (tailFinal m) n
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · obtain blocked | empty:=Tile.Construction.Passes.Delay.SegmentConsumer.source_other_blocked
                      run.mode run.parity
      run.finalState _ _ n hn d selected
    · have world : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (nbr (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1 d))=
          (history.placement c).position := by
        rw [← route_nbr_translate,← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1))
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he]
        rw [position,Occurrence.position,move]
      exact False.elim (tail_segment_occupied_not_birth T c hc a (hc ▸ ha) r registered
        run phase key cont source m hm pre n hn cut index previous fresh _ blocked world)
    · rw [empty] at face
      cases face


private theorem raw_tail_segment_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let first:=decide (m+1=run.word.bits.length)
  let final:=decide (m=0)
  let out:=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n
  let next:=translateMove (pos (32*(m : Int)) 0 0)
    (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
        first final (n+1))
  have direction:=tail_segment_direction T c hc a ha parent r registered run phase key cont source
    m hm pre n hn cut index previous
  obtain ⟨rest,extended⟩:=tail_segment_extended run cont m hm
  have whole : native run=pre++
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
          first final).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
    calc
      native run=pre++(tailSegment run m++tailSegments run m++tailHead run) := by
        simpa only [List.append_assoc] using cut
      _=_ := by rw [extended]; simp only [first,final,List.append_assoc]
  have nextBound : n+1<(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode
      run.parity
      run.finalState first final).length := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves_length]
    omega
  have nativeLookup : (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity
      run.finalState first final)[n+1]?=some
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)) := by
    simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove,
        List.getElem?_eq_getElem nextBound,Option.getD_some]
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [whole,index,show pre.length+n+1=pre.length+(n+1) by omega]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa only [List.length_map] using nextBound),
      List.getElem?_map,nativeLookup]
    rfl
  have move:=tail_segment_native_move run phase key cont r source m pre n hn cut index
  have localEdge : nbr
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1 out=
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)).1 := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position,
        Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position]
    exact (Tile.Construction.Passes.Delay.SegmentIndexedGeometry.segment_edge_geometry first
        final n hn).1
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move]
    change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate,localEdge]
    rfl
  obtain ⟨g,output,singleton⟩:=segment_edge_receiver_star run.mode run.parity run.finalState cont
    first final n hn r.frame.turn
  change (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final n).2 out=some g at output
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
        run.finalState first final n).2 out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact singleton



private theorem head_source_lookup (run : DelayRun) (n : Nat) (hn : n<51) :
    (tailHead run)[n]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  unfold Tile.Construction.Passes.Delay.HeadIndexed.sourceMove
      Tile.Construction.Passes.Delay.HeadIndexed.sourceMoves
  change (tailHead run)[n]?=some (((tailHead run++[_])[n]?).getD _)
  rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl


private theorem tail_head_native_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState n).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
            n).2) := by
  have lookup : (native run)[r.index.val]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
    rw [cut,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      head_source_lookup run n hn]
  have bound : r.index.val<(native run).length:=(sourceIndex run phase key r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [source_move run phase key r source]
  change ((native run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[r.index.val].2)=_
  rw [value]


private theorem tail_head_occupied_not_birth (run : DelayRun) (phase : Nat)
    (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5))
    (q : Position 3) (occupied : q∈Tile.Construction.Passes.Delay.HeadConsumer.headOccupied
      run.mode run.parity run.finalState n) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_segment_prefix run phase key cont r source pre (tailHead run) [] n
    (by simpa only [List.append_nil] using cut) index
    (by simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)
  change q∈({pos (-1) 8 5} : Finset (Position 3)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
        run.parity run.finalState j).1)
    at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · have hq : q=pos (-1) 8 5:=Finset.mem_singleton.mp initial
    cases last : pre.getLast? with
    | none => rw [last] at previous; cases previous
    | some v =>
      rw [last] at previous
      have vp : v.1=pos (-1) 8 5:=Option.some.inj previous
      exact List.mem_map.mpr ⟨v,List.mem_append_left _ (List.mem_of_getLast? last),vp.trans hq.symm⟩
  · obtain ⟨j,hj,he⟩:=Finset.mem_image.mp earlier
    have bound : j<n:=Finset.mem_range.mp hj
    let move:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState j
    have member : move∈(tailHead run).take n := by
      apply List.mem_take_iff_getElem.mpr
      refine ⟨j,?_,?_⟩
      · simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
          List.length_map,List.length_finRange,
          Tile.Construction.Passes.Delay.HeadGeometry.head_length]
        omega
      · exact Option.some.inj ((List.getElem?_eq_getElem (by
          simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
              List.length_map,List.length_finRange,
            Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).symm.trans
                (head_source_lookup run j (by omega)))
    exact List.mem_map.mpr ⟨move,List.mem_append_right _ member,he⟩


private theorem tail_head_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (cut : native run=pre++tailHead run) (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i) := by
  have hn : i.val<51:=lt_of_lt_of_eq i.isLt Tile.Construction.Passes.Delay.HeadGeometry.head_length
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_head_native_move run phase key cont r source pre i.val hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      i.val).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · by_cases incoming : d=Tile.Construction.Passes.Delay.HeadGeometry.headIncoming i
    · have blocked:=Tile.Construction.Passes.Delay.HeadConsumer.head_predecessor_occupied run.mode
        run.parity run.finalState i
      have eqpos := Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i
      have member : nbr (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
          run.finalState i.val).1 d∈
          Tile.Construction.Passes.Delay.HeadConsumer.headOccupied run.mode run.parity
              run.finalState i.val := by
        rw [eqpos,incoming]
        exact blocked
      have occupied:=tail_head_occupied_not_birth (code:=code) (hcode:=hcode) (hseed:=hseed) run
          phase key cont r source pre i.val hn cut index previous _ member
      have world : r.frame.place (nbr
          (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
              i.val).1 d)=
          (history.placement c).position := by
        rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
            run.parity run.finalState i.val).1)
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he,position,Occurrence.position,move]
      exact False.elim (fresh (world ▸ occupied))
    · have empty:=Tile.Construction.Passes.Delay.HeadConsumer.head_other_empty run.mode run.parity
        run.key i d incoming selected
      rw [Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i] at face
      change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode
          run.parity run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 i d).map _=some label at face
      rw [empty] at face
      cases face



private theorem raw_tail_head_internal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (more : i.val+1<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let out:=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  let next:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      (i.val+1)
  have bound : i.val<51:=by omega
  have nextBound : i.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length :=
    lt_of_lt_of_eq more Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm
  let nextIndex : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length:=⟨i.val+1,nextBound⟩
  have direction:=tail_head_direction T c hc a ha parent r registered run phase key cont source pre
      i cut index previous
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [cut,index,show pre.length+i.val+1=pre.length+(i.val+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
          head_source_lookup run (i.val+1) more]
  have move:=tail_head_native_move run phase key cont r source pre i.val bound cut index
  have nativeNow:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState i
  have nativeNext:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState nextIndex
  change next=_ at nativeNext
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move,nativeNow,nativeNext]
    change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.headPosition i))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=r.frame.place
          (Tile.Construction.Passes.Delay.HeadGeometry.headPosition nextIndex)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    exact congrArg r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.head_internal_geometry
        i nextBound).1
  have output:=Tile.Construction.Passes.Delay.HeadConsumer.head_output_face run.mode run.parity
      run.key i nextBound
  change Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
      run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0 i out=_ at output
  have nativeReceiver:=Tile.Construction.Passes.Delay.HeadReceivers.delayFamily_headEdge_fibre
    run.mode run.parity run.finalState cont i nextBound
  have receiver:=star_singleton_of_native run.mode run.parity run.key i.val r.frame.turn
      out.opposite _ nativeReceiver
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.route run.mode run.parity run.key (.headEdge i.val)) r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move,nativeNow]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
        run.key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
          run.key) (-1) 0 i out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    rw [nativeNext]
    exact receiver


private theorem tail_final_cut (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃pre, native run=pre++tailHead run ∧ r.index.val=pre.length+50 ∧
      pre.getLast?.map Prod.fst=some (pos (-1) 8 5) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
  rw [source_length] at sourceLength
  have lastNative : r.index.val+1=(native run).length:=last.trans sourceLength
  have afterFork : prefixLength run<r.index.val := by
    have split:=congrArg List.length (source_decomposition run)
    simp only [List.length_append,List.length_singleton,length] at split
    change (idlePrefix run).length<r.index.val
    omega
  rcases tail_source_cut run phase key cont r source afterFork with
    ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
  · have segmentLength : (tailSegment run m).length=78:=tail_segment_length run _ _
    rw [cut,List.length_append,List.length_append,List.length_append,segmentLength,length,index]
        at lastNative
    omega
  · rw [cut,List.length_append,length,index] at lastNative
    have hn50 : n=50:=by omega
    exact ⟨pre,cut,hn50 ▸ index,previous⟩

private def tailLastHead : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
    (-1) 0).length :=
  ⟨50,lt_of_lt_of_eq (by decide : 50<51)
      Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm⟩


private theorem tail_final_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(pos (-1) 18 0,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        r.frame.turn
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
          run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 tailLastHead)) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run phase key cont r source last
  have move:=tail_head_native_move run phase key cont r source pre 50 (by omega) cut index
  have native:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState tailLastHead
  change Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      50=_ at native
  have point:=(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead
    (by simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).1
  rw [native] at move
  simpa only [point,DelayRun.key] using move


private theorem tail_next_parity (run : DelayRun) : run.next.parity=run.parity.flip := by
  rcases run with ⟨w,f,mu,p,g⟩
  have h : g%2=0 ∨ g%2=1:=by omega
  rcases h with h | h
  · have hn : (g+1)%2=1:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]
  · have hn : (g+1)%2=0:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]


private theorem tail_next_target (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.predecessorPosition=r.position ∧
      nbr r.position zp=after.position ∧
      after.tile=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.parity.flip
          (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key)) := by
  have hw : run.word.bits≠[] := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact h
  have sameLength : run.next.word.bits.length=run.word.bits.length := by
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1)).length=
      (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length
    rw [Tile.Construction.Passes.Delay.Word.stageRow_length,
        Tile.Construction.Passes.Delay.Word.stageRow_length]
  have nonempty : 0<run.next.word.bits.length := by
    rw [sameLength]
    exact List.length_pos_of_ne_nil hw
  have hwNext : run.next.word.bits≠[]:=List.ne_nil_of_length_pos nonempty
  let col : Fin run.next.word.bits.length:=⟨0,nonempty⟩
  let piece:=SourcePiece.delayStation run.next col
  have column : columnOrigin run.next.word.bits.length 0=pos 0 0 0 := by
    simpa [pos] using Tile.Construction.Dispatch.Cube.columnOrigin_coords run.next.word.bits.length
        0 nonempty
  have head : (piece.moves run.next.frame.turn).head?=some
      (pos (-1) 1 1,delayTile run.next.frame.turn
        (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
            (run.next.word.bits[0]'nonempty) .lu)) := by
    change ((Tile.Construction.Passes.Delay.Station.stationPiece run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)).map
      (fun m=>(Position.translate (columnOrigin run.next.word.bits.length 0) m.1,
        delayTile run.next.frame.turn m.2))).head?=_
    rw [List.head?_map]
    rw [Tile.Construction.Arm.Parents.delay_station_head run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)]
    rw [column]
    simp only [Option.map_some,Prod.fst,Prod.snd]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  have pieceNonempty : 0<(piece.moves run.next.frame.turn).length := by
    cases he : piece.moves run.next.frame.turn with
    | nil => rw [he] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,r.ref,piece,run.next.frame,rfl,hwNext,
    ⟨0,pieceNonempty⟩,none,rfl⟩
  have afterMove : after.localMove=(pos (-1) 1 1,delayTile run.next.frame.turn
      (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
          (run.next.word.bits[0]'nonempty) .lu)) := by
    change (piece.moves run.next.frame.turn)[0]'pieceNonempty=_
    have lookup := head
    rw [List.head?_eq_getElem?] at lookup
    exact Option.some.inj ((List.getElem?_eq_getElem pieceNonempty).symm.trans lookup)
  have frame : r.frame=run.frame := by
    have h:=r.frame_eq
    rw [source] at h
    exact h
  have move:=tail_final_move run phase key cont r source last
  have old : r.position=r.frame.place (pos (-1) 18 0) := by rw [Occurrence.position,move]
  have predecessor : after.predecessorPosition=r.position := by
    change run.next.frame.place (Position.translate (columnOrigin run.next.word.bits.length 0)
        (pos (-1) 1 0))=r.position
    rw [column,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,old,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos]
  have edge : nbr r.position zp=after.position := by
    change nbr r.position zp=run.next.frame.place after.localMove.1
    rw [afterMove,old,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    rw [← Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp r.frame.turn]
    change nbr (r.frame.place (pos (-1) 18 0)) (Tile.Construction.Family.OwnedFrame.turnJ
        r.frame.turn zp)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,nbr,Direction.step,zp,pos,
      AxisSign.coefficient,Pi.single_apply]
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source]
    rfl
  refine ⟨after,SourceGraph.handoff r after hand last rfl rfl,rfl,rfl,rfl,predecessor,edge,?_⟩
  change after.localMove.2=_
  rw [afterMove]
  have turn : run.next.frame.turn=r.frame.turn := by rw [frame]; rfl
  rw [turn,tail_next_parity,← idle_next_control run phase key]
  rfl




open Tile.Construction.Select.SeamLifts


private theorem raw_tail_final_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run phase key cont r source last
  have notMore :
      ¬tailLastHead.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length := by
    simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]
    omega
  have direction : (raw.parent c).direction.opposite=zp := by
    have h:=tail_head_direction T c hc a ha parent r registered run phase key cont source pre
        tailLastHead cut index previous
    rw [(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead notMore).2.1,
      Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
    exact h
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  let g : Label:=.north run.mode (.lo run.parity.flip
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key) 3)
  have output : r.tile zp=some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      g r.frame.turn) := by
    change r.localMove.2 zp=_
    rw [tail_final_move run phase key cont r source last]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
    rw [show ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm zp=zp
        from by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).injective
      rw [Equiv.apply_symm_apply,Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp]]
    rw [Tile.Construction.Passes.Delay.HeadConsumer.head_final_output run.mode run.parity run.key
        tailLastHead notMore]
    rfl
  have labelEq : label=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r.frame.turn :=
    Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,pred,edge,tile⟩:=
    tail_next_target run phase key cont r source (.birth (history.rank c)) last
  have child : (history.placement c).tile=after.tile := by
    have member:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq] at member
    change
        (history.placement
        c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn))
          at member
    rw [star_lo3_fibre] at member
    exact (Finset.mem_singleton.mp member).trans tile.symm
  have incoming : after.inputFace=zm := tail_input_of_neighbor after zm
    (by rw [pred,← edge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,pred.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [incoming,← edge]; exact nbr_nbr_opposite _ _
  · refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,
      ?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming]; exact output



private abbrev prefixShift (run : DelayRun) := pos (-1+32*(run.word.bits.length : Int)-31) 0 0
private theorem prefix_count (run : DelayRun) :
    prefixLength run=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState := by
  change (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key _ _).length=_
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift,List.length_map]
  simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.length_map,
      List.length_finRange,
    Tile.Construction.Passes.Delay.PrefixIndexed.count,DelayRun.key]
private theorem prefix_lookup (run : DelayRun) (n : Nat) (hn : n<prefixLength run) :
    (idlePrefix run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          n)) := by
  have bound : n<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState := by
      rwa [←prefix_count]
  change (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key _ _)[n]?=_
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift,List.getElem?_map]
  have h : n<(Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key 31 0).length := by
    simpa only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.length_map,
        List.length_finRange,
      Tile.Construction.Passes.Delay.PrefixIndexed.count,DelayRun.key] using bound
  dsimp only [DelayRun.key] at h
  simp only [Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove,List.getElem?_eq_getElem h,
    Option.getD_some,Option.map_some,DelayRun.key,prefixShift]
private theorem prefix_native_lookup (run : DelayRun) (n : Nat) (hn : n<prefixLength run) :
    (native run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          n)) := by
  rw [source_decomposition,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (show n<(idlePrefix run).length from hn)]
  exact prefix_lookup run n hn
private theorem prefix_local_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
        (hn : r.index.val<prefixLength run) :
    r.localMove=(Position.translate (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          r.index.val).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
            r.index.val).2) := by
  have move:=source_move run phase key r source
  have lookup:=prefix_native_lookup run r.index.val hn
  have bound:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at bound
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  simpa only [sourceIndex,eq,translateMove] using move
private theorem translated_nbr (v q : Position 3) (d : Direction 3) :
    nbr (Position.translate v q) d=Position.translate v (nbr q d) := by
  funext a
  simp only [nbr,Position.translate_apply]
  omega

private theorem prefix_back (run : DelayRun) (phase : Nat)
    (key : (keyOf run.finalState)=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState))
        (index : r.index.val=i.val) :
    nbr r.position (r.frame.direction (Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
        (keyOf run.finalState) i))=
      r.predecessorPosition := by
  have hn : r.index.val<prefixLength run:=by rw [index,prefix_count];exact i.isLt
  have move:=prefix_local_move run phase key r source hn
  have hat:=Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
      run.finalState i
  have hlive : (keyOf run.finalState).live=true:=by rw[key];rfl
  have canonical : nbr (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity
      run.finalState i.val).1
      (Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming (keyOf run.finalState) i)=
        if i.val=0 then pos 31 1 0 else
          (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity
              run.finalState (i.val-1)).1 := by
    by_cases zero : i.val=0
    · rw [if_pos zero]
      have h:=Tile.Construction.Passes.Delay.PrefixIndexed.predecessor_occupied run.mode run.parity
          run.finalState hlive i
      rw [hat]
      change nbr _ _=pos 31 1 0
      simpa only [Tile.Construction.Passes.Delay.PrefixIndexed.prefixOccupied,
        Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied,zero,Finset.range_zero,
            Finset.image_empty,
        Finset.union_empty,Finset.mem_singleton] using h
    · rw [if_neg zero]
      have previous:=Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState
        ⟨i.val-1,by have:=i.isLt;omega⟩
            (by change i.val-1+1<Tile.Construction.Passes.Delay.PrefixIndexed.count
                    run.finalState;have :=i.isLt;omega)
      have same : (⟨i.val-1+1,by have:=i.isLt;omega⟩ : Fin
          (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState))=i :=
        Fin.ext (by change i.val-1+1=i.val;omega)
      rw [same] at previous
      rw [hat,previous.2,←previous.1,nbr_nbr_opposite]
      exact (congrArg Prod.fst (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode
          run.parity run.finalState ⟨i.val-1,by omega⟩)).symm
  rw [Occurrence.position,move,index]
  change nbr (r.frame.place (Position.translate (prefixShift run) _))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn _)=_
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr,canonical]
  change r.frame.place _=r.frame.place r.predecessorLocal
  congr 1
  unfold Occurrence.predecessorLocal
  by_cases zero : i.val=0
  · rw [dif_pos (index.trans zero),if_pos zero,source]
    change Position.translate (prefixShift run) (pos 31 1 0)=
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 1 0)
    have nonempty:=r.nonemptyWord
    rw [source] at nonempty
    change run.word.bits≠[] at nonempty
    have positive:=List.length_pos_of_ne_nil nonempty
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
    funext a
    fin_cases a <;> simp [prefixShift,Position.translate_apply,pos] <;> omega
  · rw [dif_neg (by omega),if_neg zero]
    have nbound : r.index.val-1<prefixLength run := by omega
    have lookup:=prefix_native_lookup run (r.index.val-1) nbound
    have moves : r.source.moves r.frame.turn=(native run).map fun m=>
        (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
      rw [source];simp only [SourcePiece.moves,native,DelayRun.key,key];rfl
    simp only [moves,List.getElem_map]
    have bound : r.index.val-1<(native run).length:=by
        have:=(sourceIndex run phase key r source).isLt;change r.index.val<(native run).length
        at this;omega
    have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
    rw [eq,index]
    rfl

private theorem prefix_noninput (run : DelayRun) (phase : Nat)
    (key : (keyOf run.finalState)=.idle phase)
    (i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState)) (d : Direction 3)
        (g : Label)
    (face : (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
        (keyOf run.finalState) 31 0 i) d=some g)
    (notInput : d≠Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
        (keyOf run.finalState) i) :
    d=Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing (keyOf run.finalState) i := by
  rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g face
      with
    incoming | ⟨more,out,label⟩ | ⟨last,final⟩
  · exact False.elim (notInput incoming.1)
  · simpa only [Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing,more,↓reduceDIte]
      using out
  · have final':=final
    have pf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (keyOf run.finalState)=
        some (xm,.route run.mode run.parity (keyOf run.finalState) .tailFork) := by rw[key];rfl
    have final' : xm=d ∧ .route run.mode run.parity (keyOf run.finalState) .tailFork=g :=
      Prod.mk.inj (Option.some.inj (pf.symm.trans final))
    have hf : (keyOf run.finalState).final=false := by rw[key];rfl
    simpa only [Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing,last,↓reduceDIte,hf,
        Bool.false_eq_true,ite_false] using final'.1.symm

private theorem fork_native_lookup (run : DelayRun) :
    (native run)[prefixLength run]?=some (pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
          (keyOf run.finalState)) := by
  rw [source_decomposition,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by rfl : (idlePrefix run).length≤prefixLength run)]
  simp only [prefixLength,Nat.sub_self,List.singleton_append,List.getElem?_cons_zero]
  rfl

private theorem prefix_cont_lookup (run : DelayRun) (n : Nat) (hn : n≤prefixLength run) :
    (native run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMove run.mode run.parity
          run.finalState n)) := by
  by_cases more : n<prefixLength run
  · rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
      run.finalState n
      (by rwa [←prefix_count])]
    exact prefix_native_lookup run n more
  · have eq : n=prefixLength run:=by omega
    rw [eq,fork_native_lookup,prefix_count,
        Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork]
    congr 1
    apply Prod.ext
    · funext a
      fin_cases a <;> simp [prefixShift,translateMove,
        Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove,Position.translate_apply,
            pos] <;> ring
    · rfl

/-- Actual prefix contacts use the complete original whole-star receiver;
its assigned input is excluded by the actual predecessor cell. -/
private theorem raw_idle_prefix_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : (keyOf run.finalState)=.idle phase)
    (source : r.source=.delayIdle run phase key) (inside : r.index.val<prefixLength run) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  let i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState):=⟨r.index.val,by
      rwa [←prefix_count]⟩
  have move:=prefix_local_move run phase key r source inside
  have hat:=Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
      run.finalState i
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change r.localMove.2 e=some label at face
  rw [move,show r.index.val=i.val from rfl,hat,he] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
      Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,labelEq⟩:=Option.map_eq_some_iff.mp face
  have notInput : d≠Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
      (keyOf run.finalState) i := by
    intro eq
    have back:=prefix_back run phase key r source i rfl
    rw [←eq] at back
    apply fresh
    rw [position,he]
    change nbr r.position (r.frame.direction d)∈_
    rw [back]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.outgoing r : AuthSource code hcode hseed)
  have out:=prefix_noninput run phase key i d g nativeFace notInput
  have direction : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      (Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing (keyOf run.finalState)
          i):=he.trans (congrArg _ out)
  let next:=translateMove (prefixShift run)
    (Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMove run.mode run.parity run.finalState
        (i.val+1))
  have lookup : (native run)[r.index.val+1]?=some next:=prefix_cont_lookup run _
      (by change r.index.val+1≤prefixLength run;omega)
  have edge : nbr r.position e=r.frame.place next.1 := by
    rw [Occurrence.position,move,direction]
    change nbr (r.frame.place (Position.translate (prefixShift run) _))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn _) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr]
    congr 1
    dsimp only [next,translateMove]
    congr 1
    by_cases more : i.val+1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState
    · rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
        run.finalState (i.val+1) more,
        show r.index.val=i.val from rfl,hat,
        Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
            run.finalState ⟨i.val+1,more⟩]
      exact (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState i more).1
    · have last : i.val+1=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState:=by
        have:=i.isLt;omega
      rw [show r.index.val=i.val from rfl,
        ←Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState i.val i.isLt,
        Tile.Construction.Passes.Delay.ContinuingIndexed.last_position run.mode run.parity
            run.finalState cont i last,
        last,Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork,
        Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing, dif_neg more]
      simp only [show (keyOf run.finalState).final=false from by rw[key];rfl,Bool.false_eq_true,
          ite_false]
      change nbr (pos 32 8 5) xm=pos 31 8 5
      decide
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source e next
      rfl lookup edge
  refine ⟨label,?_,?_⟩
  · change r.localMove.2 e=some label
    rw [move,show r.index.val=i.val from rfl,hat,he]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply,nativeFace,Option.map_some]
    exact congrArg some labelEq
  · rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g
      nativeFace with
      input | ⟨more,output,eq⟩ | ⟨last,final⟩
    · exact False.elim (notInput input.1)
    · have
        nativeReceiver:=Tile.Construction.Passes.Delay.PrefixReceivers.delayFamily_prefixEdge_fibre
        run.mode run.parity run.finalState (by rw [show keyOf run.finalState=(keyOf run.finalState)
                                                from rfl,key];rfl)
        i more (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState i
            more).2
      ext t
      rw [direction,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
      have outputDir : Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing
          (keyOf run.finalState) i=d:=out.symm
      rw [outputDir]
      rw [←labelEq,←eq]
      have edgeEq : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge run.mode
          run.parity (keyOf run.finalState) i.val=
          edgeLabel run.mode run.parity phase i.val := by
              simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,key];done
      rw [edgeEq]
      change t∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (edgeLabel run.mode run.parity phase i.val) r.frame.turn)) ↔ _
      rw [star_idle_edge_fibre]
      have incoming : d.opposite=Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
          (keyOf run.finalState) ⟨i.val+1,more⟩:=by
        rw [out];exact (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry
            run.finalState i more).2.symm
      have fibre:=nativeReceiver
      rw [edgeEq] at fibre
      rw [out]
      rw [fibre]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨u,rfl,rfl⟩
        dsimp only [next,translateMove]
        rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState (i.val+1) more,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
              run.finalState ⟨i.val+1,more⟩]
      · intro ht
        refine ⟨_,rfl,?_⟩
        rw [ht]
        dsimp only [next,translateMove]
        rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState (i.val+1) more,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
              run.finalState ⟨i.val+1,more⟩]
    · have pf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (keyOf run.finalState)=
          some (xm,.route run.mode run.parity (keyOf run.finalState) .tailFork) := by rw[key];rfl
      have final' : xm=d ∧ .route run.mode run.parity (keyOf run.finalState) .tailFork=g :=
        Prod.mk.inj (Option.some.inj (pf.symm.trans final))
      have lastCount : i.val+1=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState:=by
          change ¬i.val+1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState
          at last;have:=i.isLt;omega
      rw [he,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite,←labelEq,
          ←final'.2,←final'.1]
      change Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (.route run.mode run.parity (keyOf run.finalState) .tailFork) r.frame.turn))=_
      rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
      change Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn xp)
        (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.tail run.mode run.parity (keyOf run.finalState)) r.frame.turn))=_
      rw [Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre r.frame.turn
          run.mode run.parity run.finalState cont]
      dsimp only [next,translateMove]
      rw [lastCount,Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork]
      rfl

private theorem fork_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (index : r.index.val=prefixLength run) :
    r.localMove=(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)) := by
  have move:=source_move run phase key r source
  have bound:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at bound
  have lookup:=fork_native_lookup run
  rw [←index] at lookup
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  simpa only [sourceIndex,eq,DelayRun.key] using move

private theorem fork_back (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (index : r.index.val=prefixLength run) :
    nbr r.position (r.frame.direction xp)=r.predecessorPosition := by
  have live : run.key.live=true:=by rw[key];rfl
  have positive : 0<prefixLength run := by
    rw [prefix_count]
    exact Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos 31 0 run.key live
  have previous:=prefix_native_lookup run (r.index.val-1) (by omega)
  have bound : r.index.val-1<(native run).length:=by
    have:=(sourceIndex run phase key r source).isLt
    change r.index.val<(native run).length at this
    omega
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans previous)
  have moves : r.source.moves r.frame.turn=(native run).map fun m=>
      (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
    rw [source];simp only [SourcePiece.moves,native,key];rfl
  have pred : r.predecessorLocal=Position.translate (prefixShift run) (pos 32 8 5) := by
    unfold Occurrence.predecessorLocal
    rw [dif_neg (by omega)]
    simp only [moves,List.getElem_map,eq,translateMove]
    congr 1
    have endeq : r.index.val-1+1=Tile.Construction.Passes.Delay.PrefixIndexed.count
        run.finalState := by rw [←prefix_count];omega
    have last:=Tile.Construction.Passes.Delay.ContinuingIndexed.last_position run.mode run.parity
        run.finalState
      (idle_cont run phase key) ⟨r.index.val-1,by rw [←prefix_count];omega⟩ endeq
    rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
        run.finalState _
      (by change r.index.val-1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState;rw
              [←prefix_count];omega)] at last
    exact last
  rw [Occurrence.position,fork_move run phase key r source index,Occurrence.predecessorPosition,
      pred]
  change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn xp)=_
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext a
  fin_cases a <;> simp [prefixShift,nbr,Position.translate_apply,Direction.step,xp,pos,
    AxisSign.coefficient] <;> ring

private theorem raw_idle_fork_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) (index : r.index.val=prefixLength run) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  have move:=fork_move run phase key r source index
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd] at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      d:=(Equiv.apply_symm_apply _ _).symm
  have choices : d=xp ∨ d=zm ∨ d=zp := by
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode
        run.parity run.key d).map _=some label at face
    by_contra h
    have hp : d≠xp:=fun hp=>h (Or.inl hp)
    have hm : d≠zm:=fun hm=>h (Or.inr (Or.inl hm))
    have hz : d≠zp:=fun hz=>h (Or.inr (Or.inr hz))
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,hp,hm,hz,
        ite_false,Option.map_none] at face
    cases face
  have nonempty : 0<run.word.bits.length := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have direction : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      zm := by
    rcases choices with hp | hm | hz
    · have back:=fork_back run phase key r source index
      apply False.elim
      apply fresh
      rw [position,he,hp]
      change nbr r.position (r.frame.direction xp)∈_
      rw [back]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact he.trans (congrArg _ hm)
    · let column : Fin run.word.bits.length:=⟨run.word.bits.length-1,by omega⟩
      have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
          (c:=column.val) column.isLt
      have cap : nbr r.position e=r.frame.place
          (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6)) := by
        rw [he,hz,Occurrence.position,move]
        change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zp)=_
        rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        rw [col]
        funext a
        fin_cases a <;> simp [nbr,Position.translate_apply,Direction.step,zp,pos,
          AxisSign.coefficient,column] <;> omega
      exact False.elim (tail_guide_not_birth T c hc a (hc ▸ ha) r registered run phase key cont
          source
        column (cap.symm.trans position.symm))
  let next:=translateMove (prefixShift run)
    (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove run.mode run.parity run.finalState)
  have first := (Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0)) run.mode
        run.parity run.finalState
    cont run.word.bits.length run.word.bits.length le_rfl).2
  rw [if_neg (by omega : run.word.bits.length≠0),show decide
      (run.word.bits.length=run.word.bits.length)=true by simp] at first
  rw [←Tile.Construction.Passes.Delay.ReturnParents.prefix_lower_full run.mode run.parity
      run.finalState run.word.bits.length nonempty] at first
  change (tailSegments run run.word.bits.length++tailHead run).head?=some next at first
  obtain ⟨rest,first⟩:=List.head?_eq_some_iff.mp first
  have split : native run=idlePrefix run++
      (pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)::next::rest := by
    rw [source_decomposition]
    simp only [List.append_assoc]
    rw [first]
    rfl
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [split,index,List.getElem?_append_right (by change prefixLength run≤prefixLength
                                                    run+1;omega)]
    simp only [prefixLength,Nat.add_sub_cancel_left,List.getElem?_cons_succ,List.getElem?_cons_zero]
  have edge : nbr r.position e=r.frame.place next.1 := by
    rw [direction,Occurrence.position,move]
    change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zm)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext a
    fin_cases a <;> simp [next,prefixShift,translateMove,
        Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove_position,
      Position.translate_apply,nbr,Direction.step,zm,pos,AxisSign.coefficient] <;> ring
  have nativeReceiver:=Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre
      run.mode run.parity run.finalState cont true
  have receiver : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn zp)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.route run.mode run.parity run.key (.lowerStart true)) r.frame.turn))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2} := by
    ext t
    rw [star_retained_fibre (.route run.mode run.parity run.key (.lowerStart true)) (by trivial)
      r.frame.turn zp t]
    change (∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre zp
      (some (.route run.mode run.parity (keyOf run.finalState) (.lowerStart true))),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn u=t) ↔ _
    rw [nativeReceiver]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨u,rfl,rfl⟩;rfl
    · intro h;exact ⟨_,rfl,h.symm⟩
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source e next
      rfl lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.route run.mode run.parity run.key (.lowerStart true)) r.frame.turn,?_,?_⟩
  · change r.localMove.2 e=_
    rw [move,direction]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode
        run.parity run.key zm).map _=_
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,
        show zm≠xp from by decide,if_neg,if_pos rfl,Option.map_some]
    rfl
  · rw [direction,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact receiver

/-- Every ordinal of the original complete idle continuation, including
its prefix, fork and actual next-generation station handoff. -/
theorem raw_delay_idle_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · by_cases inPrefix : r.index.val<prefixLength run
    · exact raw_idle_prefix_node T c hc a ha parent r registered run phase key source inPrefix
    · by_cases fork : r.index.val=prefixLength run
      · exact raw_idle_fork_node T c hc a ha parent r registered run phase key source fork
      · rcases tail_source_cut run phase key cont r source (by omega) with
          ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
        · exact raw_tail_segment_node T c hc a ha parent r registered run phase key cont source
            m hm pre n hn cut index previous
        · have length : (tailHead run).length=51:=by
            simp only
                [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
                List.length_map,List.length_finRange,
              Tile.Construction.Passes.Delay.HeadGeometry.head_length]
          have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
          rw [source_length] at sourceLength
          have next : n+1<51 := by
            have h : r.index.val+1<(native run).length:=lt_of_lt_of_eq more sourceLength
            rw [cut,List.length_append,length,index] at h
            omega
          let i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
              0).length:=⟨n,by
            rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length];omega⟩
          exact raw_tail_head_internal_node T c hc a ha parent r registered run phase key cont
              source
            pre i next cut index previous
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length:=by have:=r.index.isLt;omega
    exact raw_tail_final_node T c hc a ha parent r registered run phase key cont source last

/-- Complete original delayIdle parent registration. All input occupancy,
word/control coupling and full child tiles come from the original raw
history and strict earlier Tower. -/
theorem raw_delay_idle_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_idle_node T c hc a ha parent r registered run phase key source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered];exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

end
end Tile.Construction.Passes.Delay.IdleRegistration
#check @Tile.Construction.Passes.Delay.IdleRegistration.star_idle_edge_fibre
#check @Tile.Construction.Passes.Delay.IdleRegistration.raw_tail_final_node
#print axioms Tile.Construction.Passes.Delay.IdleRegistration.star_idle_edge_fibre
#print axioms Tile.Construction.Passes.Delay.IdleRegistration.raw_tail_final_node

#check @Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_node
#check @Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_admitted
#print axioms Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_node
#print axioms Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_admitted
