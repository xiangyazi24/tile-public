/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOriginalDispatchProgram
import Tile.Section4.Round3.R5StarRenderFields

/-! Physical dispatch fields recovered from exact original word bits.
Rendered content equality respects the observable record range; no root or
word metadata equality is assumed or asserted. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarRootPhysicalFields

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource
open R5StarOutgoingSource.Dispatch (Root)

/-- Exactly the physical-program fields; NO word metadata equality. -/
structure PhysicalProgramEq (a b : Root) : Prop where
  contentRendered : R5StarRenderFields.RenderedEq a.content b.content
  live : a.live = b.live
  chosenVal : a.chosen.val = b.chosen.val
  count : a.content.n = b.content.n
  rawPhase : ∀ k : Nat, a.rawPhaseWord k = b.rawPhaseWord k
  phaseWordBits : ∀ k : Nat, (a.phaseWord k).bits = (b.phaseWord k).bits
  phaseStart : ∀ k : Nat, a.phaseStart k = b.phaseStart k
  phaseKey : ∀ k : Nat, a.phaseKey k = b.phaseKey k
  phaseFrame : ∀ k : Nat, a.phaseFrame k = b.phaseFrame k
  phaseParity : ∀ k : Nat, a.phaseParity k = b.phaseParity k
  fupWordBits : ∀ k : Fin 9, (a.fupWord k).bits = (b.fupWord k).bits
  fupFirstFrame : a.fupFirstFrame = b.fupFirstFrame
  fupFrame : ∀ k : Fin 9, a.fupFrame k = b.fupFrame k
  fupFirstParity : a.fupFirstParity = b.fupFirstParity
  fupParity : ∀ k : Fin 9, a.fupParity k = b.fupParity k
  fanWordBits : a.fanWord.bits = b.fanWord.bits
  fanFrame : a.fanFrame = b.fanFrame
  fanParity : a.fanParity = b.fanParity
  fanStateAt : ∀ k : Nat, a.fanStateAt k = b.fanStateAt k
  fanFinalState : a.fanFinalState = b.fanFinalState
  bayWordBits : ∀ (bay : Fin 3) (fa fb : EntryRef),
    (a.bayWord bay fa).bits = (b.bayWord bay fb).bits
  bayFrame : ∀ bay : Fin 3, a.bayFrame bay = b.bayFrame bay

/-! First: the entire *rendered* content and both stage-0 marks are
    recoverable from the exact original bits; neither side nor parity nor
    frame equality is needed for this lemma. -/

theorem original_bits_recover (a b : Root)
    (hw : a.word.bits = b.word.bits) :
    R5StarRenderFields.RenderedEq a.content b.content ∧
      a.live = b.live ∧ a.chosen.val = b.chosen.val := by
  have hbits :
      R5SelectSiteIndex.bits
          (CarriedWord.render a.content
            (CarriedWord.stage a.live a.chosen.val a.content.n 0)) =
      R5SelectSiteIndex.bits
          (CarriedWord.render b.content
            (CarriedWord.stage b.live b.chosen.val b.content.n 0)) :=
    (List.cons.inj (a.word_eq.symm.trans (hw.trans b.word_eq))).2
  have hcontent : R5StarRenderFields.RenderedEq a.content b.content :=
    R5StarRenderFields.render_fields_injective _ _ _ _ hbits
  have hlen :
      (a.content.tab a.live.1 a.live.2).length = a.content.n :=
    a.wellFormed a.live.1 a.live.2 a.firstLive a.lastLive
  have hchosen :
      a.chosen.val < (a.content.tab a.live.1 a.live.2).length := by
    rw [hlen]
    exact a.chosen.isLt
  obtain ⟨hlive, hj⟩ :=
    R5StarRenderFields.render_stage_marks hbits
      a.firstLive a.lastLive hchosen
  exact ⟨hcontent, hlive, hj⟩

/-- The reusable main theorem. Only four fields of the original Root
    are hypotheses. All other equalities are source consequences. -/
theorem physicalProgramEq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame) :
    PhysicalProgramEq a b := by
  obtain ⟨hc, hl, hj⟩ := original_bits_recover a b hw
  have hn : a.content.n = b.content.n := hc.1

  have hraw : ∀ k : Nat, a.rawPhaseWord k = b.rawPhaseWord k := by
    intro k
    have hr :
        CarriedWord.render a.content
            (CarriedWord.stage a.live a.chosen.val a.content.n k) =
        CarriedWord.render b.content
            (CarriedWord.stage b.live b.chosen.val b.content.n k) := by
      calc
        _ = CarriedWord.render b.content
            (CarriedWord.stage a.live a.chosen.val a.content.n k) :=
          R5StarRenderFields.render_congr hc _
        _ = _ := by rw [hl, hj, hn]
    change
      true :: R5SelectSiteIndex.bits
        (CarriedWord.render a.content
          (CarriedWord.stage a.live a.chosen.val a.content.n k)) =
      true :: R5SelectSiteIndex.bits
        (CarriedWord.render b.content
          (CarriedWord.stage b.live b.chosen.val b.content.n k))
    exact congrArg (fun x => true :: R5SelectSiteIndex.bits x) hr

  have hff : a.fupFirstFrame = b.fupFirstFrame := by
    simp only [Root.fupFirstFrame, hf, hn]
  have hfp : a.fupFirstParity = b.fupFirstParity := by
    simp only [Root.fupFirstParity, hp, hn]
  have hfanBits : a.fanWord.bits = b.fanWord.bits := by
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  have hfanFrame : a.fanFrame = b.fanFrame := by
    simp only [Root.fanFrame, hff]

  refine {
    contentRendered := hc
    live := hl
    chosenVal := hj
    count := hn
    rawPhase := hraw
    phaseWordBits := ?_
    phaseStart := ?_
    phaseKey := ?_
    phaseFrame := ?_
    phaseParity := ?_
    fupWordBits := ?_
    fupFirstFrame := hff
    fupFrame := ?_
    fupFirstParity := hfp
    fupParity := ?_
    fanWordBits := hfanBits
    fanFrame := hfanFrame
    fanParity := ?_
    fanStateAt := ?_
    fanFinalState := ?_
    bayWordBits := ?_
    bayFrame := ?_
  }
  · intro k
    change a.rawPhaseWord k = b.rawPhaseWord k
    exact hraw k
  · intro k
    have hargs : (a.side,a.parity,a.chosen.val) = (b.side,b.parity,b.chosen.val) :=
      Prod.ext hs (Prod.ext hp hj)
    exact congrArg (fun q : Fin 4 × Bool × Nat =>
      ((R5AlignChain.phaseT q.1 q.2.1 k).phaseStart q.2.2 k).val) hargs
  · intro k
    simp only [Root.phaseKey, hj, hn]
  · intro k
    simp only [Root.phaseFrame, hf]
  · intro k
    simp only [Root.phaseParity, hp]
  · intro k
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  · intro k
    change a.fupFirstFrame.shift (PassDriverFupStage.ofsAt 0 k.val) =
      b.fupFirstFrame.shift (PassDriverFupStage.ofsAt 0 k.val)
    rw [hff]
  · intro k
    simp only [Root.fupParity, hfp]
  · simp only [Root.fanParity, hfp]
  · intro k
    simp only [Root.fanStateAt, hfanBits]
  · simp only [Root.fanFinalState, hfanBits]
  · intro bay fa fb
    change
      ((FanStructuralWord.fanRun FanStructuralWord.fanInit
        a.fanWord.bits).1.map (FanStructuralWord.bayBit bay)) =
      ((FanStructuralWord.fanRun FanStructuralWord.fanInit
        b.fanWord.bits).1.map (FanStructuralWord.bayBit bay))
    rw [hfanBits]
  · intro bay
    change a.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (FanStructuralCore.bayZ bay)) =
      b.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (FanStructuralCore.bayZ bay))
    rw [hfanFrame]

/-! Original registration/prospective hypotheses EXACTLY as checked.
    This wrapper does not invent an occurrence, history or future root. -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

theorem registered_prospective_physical_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : R5StarOutgoingSource.Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    PhysicalProgramEq d.source.root sel.root := by
  obtain ⟨hw, hs, hp, hf⟩ :=
    R5StarOriginalDispatchProgram.registered_prospective_original_program
      cert sel src d hreg howner
  exact physicalProgramEq_of_original _ _ hw hs hp hf

end Tile.Section4.Round3.R5StarRootPhysicalFields

#check @Tile.Section4.Round3.R5StarRootPhysicalFields.registered_prospective_physical_program
#print axioms Tile.Section4.Round3.R5StarRootPhysicalFields.original_bits_recover
#print axioms Tile.Section4.Round3.R5StarRootPhysicalFields.physicalProgramEq_of_original
#print axioms Tile.Section4.Round3.R5StarRootPhysicalFields.registered_prospective_physical_program
