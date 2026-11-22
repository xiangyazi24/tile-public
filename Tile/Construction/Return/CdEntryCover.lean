/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.RetEntryCover
import Tile.Construction.Probe.ReceiverEntryParents
import Tile.Construction.Select.ExitCapCover
import Tile.Construction.Return.WriterHead

/-!
# Every C′/D′ entry need has an actual earlier receiver writer

`EntryRecipeCover`, receiver stage `.cd`.  The needs are the literal C′/D′ blockers
`Tile.Construction.Return.CdNativeJ.blockersL (C-M)` in the C′/D′ frame `cdPlace = retFrame ∘ (· +
cdOff)`:

* KONN `konnC + sh k`: the last RET move (`Tile.Construction.Probe.ReceiverEntryParentGeometry.
  retMoves_last_position`);
* the writer head `c = cC + sh 0`: the lane cell `(-1,20,-1)`, entry 47 of the working-reset
  head `HE@1` of the actual CHAIN (`Tile.Construction.Return.WriterHead.head_cell_mem_walk`);
* the writer resets `s = sC + sh (j+1)`, `j < k`: the lane cells `(32j+31,19,0)`, the M27
  exit guards of the actual CHAIN (`Tile.Construction.Select.ExitCapGeometry.middle_component`).

RET and CHAIN precede C′/D′ in the receiver source order, so receiver PathAnc registers them.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.CdEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)
open Tile.Construction.Probe.EntryCover Tile.Construction.Return.RetEntryCover
open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The C′/D′ frame is the receiver lane translated by `retBase + cdOff`. -/
theorem cdPlace_lane (ctx : ReceiverContext code) (p : Position 3) :
    ctx.cdPlace hcode hseed p = ctx.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff ctx.cdWidth) p)) := by
  unfold ReceiverContext.cdPlace
  exact retFrame_place ctx _

theorem cdWidth_int (ctx : ReceiverContext code) :
    (ctx.cdWidth : ℤ) = (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) -
      (Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℤ) := by
  have hle := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  simp only [ReceiverContext.cdWidth, ctxC ctx, ctxM ctx]
  omega

/-- **Static C′/D′ writer classification.** -/
theorem cd_point (ctx : ReceiverContext code) (point : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hpoint : point ∈ Tile.Construction.Return.CdNativeJ.blockersL ctx.cdWidth) :
    ∃ R : ReceiverRole hcode hseed ctx, receiverWriter .cd R ∧
      rPhase R < 2 * ctx.height + 6 ∧
      R.move.1 = ctx.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P point) := by
  have hk := cdWidth_int ctx
  have hC := ctxC ctx
  have hM := ctxM ctx
  unfold Tile.Construction.Return.CdNativeJ.blockersL at hpoint
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hpoint
  rcases hpoint with rfl | rfl | ⟨j, hj, rfl⟩
  · -- KONN: the last RET move
    have hlast := Tile.Construction.Probe.ReceiverEntryParentGeometry.retMoves_last_position
      (hcode := hcode) (hseed := hseed) ctx
    cases hl : (ctx.retMoves hcode hseed).getLast? with
    | none => rw [hl] at hlast; cases hlast
    | some m =>
      rw [hl, Option.map_some, Option.some.injEq] at hlast
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_of_getLast? hl)
      refine ⟨.ret i, trivial, by simp only [rPhase]; omega, ?_⟩
      show ((ctx.retMoves hcode hseed).get i).1 = _
      rw [hi, hlast]
      rfl
  · -- the writer head: the CHAIN cell `(-1,20,-1)`
    obtain ⟨m, hm, hm1⟩ := Tile.Construction.Return.WriterHead.head_cell_mem_walk ctx.C ctx.M
    obtain ⟨i, hi⟩ := chain_role_of_walk ctx _ (List.mem_map.mpr ⟨m, hm, hm1⟩)
    refine ⟨.chain i, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hi.trans ?_
    rw [cdPlace_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Return.CdNativeJ.cC,
        Tile.Construction.Return.CdNativeJ.sh, Position.translate_apply, pos, hk] <;> omega
  · -- the writer resets: the CHAIN M27 exit guards
    have hjC : j ≤ ctx.C := by
      have hle := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
      have : (j : ℤ) < ctx.cdWidth := by exact_mod_cast hj
      have hC' : (ctx.C : ℤ) = Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
          rw [hC]
      omega
    obtain ⟨i, -, hi⟩ := Tile.Construction.Select.ExitCapGeometry.middle_component ctx j hjC
    refine ⟨.chain i, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hi.trans ?_
    rw [cdPlace_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Return.CdNativeJ.sC,
        Tile.Construction.Return.CdNativeJ.sh, Position.translate_apply, pos, hk] <;> omega

/-! ### The C′/D′ family cover -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every C′/D′ need of an actual C′/D′ registration has an actual source recipe**, with the
unchanged need index. -/
theorem cd_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.cdMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.cd index))
    (i : Fin (needs hcode hseed (.receiver ctx .cd)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .cd)
      ((needs hcode hseed (.receiver ctx .cd)).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx .cd)) i
  generalize (needs hcode hseed (.receiver ctx .cd)).get i = need at member ⊢
  have listed : need ∈ (Tile.Construction.Return.CdNativeJ.blockersL ctx.cdWidth).map
      (fun point => (⟨.cut, ctx.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P
                      point)⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp listed
  obtain ⟨R, hallowed, hphase, hsite⟩ := cd_point (hcode := hcode) (hseed := hseed) ctx point hpoint
  exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ R hallowed
    (Or.inl (by simp only [rPhase] at hphase ⊢; omega)) hsite

end

#check @cd_entry_cover
#print axioms cdPlace_lane
#print axioms cdWidth_int
#print axioms cd_point
#print axioms cd_entry_cover

end Tile.Construction.Return.CdEntryCover
