/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.OutLevel
import Tile.Construction.Passes.Fan.Consistent
import Tile.Construction.Arm.CrossBay
import Tile.Construction.Transport.BayWord
import Tile.Construction.Intake.DeliveryRootBox

/-! # The delivery FAN misses the OUT pass of every bay

`docs/r5-m3-proof.md` §7.2 (P9, OUT of bay `b'` against the FAN toward `bay`). The OUT pass of
bay `b'` of a root `ρ` lies one level above the FAN row of `ρ`: a FAN cell `q` and an OUT cell `v`
at one site satisfy `q = v + (0, 17, bayZ b')` (`fan_out_site`). The FAN cells form the checked
FAN level (`Tile.Construction.Passes.Fan.Consistent.sourceRow_cells`), the OUT cells the CBP level
of the OUT parity (`out_cell_mem`), and the OUT read bit of each column is the FAN output toward
`b'` of that column (`out_bit`: `bayWord` is the FAN run, `bay_output`). The coupled level check
`Tile.Construction.Passes.Fan.OutLevel.fan_out_ok` and `pair_disjoint` separate the two rows.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.OutApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext
    OutColumn OutExit
  WordVersion cbpData)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wOut)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Passes.Cbp.GridNodup (Bits X LevelData pairOK pair_disjoint up)
open Tile.Construction.Passes.Fan.Level (fanLevel stateClass)
open Tile.Construction.Passes.Cbp.Level (cbpLevel)
open Tile.Construction.Passes.Fan.OutLevel (fanBay couple fan_out_ok)
noncomputable section

/-! ## 1. The FAN output toward a bay -/

/-- The FAN output toward bay `b` depends on the state through its class only. -/
theorem bay_output : ∀ (b : Fin 3) (s : Tile.Construction.Passes.Fan.Core.State) (bit : Bool),
    Tile.Construction.Passes.Fan.StructuralWord.bayBit b
        (Tile.Construction.Passes.Fan.StructuralMachine.output s bit) =
      fanBay b bit (stateClass s) := by
  decide +kernel

theorem fanRun_length (s : Tile.Construction.Passes.Fan.Core.State) :
    ∀ w : List Bool, (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1.length = w.length
  | [] => rfl
  | b :: w => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun, fanRun_length _ w]

theorem fanRun_get : ∀ (s : Tile.Construction.Passes.Fan.Core.State) (w : List Bool) (c : ℕ)
    (h : c < w.length)
    (h' : c < (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1.length),
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1[c]'h' =
      Tile.Construction.Passes.Fan.StructuralMachine.output
          (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).2 (w[c]'h)
  | s, [], c, h, _ => absurd h (by simp)
  | s, b :: w, 0, _, _ => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun]
  | s, b :: w, c + 1, h, h' => by
    simp only [Tile.Construction.Passes.Fan.StructuralWord.fanRun, List.getElem_cons_succ,
        List.take_succ_cons]
    exact fanRun_get _ w c (by simpa using h) _

/-- **The OUT word read bit of column `c` is the FAN output toward `b`.** -/
theorem out_bit (ρ : Root) (b : Fin 3) (c : ℕ) (hc : c < (wOut ρ b).length)
    (hf : c < ρ.fanWord.bits.length) :
    (wOut ρ b)[c]'hc = fanBay b (ρ.fanWord.bits[c]'hf) (stateClass (ρ.fanStateAt c)) := by
  have hw : wOut ρ b = (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.map
      (Tile.Construction.Passes.Fan.StructuralWord.bayBit b) :=
    (Tile.Construction.Transport.BayWord.bayWord_bits ρ b ρ.word.anchor).symm
  have hc' : c < (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.length := by
    rw [fanRun_length]; exact hf
  simp only [hw, List.getElem_map]
  rw [fanRun_get _ _ c hf hc', bay_output]
  rfl

/-! ## 2. OUT cells in the CBP level -/

theorem ptOf_station (L c : ℕ) (hc : c < L) (side : Fin 4) (odd : Bool) (q : Position 3) :
    ptOf (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd
        L c) q) =
      ptOf q + X c := by
  rw [Tile.Construction.Passes.Delay.Cube.ptOf_translate,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords L c hc]
  simp only [ptOf, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Bterm
open Tile.Construction.Passes.Out.BtermLiftJ (tailC segC segsC headPiece sh)

theorem sh_last (q : Tile.Construction.Passes.Cbp.GridNodup.Pt) (m : ℕ) :
    q + sh (m + 1) = (q + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt)) + X m := by
  obtain ⟨x, y, z⟩ := q
  simp only [sh, X, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- A BTERM body cell of an `L`-column OUT row is a cell of the CBP level. -/
theorem body_mem (odd : Bool) (β : ℕ → Bits) (L : ℕ) (hL : 1 ≤ L)
    {q : Tile.Construction.Passes.Cbp.GridNodup.Pt}
    (hq : q ∈ Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L - 1)) :
    q ∈ (cbpLevel odd).cells β L := by
  have hl : L - 1 + 1 = L := by omega
  simp only [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells, List.mem_append,
      List.mem_map] at hq
  apply LevelData.mem_cells.mpr
  rcases hq with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | hq | ⟨c, hc, rfl⟩
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hq
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨.nl, k, (show k + 1 < L by omega), c0 + ((31, 0, 0) :
        Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c0 k⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpNL,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_map]
    exact ⟨c0, hc0, rfl⟩
  · refine ⟨.fst, 0, rfl, c + sh 0, ?_, by rw [Tile.Construction.Passes.Cbp.GridNodup.X_zero,
      add_zero]⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpFst, List.mem_map]
    exact ⟨c, hc, rfl⟩

end Bterm

/-- The column bits used for an OUT move: the actual station bits at a station column, the
FAN output elsewhere. -/
def outBeta (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (a : ℕ) : Bits :=
  if a = c then d else (fanBay b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a).1
    (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a).2.2, false, 0)

theorem outBeta_dom (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (hd : d.2.2 = 0) (odd : Bool) :
    ∀ a, outBeta ρ b c d a ∈ (cbpLevel odd).dom := by
  intro a
  obtain ⟨d1, d2, d3⟩ := d
  simp only at hd
  subst hd
  unfold outBeta
  split_ifs
  · cases d1 <;> cases d2 <;> simp [cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpDom]
  · generalize fanBay _ _ _ = x
    cases x <;> simp [cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpDom]

/-- **Every OUT source cell of `ρ` on bay `b` is a cell of the CBP level**, for column bits that
are coupled to the FAN of `ρ`. -/
theorem out_cell_mem (ρ : Root) (b : Fin 3) (L : ℕ) (hL : 1 ≤ L)
    (hlen : (wOut ρ b).length = L) (hfan : ρ.fanWord.bits.length = L)
    (P : SourcePiece) (hk : P.context.kind = .out ρ.side (!ρ.fanParity))
    (hw : P.context.word.bits = wOut ρ b) (j : Fin 4) {m : StringMove} (hm : m ∈ P.moves j) :
    ∃ β : ℕ → Bits, (∀ a, β a ∈ (cbpLevel (!ρ.fanParity)).dom) ∧
      (∀ a, couple b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a) (β a) = true) ∧
      ptOf m.1 ∈ (cbpLevel (!ρ.fanParity)).cells β L := by
  have hcpl0 : ∀ (c : ℕ) (d : Bits) (a : ℕ), a ≠ c →
      couple b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a) (outBeta ρ b c d a) =
          true := by
    intro c d a ha
    simp [couple, outBeta, ha]
  cases P with
  | outStation word side odd c trace =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    have hcL : c.val < L := by rw [← hlen, ← hw]; exact c.isLt
    refine ⟨outBeta ρ b c.val (trace.row.b, trace.row.bp, 0),
      outBeta_dom ρ b c.val _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = c.val
      · rw [ha]
        have hf : c.val < ρ.fanWord.bits.length := by rw [hfan]; exact hcL
        have hcw : c.val < (wOut ρ b).length := by rw [hlen]; exact hcL
        have hb : trace.row.b = (wOut ρ b)[c.val]'hcw :=
          trace.read_eq.trans (List.getElem_of_eq hw _)
        unfold couple outBeta
        rw [if_pos rfl]
        simp only [Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_pos hf]
        rw [hb, out_bit ρ b c.val hcw hf]
        simp
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves] at hm
      obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hm
      apply LevelData.mem_cells.mpr
      refine ⟨.st, c.val, hcL, ptOf sl.1, ?_, ?_⟩
      · simp only [LevelData.part, outBeta, if_pos rfl, cbpLevel]
        rw [← Tile.Construction.Passes.Cbp.Level.slotPts_side ρ.side]
        exact List.mem_map_of_mem hsl
      · exact ptOf_station _ _ c.isLt _ _ _
  | outExtra word side odd exit =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves, List.mem_singleton] at hm
      subst hm
      have hwl : word.bits.length = L := by rw [hw, hlen]
      have hlast : word.bits.length - 1 < word.bits.length := by omega
      apply LevelData.mem_cells.mpr
      refine ⟨.lst, L - 1, rfl, (31, 2, 0), ?_, ?_⟩
      · simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
          List.mem_cons, true_or]
      · rw [Tile.Construction.Passes.Delay.Cube.ptOf_translate,
          Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
        simp only [ptOf, X, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk, hwl]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
  | bterm word side odd exit =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · have hwl : word.bits.length = L := by rw [hw, hlen]
      simp only [SourcePiece.moves] at hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      apply body_mem _ _ L hL
      rw [← hwl, ← Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions]
      exact List.mem_map_of_mem hm'
  | _ => simp [SourcePiece.context] at hk

/-! ## 3. The FAN row and the OUT leg frame -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The OUT leg of every chain: pass `0` sits at `(px L, yF - 17, 63 + bayZ b)`, unrotated. -/
theorem out_leg_place (N : ℕ) (b : Fin 3) (v : Tile.Construction.Model.Scale.Pt) :
    (legAt N b 0).place ((0 : ℕ) : ℤ) v =
      (Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz N) + v.1,
          Tile.Construction.Chain.Footprint.yF N - 17 + v.2.1,
        (63 + Tile.Construction.Passes.Fan.Core.bayZ b) + v.2.2) := by
  obtain ⟨v0, v1, v2⟩ := v
  fin_cases b <;>
    simp only [legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
        Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
      Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
          Tile.Construction.Chain.Footprint.chain3,
      List.getD_cons_zero, Tile.Construction.Chain.RetentionHome.Leg.place,
          Tile.Construction.Model.Scale.rot, Tile.Construction.Passes.Fan.Core.bayZ,
      Fin.isValue, Nat.zero_mod, Function.iterate_zero, id_eq] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- **A FAN cell and an OUT cell at one site differ by the level step `(0, 17, bayZ b)`.** -/
theorem fan_out_site {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (b : Fin 3) (s : ℕ)
    (hs : ρ.frame.turn.val = s % 4) (q p : Position 3)
    (he : ρ.fanFrame.place q = (fr code.tiles.length ρ b s 0 0).place p) :
    ptOf q = ptOf p + up (Tile.Construction.Passes.Fan.Core.bayZ b) := by
  obtain ⟨s0, hs0, hpl⟩ := Tile.Construction.Passes.Out.OutgoingFrames.root_frame_place hanch
  have hn := Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_n hcan
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  rw [Tile.Construction.Dispatch.Cube.fanFrame_place, hpl] at he
  unfold fr at he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  have hr := Tile.Construction.Passes.Out.WindowGate.place_inj he
  have h4 : s % 4 = s0 % 4 := hs.symm.trans hs0
  have hrot : Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ)
      (ptOf p)) s =
      Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ) (ptOf p))
          s0 := by
    unfold Tile.Construction.Model.Scale.rot; rw [h4]
  rw [hrot] at hr
  have hl := Tile.Construction.Arm.Consistent.rot_injective s0 hr
  rw [out_leg_place] at hl
  set u : Position 3 := Tile.Checker.TreeStock.pos 0 (17 * ((ρ.content.n + 2 : ℕ) : ℤ)) 0 +
    (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9 + q) with hu
  have hu0 : u 0 = q 0 := by
    simp only [hu, Pi.add_apply, f0, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
      Pi.zero_apply]
    ring
  have hu1 : u 1 = 17 * ((ρ.content.n : ℤ) + 2) + 153 + q 1 := by
    simp only [hu, Pi.add_apply, f1, Tile.Checker.TreeStock.pos, Matrix.cons_val_one,
      Matrix.head_cons, Pi.zero_apply]
    push_cast
    ring
  have hu2 : u 2 = 63 + q 2 := by
    simp only [hu, Pi.add_apply, f2, Tile.Checker.TreeStock.pos, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
    push_cast
    ring
  have hx : -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 + u 0 =
      Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz
          code.tiles.length) + p 0 := congrArg Prod.fst hl
  have hy : -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1 =
      Tile.Construction.Chain.Footprint.yF code.tiles.length - 17 + p 1 :=
          congrArg (fun v => v.2.1) hl
  have hz : u 2 = (63 + Tile.Construction.Passes.Fan.Core.bayZ b) + p 2 :=
      congrArg (fun v => v.2.2) hl
  have hC : (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) =
      Tile.Construction.Chain.RetentionHome.Lz code.tiles.length - 2 := by
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L code.tiles.length
    simp only [Tile.Construction.Chain.RetentionHome.Lz, Tile.Construction.Model.PayloadScale.r5C]
    omega
  have hY : Tile.Construction.Chain.Footprint.yF code.tiles.length =
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) + 57) + 1 +
        17 * ((code.tiles.length : ℤ) + 14) := by
    simp [Tile.Construction.Chain.Footprint.yF, Tile.Construction.Chain.Footprint.Rz,
        Tile.Construction.Chain.RetentionHome.hz, Tile.Construction.Model.Scale.passRows]
  have hP : Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz
      code.tiles.length) =
      -32 * Tile.Construction.Chain.RetentionHome.Lz code.tiles.length - 17 := rfl
  rw [hu0] at hx
  rw [hu1, hn] at hy
  rw [hu2] at hz
  simp only [ptOf, up, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-! ## 4. The FAN misses every OUT pass -/

/-- **A FAN cell of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** -/
theorem fan_cell_apart {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) (q : Position 3)
    (hq : ptOf q ∈ (fanLevel ρ.fanParity bay).cells (Tile.Construction.Passes.Fan.Consistent.fanBeta
        ρ)
      ρ.fanWord.bits.length) :
    ρ.fanFrame.place q ≠ f.place a.1 := by
  intro he
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  rw [hout] at hcl
  obtain ⟨hi0, hf, hk, hw⟩ := hcl
  have hidx0 : idx = 0 := by
    revert hout hidx
    fin_cases b <;> intro hout hidx <;>
      simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
          Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
        List.length_nil] at hidx <;>
      interval_cases idx <;> simp_all [segAt, Tile.Construction.Passes.Out.OutgoingLegs.segs]
  subst hidx0 hi0
  have hL := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L code.tiles.length
  have hfan : ρ.fanWord.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [Tile.Construction.Dispatch.Cube.fanWord_length hanch]
    simp only [Tile.Construction.Model.PayloadScale.r5C]
    omega
  have hwl : (wOut ρ b).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      rw [← hw, hlen]
  obtain ⟨β', hβ', hcpl, hmem⟩ :=
    out_cell_mem ρ b _ (by omega) hwl hfan P hk hw f.turn ha
  rw [hfan] at hq
  rw [hf] at he
  have hsite := fan_out_site hanch hcan b s hs q a.1 he
  have hdis := pair_disjoint (fan_out_ok ρ.fanParity bay b)
      (Tile.Construction.Passes.Fan.Level.fanLevel_ok _ _)
    (Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _)
        (Tile.Construction.Passes.Fan.Consistent.fanBeta_dom ρ bay) hβ' hcpl
    (Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length)
  exact hdis hq (List.mem_map.mpr ⟨_, hmem, hsite.symm⟩)

/-- The FAN source cells toward `bay` form the FAN level. -/
theorem fan_move_cell (ρ : Root) (bay : Fin 3) {m}
    (hm : m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves ρ bay) :
    ∃ q : Position 3, m.1 = ρ.fanFrame.place q ∧
      ptOf q ∈ (fanLevel ρ.fanParity bay).cells (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ)
        ρ.fanWord.bits.length := by
  rw [Tile.Construction.Passes.Fan.Consistent.fanMoves_eq] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  refine ⟨q.1, rfl, ?_⟩
  rw [← Tile.Construction.Passes.Fan.Consistent.sourceRow_cells]
  exact List.mem_map_of_mem (f := fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) hq

/-- **The FAN row of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** -/
theorem fan_out_apart {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves ρ bay, m.1 ≠ f.place a.1 := by
  intro m hm
  obtain ⟨q, hq, hc⟩ := fan_move_cell ρ bay hm
  rw [hq]
  exact fan_cell_apart hanch hcan bay b hs hA hout ha q hc

end
end Tile.Construction.Passes.Fan.OutApart

#print axioms Tile.Construction.Passes.Fan.OutApart.bay_output
#print axioms Tile.Construction.Passes.Fan.OutApart.out_bit
#print axioms Tile.Construction.Passes.Fan.OutApart.out_cell_mem
#print axioms Tile.Construction.Passes.Fan.OutApart.out_leg_place
#print axioms Tile.Construction.Passes.Fan.OutApart.fan_out_site
#print axioms Tile.Construction.Passes.Fan.OutApart.fan_cell_apart
#print axioms Tile.Construction.Passes.Fan.OutApart.fan_out_apart
