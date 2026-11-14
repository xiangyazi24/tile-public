/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFanOutLevel
import Tile.Section4.Round3.R5StarFanConsistent
import Tile.Section4.Round3.R5StarArmCrossBay
import Tile.Section4.Round3.R5StarBayWord
import Tile.Section4.Round3.R5StarDeliveryRootBox

/-! # The delivery FAN misses the OUT pass of every bay

`docs/r5-m3-proof.md` §7.2 (P9, OUT of bay `b'` against the FAN toward `bay`). The OUT pass of
bay `b'` of a root `ρ` lies one level above the FAN row of `ρ`: a FAN cell `q` and an OUT cell `v`
at one site satisfy `q = v + (0, 17, bayZ b')` (`fan_out_site`). The FAN cells form the checked
FAN level (`R5StarFanConsistent.sourceRow_cells`), the OUT cells the CBP level of the OUT parity
(`out_cell_mem`), and the OUT read bit of each column is the FAN output toward `b'` of that column
(`out_bit`: `bayWord` is the FAN run, `bay_output`). The coupled level check
`R5StarFanOutLevel.fan_out_ok` and `pair_disjoint` separate the two rows.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFanOutApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource (NativeFrame SourcePiece StringMove RunContext OutColumn OutExit
  WordVersion cbpData)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingLegs (Seg segAt legAt)
open R5StarOutgoingEnvelope (At fr wOut)
open R5StarOutgoingFrames (ptOf)
open R5StarGridNodup (Bits X LevelData pairOK pair_disjoint up)
open R5StarFanLevel (fanLevel stateClass)
open R5StarCbpLevel (cbpLevel)
open R5StarFanOutLevel (fanBay couple fan_out_ok)
noncomputable section

/-! ## 1. The FAN output toward a bay -/

/-- The FAN output toward bay `b` depends on the state through its class only. -/
theorem bay_output : ∀ (b : Fin 3) (s : FanStructuralCore.State) (bit : Bool),
    FanStructuralWord.bayBit b (FanStructuralMachine.output s bit) =
      fanBay b bit (stateClass s) := by
  decide +kernel

theorem fanRun_length (s : FanStructuralCore.State) :
    ∀ w : List Bool, (FanStructuralWord.fanRun s w).1.length = w.length
  | [] => rfl
  | b :: w => by simp [FanStructuralWord.fanRun, fanRun_length _ w]

theorem fanRun_get : ∀ (s : FanStructuralCore.State) (w : List Bool) (c : ℕ) (h : c < w.length)
    (h' : c < (FanStructuralWord.fanRun s w).1.length),
    (FanStructuralWord.fanRun s w).1[c]'h' =
      FanStructuralMachine.output (FanStructuralWord.fanRun s (w.take c)).2 (w[c]'h)
  | s, [], c, h, _ => absurd h (by simp)
  | s, b :: w, 0, _, _ => by simp [FanStructuralWord.fanRun]
  | s, b :: w, c + 1, h, h' => by
    simp only [FanStructuralWord.fanRun, List.getElem_cons_succ, List.take_succ_cons]
    exact fanRun_get _ w c (by simpa using h) _

/-- **The OUT word read bit of column `c` is the FAN output toward `b`.** -/
theorem out_bit (ρ : Root) (b : Fin 3) (c : ℕ) (hc : c < (wOut ρ b).length)
    (hf : c < ρ.fanWord.bits.length) :
    (wOut ρ b)[c]'hc = fanBay b (ρ.fanWord.bits[c]'hf) (stateClass (ρ.fanStateAt c)) := by
  have hw : wOut ρ b = (FanStructuralWord.fanRun FanStructuralWord.fanInit ρ.fanWord.bits).1.map
      (FanStructuralWord.bayBit b) :=
    (R5StarBayWord.bayWord_bits ρ b ρ.word.anchor).symm
  have hc' : c < (FanStructuralWord.fanRun FanStructuralWord.fanInit ρ.fanWord.bits).1.length := by
    rw [fanRun_length]; exact hf
  simp only [hw, List.getElem_map]
  rw [fanRun_get _ _ c hf hc', bay_output]
  rfl

/-! ## 2. OUT cells in the CBP level -/

theorem ptOf_station (L c : ℕ) (hc : c < L) (side : Fin 4) (odd : Bool) (q : Position 3) :
    ptOf (Position.translate (R5StarOutgoingSource.cbpStationOrigin side odd L c) q) =
      ptOf q + X c := by
  rw [R5StarDelayCube.ptOf_translate, R5StarOutgoingSource.cbpStationOrigin_eq,
    R5StarDispatchCube.columnOrigin_coords L c hc]
  simp only [ptOf, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Bterm
open R5OutBtermLiftJ (tailC segC segsC headPiece sh)

theorem sh_last (q : R5StarGridNodup.Pt) (m : ℕ) :
    q + sh (m + 1) = (q + ((31, 0, 0) : R5StarGridNodup.Pt)) + X m := by
  obtain ⟨x, y, z⟩ := q
  simp only [sh, X, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- A BTERM body cell of an `L`-column OUT row is a cell of the CBP level. -/
theorem body_mem (odd : Bool) (β : ℕ → Bits) (L : ℕ) (hL : 1 ≤ L) {q : R5StarGridNodup.Pt}
    (hq : q ∈ R5StarOutLiftConsistent.BtermStations.bodyCells (L - 1)) :
    q ∈ (cbpLevel odd).cells β L := by
  have hl : L - 1 + 1 = L := by omega
  simp only [R5StarOutLiftConsistent.BtermStations.bodyCells, List.mem_append, List.mem_map] at hq
  apply LevelData.mem_cells.mpr
  rcases hq with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | hq | ⟨c, hc, rfl⟩
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : R5StarGridNodup.Pt), ?_, sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, R5StarCbpLevel.cbpLst, R5StarCbpLevel.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : R5StarGridNodup.Pt), ?_, sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, R5StarCbpLevel.cbpLst, R5StarCbpLevel.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := R5OutBtermLiftJ.mem_segsC hq
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨.nl, k, (show k + 1 < L by omega), c0 + ((31, 0, 0) : R5StarGridNodup.Pt), ?_,
      sh_last c0 k⟩
    simp only [LevelData.part, cbpLevel, R5StarCbpLevel.cbpNL, R5StarCbpLevel.retShift,
      List.mem_map]
    exact ⟨c0, hc0, rfl⟩
  · refine ⟨.fst, 0, rfl, c + sh 0, ?_, by rw [R5StarGridNodup.X_zero, add_zero]⟩
    simp only [LevelData.part, cbpLevel, R5StarCbpLevel.cbpFst, List.mem_map]
    exact ⟨c, hc, rfl⟩

end Bterm

/-- The column bits used for an OUT move: the actual station bits at a station column, the
FAN output elsewhere. -/
def outBeta (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (a : ℕ) : Bits :=
  if a = c then d else (fanBay b (R5StarFanConsistent.fanBeta ρ a).1
    (R5StarFanConsistent.fanBeta ρ a).2.2, false, 0)

theorem outBeta_dom (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (hd : d.2.2 = 0) (odd : Bool) :
    ∀ a, outBeta ρ b c d a ∈ (cbpLevel odd).dom := by
  intro a
  obtain ⟨d1, d2, d3⟩ := d
  simp only at hd
  subst hd
  unfold outBeta
  split_ifs
  · cases d1 <;> cases d2 <;> simp [cbpLevel, R5StarCbpLevel.cbpDom]
  · generalize fanBay _ _ _ = x
    cases x <;> simp [cbpLevel, R5StarCbpLevel.cbpDom]

/-- **Every OUT source cell of `ρ` on bay `b` is a cell of the CBP level**, for column bits that
are coupled to the FAN of `ρ`. -/
theorem out_cell_mem (ρ : Root) (b : Fin 3) (L : ℕ) (hL : 1 ≤ L)
    (hlen : (wOut ρ b).length = L) (hfan : ρ.fanWord.bits.length = L)
    (P : SourcePiece) (hk : P.context.kind = .out ρ.side (!ρ.fanParity))
    (hw : P.context.word.bits = wOut ρ b) (j : Fin 4) {m : StringMove} (hm : m ∈ P.moves j) :
    ∃ β : ℕ → Bits, (∀ a, β a ∈ (cbpLevel (!ρ.fanParity)).dom) ∧
      (∀ a, couple b (R5StarFanConsistent.fanBeta ρ a) (β a) = true) ∧
      ptOf m.1 ∈ (cbpLevel (!ρ.fanParity)).cells β L := by
  have hcpl0 : ∀ (c : ℕ) (d : Bits) (a : ℕ), a ≠ c →
      couple b (R5StarFanConsistent.fanBeta ρ a) (outBeta ρ b c d a) = true := by
    intro c d a ha
    simp [couple, outBeta, ha]
  cases P with
  | outStation word side odd c trace =>
    simp only [SourcePiece.context, R5StarOutgoingSource.RunKind.out.injEq] at hk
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
        simp only [R5StarFanConsistent.fanBeta, dif_pos hf]
        rw [hb, out_bit ρ b c.val hcw hf]
        simp
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves] at hm
      obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hm
      apply LevelData.mem_cells.mpr
      refine ⟨.st, c.val, hcL, ptOf sl.1, ?_, ?_⟩
      · simp only [LevelData.part, outBeta, if_pos rfl, cbpLevel]
        rw [← R5StarCbpLevel.slotPts_side ρ.side]
        exact List.mem_map_of_mem hsl
      · exact ptOf_station _ _ c.isLt _ _ _
  | outExtra word side odd exit =>
    simp only [SourcePiece.context, R5StarOutgoingSource.RunKind.out.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, R5StarFanConsistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves, List.mem_singleton] at hm
      subst hm
      have hwl : word.bits.length = L := by rw [hw, hlen]
      have hlast : word.bits.length - 1 < word.bits.length := by omega
      apply LevelData.mem_cells.mpr
      refine ⟨.lst, L - 1, rfl, (31, 2, 0), ?_, ?_⟩
      · simp only [LevelData.part, cbpLevel, R5StarCbpLevel.cbpLst, List.mem_cons, true_or]
      · rw [R5StarDelayCube.ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ hlast]
        simp only [ptOf, X, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk, hwl]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
  | bterm word side odd exit =>
    simp only [SourcePiece.context, R5StarOutgoingSource.RunKind.out.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, R5StarFanConsistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · have hwl : word.bits.length = L := by rw [hw, hlen]
      simp only [SourcePiece.moves] at hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      apply body_mem _ _ L hL
      rw [← hwl, ← R5StarOutLiftConsistent.BtermStations.bodyM_positions]
      exact List.mem_map_of_mem hm'
  | _ => simp [SourcePiece.context] at hk

/-! ## 3. The FAN row and the OUT leg frame -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The OUT leg of every chain: pass `0` sits at `(px L, yF - 17, 63 + bayZ b)`, unrotated. -/
theorem out_leg_place (N : ℕ) (b : Fin 3) (v : ScaleR5.Pt) :
    (legAt N b 0).place ((0 : ℕ) : ℤ) v =
      (ScaleR5.px (RetentionR5Home.Lz N) + v.1, R5ChainFootprint.yF N - 17 + v.2.1,
        (63 + FanStructuralCore.bayZ b) + v.2.2) := by
  obtain ⟨v0, v1, v2⟩ := v
  fin_cases b <;>
    simp only [legAt, R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
      List.getD_cons_zero, RetentionR5Home.Leg.place, ScaleR5.rot, FanStructuralCore.bayZ,
      Fin.isValue, Nat.zero_mod, Function.iterate_zero, id_eq] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- **A FAN cell and an OUT cell at one site differ by the level step `(0, 17, bayZ b)`.** -/
theorem fan_out_site {ρ : Root} (hanch : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hcan : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (b : Fin 3) (s : ℕ)
    (hs : ρ.frame.turn.val = s % 4) (q p : Position 3)
    (he : ρ.fanFrame.place q = (fr code.tiles.length ρ b s 0 0).place p) :
    ptOf q = ptOf p + up (FanStructuralCore.bayZ b) := by
  obtain ⟨s0, hs0, hpl⟩ := R5StarOutgoingFrames.root_frame_place hanch
  have hn := R5StarOutgoingEnvelope.canonical_n hcan
  obtain ⟨f0, f1, f2⟩ := R5DispEnvTail.ofsAt_c 0 9
  rw [R5StarDispatchCube.fanFrame_place, hpl] at he
  unfold fr at he
  rw [R5StarOutgoingFrames.legFrame_place] at he
  have hr := R5OutWindowGate.place_inj he
  have h4 : s % 4 = s0 % 4 := hs.symm.trans hs0
  have hrot : ScaleR5.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ) (ptOf p)) s =
      ScaleR5.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ) (ptOf p)) s0 := by
    unfold ScaleR5.rot; rw [h4]
  rw [hrot] at hr
  have hl := R5StarArmConsistent.rot_injective s0 hr
  rw [out_leg_place] at hl
  set u : Position 3 := Tile.Checker.TreeStock.pos 0 (17 * ((ρ.content.n + 2 : ℕ) : ℤ)) 0 +
    (PassDriverFupStage.ofsAt 0 9 + q) with hu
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
  have hx : -(32 * (R5PayloadScale.r5C code.tiles.length : ℤ)) - 81 + u 0 =
      ScaleR5.px (RetentionR5Home.Lz code.tiles.length) + p 0 := congrArg Prod.fst hl
  have hy : -(17 * (ScaleR5.heightR5 code.tiles.length : ℤ)) - 39 + u 1 =
      R5ChainFootprint.yF code.tiles.length - 17 + p 1 := congrArg (fun v => v.2.1) hl
  have hz : u 2 = (63 + FanStructuralCore.bayZ b) + p 2 := congrArg (fun v => v.2.2) hl
  have hC : (R5PayloadScale.r5C code.tiles.length : ℤ) =
      RetentionR5Home.Lz code.tiles.length - 2 := by
    have := R5StarOutgoingEnvelope.two_le_L code.tiles.length
    simp only [RetentionR5Home.Lz, R5PayloadScale.r5C]
    omega
  have hY : R5ChainFootprint.yF code.tiles.length =
      -(17 * (ScaleR5.heightR5 code.tiles.length : ℤ) + 57) + 1 +
        17 * ((code.tiles.length : ℤ) + 14) := by
    simp [R5ChainFootprint.yF, R5ChainFootprint.Rz, RetentionR5Home.hz, ScaleR5.passRows]
  have hP : ScaleR5.px (RetentionR5Home.Lz code.tiles.length) =
      -32 * RetentionR5Home.Lz code.tiles.length - 17 := rfl
  rw [hu0] at hx
  rw [hu1, hn] at hy
  rw [hu2] at hz
  simp only [ptOf, up, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-! ## 4. The FAN misses every OUT pass -/

/-- **A FAN cell of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** -/
theorem fan_cell_apart {ρ : Root} (hanch : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hcan : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay b : Fin 3) {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) (q : Position 3)
    (hq : ptOf q ∈ (fanLevel ρ.fanParity bay).cells (R5StarFanConsistent.fanBeta ρ)
      ρ.fanWord.bits.length) :
    ρ.fanFrame.place q ≠ f.place a.1 := by
  intro he
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  rw [hout] at hcl
  obtain ⟨hi0, hf, hk, hw⟩ := hcl
  have hidx0 : idx = 0 := by
    revert hout hidx
    fin_cases b <;> intro hout hidx <;>
      simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs, List.length_cons,
        List.length_nil] at hidx <;>
      interval_cases idx <;> simp_all [segAt, R5StarOutgoingLegs.segs]
  subst hidx0 hi0
  have hL := R5StarOutgoingEnvelope.two_le_L code.tiles.length
  have hfan : ρ.fanWord.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
    rw [R5StarDispatchCube.fanWord_length hanch]
    simp only [R5PayloadScale.r5C]
    omega
  have hwl : (wOut ρ b).length = ScaleR5.wordLengthR5 code.tiles.length := by rw [← hw, hlen]
  obtain ⟨β', hβ', hcpl, hmem⟩ :=
    out_cell_mem ρ b _ (by omega) hwl hfan P hk hw f.turn ha
  rw [hfan] at hq
  rw [hf] at he
  have hsite := fan_out_site hanch hcan b s hs q a.1 he
  have hdis := pair_disjoint (fan_out_ok ρ.fanParity bay b) (R5StarFanLevel.fanLevel_ok _ _)
    (R5StarCbpLevel.cbpLevel_ok _) (R5StarFanConsistent.fanBeta_dom ρ bay) hβ' hcpl
    (ScaleR5.wordLengthR5 code.tiles.length)
  exact hdis hq (List.mem_map.mpr ⟨_, hmem, hsite.symm⟩)

/-- The FAN source cells toward `bay` form the FAN level. -/
theorem fan_move_cell (ρ : Root) (bay : Fin 3) {m}
    (hm : m ∈ R5StarDeliveryMoves.fanMoves ρ bay) :
    ∃ q : Position 3, m.1 = ρ.fanFrame.place q ∧
      ptOf q ∈ (fanLevel ρ.fanParity bay).cells (R5StarFanConsistent.fanBeta ρ)
        ρ.fanWord.bits.length := by
  rw [R5StarFanConsistent.fanMoves_eq] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  refine ⟨q.1, rfl, ?_⟩
  rw [← R5StarFanConsistent.sourceRow_cells]
  exact List.mem_map_of_mem (f := fun m => R5Lift1J.P3 m.1) hq

/-- **The FAN row of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** -/
theorem fan_out_apart {ρ : Root} (hanch : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hcan : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay b : Fin 3) {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ R5StarDeliveryMoves.fanMoves ρ bay, m.1 ≠ f.place a.1 := by
  intro m hm
  obtain ⟨q, hq, hc⟩ := fan_move_cell ρ bay hm
  rw [hq]
  exact fan_cell_apart hanch hcan bay b hs hA hout ha q hc

end
end Tile.Section4.Round3.R5StarFanOutApart

#print axioms Tile.Section4.Round3.R5StarFanOutApart.bay_output
#print axioms Tile.Section4.Round3.R5StarFanOutApart.out_bit
#print axioms Tile.Section4.Round3.R5StarFanOutApart.out_cell_mem
#print axioms Tile.Section4.Round3.R5StarFanOutApart.out_leg_place
#print axioms Tile.Section4.Round3.R5StarFanOutApart.fan_out_site
#print axioms Tile.Section4.Round3.R5StarFanOutApart.fan_cell_apart
#print axioms Tile.Section4.Round3.R5StarFanOutApart.fan_out_apart
