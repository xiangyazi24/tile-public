/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.Anchor
import Tile.Construction.Intake.DispEnvTail

/-! # Every piece of an anchored dispatch root lies in the receiver cube

`Tile.Construction.Dispatch.Anchor.DispatchCube`. An anchored root's frame is the receiver's
SELECT frame (`root.frame = before.frame = selectFrame`). Every dispatch frame is
that frame shifted (`shift_place`): ALIGN/PACE phase `k` by `(0, 17(k+1), 0)`,
FUP pass `j` by `(0, 17(n+2), 0) + j (0,17,7)`, FAN by `(0, 17(n+11), 63)`. All
dispatch words keep the root's sender and the root word's length `L = C + 2`
(`rawPhaseWord_length`: the bit length of a rendered carried word does not
depend on its marks), and `n ≤ L` (`content_n_le`). With the local boxes of the
installed pieces, every local point lies in the SELECT-frame box of
`Tile.Construction.Select.Cube.select_point_cube`; this is the paper's dispatch box
`[-32L-77,11]×[-a+20,-a+17n+230]×[-60,74]` (RECEIVER-ENVELOPE §7).

Local boxes used:
* CBP station slots `[-1,31]×[-1,20]×[0,8]` (even: `bfData_slots`; odd: the elbow
  moves one slot by `+z`), the extra `(32c+31,2,0)`, return cells `cellsM (L-1)`;
* FUP table entries `x ∈ [-3,32]` (`pieceOf_x`), `y ∈ [-1,25]`, `z ∈ [-1,18]`
  (`Tile.Construction.Intake.DispEnvTail.fup_yz`);
* FAN stations (`template_geometry`, `station_box`), the tail and segment polylines
  (`polyline_xy_bounds`, `polyline_yz_bounds`, `segment_x_bounds`), the head
  (`head_box`) and the gates `(-1,18,bayZ)`. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Dispatch.Cube
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Dispatch.Anchor (AnchoredRoot)
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms
  flagSyms cbSyms preSyms postSyms Sym)
open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-! ## 1. Frames -/

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

/-! ## 2. Word lengths -/

section Lengths

theorem len_cbSyms (ss ss' : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (bits (cbSyms ss i cs)).length = (bits (cbSyms ss' i cs)).length
  | _, [] => rfl
  | i, c :: cs => by
    simp only [cbSyms, bits_cons, bits_append, List.length_append, len_cbSyms ss ss' (i + 1) cs]
    rfl

theorem len_flagSyms (L L' : Bool) (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Tile.Construction.Encoding.SideEncoder.Mark),
      (bits (flagSyms L em t i ms)).length = (bits (flagSyms L' em' t' i ms)).length
  | _, [] => rfl
  | i, m :: ms => by
    simp only [flagSyms, bits_cons, List.length_append,
      len_flagSyms L L' em t em' t' (i + 1) ms]
    rfl

theorem len_segSyms (c : Content) (live live' : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) :
    (bits (segSyms c live em t r s)).length = (bits (segSyms c live' em' t' r s)).length := by
  simp only [segSyms, bits_cons, List.length_append,
    len_flagSyms (decide (live = some (r, s))) (decide (live' = some (r, s))) em t em' t' 0]
  rfl

theorem len_segsOf (c : Content) (live live' : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) :
    (bits (segsOf c live em t r)).length = (bits (segsOf c live' em' t' r)).length := by
  simp only [segsOf, bits_append, List.length_append,
    len_segSyms c live live' em t em' t' r]

theorem len_recsFrom (c : Content) (mk mk' : Marks) : ∀ (r k : ℕ),
    (bits (recsFrom c mk r k)).length = (bits (recsFrom c mk' r k)).length
  | _, 0 => rfl
  | r, k + 1 => by
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append,
      len_segsOf c mk.live mk'.live mk.em mk.t mk'.em mk'.t r, len_recsFrom c mk mk' (r + 1) k]
    rfl

/-- **The bit length of a rendered carried word does not depend on its marks.** -/
theorem len_render (c : Content) (mk mk' : Marks) :
    (bits (render c mk)).length = (bits (render c mk')).length := by
  simp only [render, preSyms, bits_append, bits_cons, List.length_append,
    len_cbSyms mk.sstar mk'.sstar 0 c.cb, len_recsFrom c mk mk' 1 c.n]
  rfl

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every phase word of a root has the root word's length. -/
theorem rawPhaseWord_length (root : Root) (k : ℕ) :
    (root.rawPhaseWord k).length = root.word.bits.length := by
  rw [root.word_eq]
  unfold Root.rawPhaseWord
  simp only [List.length_cons]
  rw [len_render]

/-- The root word of an anchored root has length `C + 2`. -/
theorem anchored_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  obtain ⟨context, before, hw, -, -, -, hbits, -⟩ := h
  rw [hbits]
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output
  rw [List.length_append, before.exit.trace.path.length, List.length_take, List.length_singleton]
  have hf := before.exit.final
  have hlen : before.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact Tile.Construction.Select.Cube.selectWord_length context
  omega

/-- The record count of an anchored root is below its word length. -/
theorem content_n_le {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.content.n ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  have hl := anchored_length h
  rw [root.word_eq, List.length_cons] at hl
  have := six_n_le_render root.content
    (Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val root.content.n 0)
  omega

/-! ## 3. The anchored SELECT frame -/

/-- **A local point of an anchored root's frame in the SELECT/dispatch box is in the
owner's cube.** -/
theorem root_point_cube {root : Root} (h : AnchoredRoot code hcode hseed root) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.frame.place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  rw [hframe, hf, hsender, hw]
  exact Tile.Construction.Select.Cube.select_point_cube context u h0 h1 h2

/-- The scale facts used by every piece: `32 L + 501 ≤ 17 h`. -/
theorem scale_bound (n : ℕ) :
    32 * ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 565 ≤ 17 *
        (Tile.Construction.Model.Scale.heightR5 n : ℤ) := by
  obtain ⟨-, hsc, -, -⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz at hsc
  rw [← hC2] at hsc
  push_cast at hsc
  omega

/-! ## 4. CBP slots -/

theorem mem_elbowSlots : ∀ (l : List Tile.Construction.Select.Select.Slot)
    (x : Tile.Construction.Select.Select.Slot),
    x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots l → ∃ y ∈ l, x.1 = y.1 ∨ x.1 = y.1 +
        Tile.Construction.Select.Select.pos 0 0 1
  | a :: b :: c :: rest, x, hx => by
    unfold Tile.Construction.Passes.Cbp.Elbow.elbowSlots at hx
    split_ifs at hx with h
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨a, by simp, Or.inl rfl⟩
      · exact ⟨a, by simp, Or.inr rfl⟩
      · exact ⟨c, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp [hx], Or.inl rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨y, hy, he⟩ := mem_elbowSlots (b :: c :: rest) x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
  | [], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_, _], x, hx => ⟨x, hx, Or.inl rfl⟩

/-- Every slot of an installed CBP row (either parity) lies in `[-1,31]×[-1,20]×[0,8]`. -/
theorem cbp_slot_box (side : Fin 4) (odd b bp : Bool) {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 8 := by
  cases odd
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Tile.Construction.Select.Cube.even_slot_box side false rfl b
      bp hx
    exact ⟨h0, h1, h2, h3, h4, by omega⟩
  · have hx' : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp) := hx
    obtain ⟨y, hy, he⟩ := mem_elbowSlots _ x hx'
    have hD : Tile.Construction.Family.Select.oddData side ∈
        Tile.Construction.Chain.LiftOutBox.bfData := by
      fin_cases side <;> simp [Tile.Construction.Family.Select.oddData,
          Tile.Construction.Chain.LiftOutBox.bfData]
    have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
    simp only [Bool.and_eq_true] at hB
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hy
    rcases he with he | he
    · rw [he]; exact ⟨y0, y1, y2, y3, y4, by omega⟩
    · rw [he]
      simp only [Pi.add_apply, Tile.Construction.Select.Select.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

/-! ## 5. Pieces -/

theorem phaseWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (k : ℕ) :
    (root.phaseWord k).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord k).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fupWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9) :
    (root.fupWord pass).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fanWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.fanWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

/-- The station origin of a westward-pitch driver is `32 c` east of the first station. -/
theorem stationOrigin_coords {Lb : Type} [DecidableEq Lb]
    (D : Tile.Construction.Passes.Driver.Driver 3 Lb) (h0 : D.shift 0 = -32)
    (h1 : D.shift 1 = 0) (h2 : D.shift 2 = 0) (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 0 = 32 * (c : ℤ) ∧
      Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 1 = 0 ∧
        Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, len = c + 1 + k := ⟨len - c - 1, by omega⟩
  have e1 : c + 1 + k - 1 = c + k := by omega
  have e2 : c + k - c = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply] <;>
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp only [h0, h1, h2] <;> push_cast <;> ring

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP
variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))
include h

theorem cbpStation_cube (c : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpStation root phase c trace).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ c.isLt]
  apply root_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_cube
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq exit.column.isLt (phaseWord_length h phase.val)
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
    List.mem_singleton] at hm
  subst hm
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt]
  apply root_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpReturn_cube
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := phaseWord_length h phase.val
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves]
      at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
      ((root.phaseWord phase.val).bits.length - 1)).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_map_of_mem (List.mem_append_left _ hmv)
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
  obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
  have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM
      ((root.phaseWord phase.val).bits.length - 1) ++
      [Tile.Construction.Passes.Out.BtermLiftJ.headCell ((root.phaseWord phase.val).bits.length -
          1)] :=
    List.mem_append_left _ hc
  obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
  obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
  have hm1 : (((root.phaseWord phase.val).bits.length - 1 : ℕ) : ℤ) =
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
    rw [hlen]; push_cast; ring
  rw [hm1] at cx1
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place]
  dsimp only
  rw [← hpc]
  obtain ⟨a, b, z⟩ := c
  apply root_point_cube h <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos]
        at cx0 cx1 cy0 cy1 cz0 cz1 ⊢ <;> omega

end CBP

/-- Every FUP table entry has `x ∈ [-3,32]`, `y ∈ [-1,25]`, `z ∈ [-1,18]`. -/
theorem fup_entry_box (j : Fin 9) (p : Bool) (a : Tile.Construction.Passes.Fup.SeamTables.PieceId)
    {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
        (he : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf j p a) :
    -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18 := by
  obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fup.SeamTables.pieceOf_x j p a e he
  obtain ⟨y0, y1, z0, z1⟩ := Tile.Construction.Intake.DispEnvTail.fup_yz j p a e he
  exact ⟨x0, x1, y0, y1, z0, z1⟩

/-- A FUP frame point is the root frame at the FUP base plus the pass offset. -/
theorem fupFrame_place (root : Root) (pass : Fin 9) (u : Position 3) :
    (root.fupFrame pass).place u = root.frame.place
      (Tile.Checker.TreeStock.pos 0 (17 * ((root.content.n + 2 : ℕ) : ℤ)) 0 +
        (Tile.Construction.Passes.Fup.Stage.ofsAt 0 pass.val + u)) := by
  unfold Root.fupFrame Root.fupFirstFrame
  rw [shift_place, shift_place]

theorem fanFrame_place (root : Root) (u : Position 3) :
    root.fanFrame.place u = root.frame.place
      (Tile.Checker.TreeStock.pos 0 (17 * ((root.content.n + 2 : ℕ) : ℤ)) 0 +
        (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9 + u)) := by
  unfold Root.fanFrame Root.fupFirstFrame
  rw [shift_place, shift_place]

section FUP
variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)
include h

/-- The common FUP finish: an entry `e` at an offset `o` of the FUP pass frame. -/
theorem fup_point_cube (o : Position 3) {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place
          (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1)) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hn := content_n_le h
  have hp := pass.isLt
  have hsc := scale_bound code.tiles.length
  rw [fupFrame_place]
  apply root_point_cube h <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_cube (c : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupStation root pass c).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[c.val]'c.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[c.val]'c.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ c.isLt
  exact fup_point_cube h pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_cube {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_cube (segment : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fupWord_length h pass
  have hs := segment.isLt
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if decide (segment.val = 0) then .segE else .segW) := by
    cases hb : decide (segment.val = 0) <;> rw [hb] at he <;> exact he
  set k := (root.fupWord pass).bits.length - 1 - segment.val with hkv
  have hk : (k : ℤ) + segment.val + 1 = (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 2 := by
    have : k + segment.val + 1 = (root.fupWord pass).bits.length := by omega
    exact_mod_cast this.trans hlen
  have hor : ∀ i, (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
      k i =
      (k : ℤ) * (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).shift
          i :=
    fun i => Tile.Construction.Passes.Driver.Driver.origin_apply _ _ i
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_cube {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

end FUP


/-! ## 6. FAN -/

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point
  tailPoints tailPiece serialPiece headPoints)

/-- Segment cells, either kind (`first` or not): `y ∈ [8,19]`, `z ∈ [-44,9]`. -/
theorem segment_yz_any (p first : Bool) (j : ℕ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label)
    (ha : a ∈ segmentPiece p first j) :
    8 ≤ a.1 1 ∧ a.1 1 ≤ 19 ∧ -44 ≤ a.1 2 ∧ a.1 2 ≤ 9 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hlower
      have hc : ∀ r ∈ lowerCorners first (routeColumn j),
          8 ≤ r.2.1 ∧ r.2.1 ≤ 19 ∧ -44 ≤ r.2.2 ∧ r.2.2 ≤ 9 := by
        cases first <;> simp [lowerCorners]
      have hq := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 8 19 (-44) 9 hc
        (point (lowerPoints first (routeColumn j)) i) (List.getElem_mem i.isLt)
      simpa [serialPiece, Tile.Checker.TreeStock.pos] using hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hwest
      simp [Tile.Checker.TreeStock.pos]
  · simp only [List.mem_singleton] at hfork
    subst a
    simp [Tile.Checker.TreeStock.pos]

/-- Tail cells at column `x`: `x ∈ [x, x+1]`, `y ∈ [2,8]`, `z ∈ [0,5]`. -/
theorem tail_box (p : Bool) (x : ℤ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label) (ha : a ∈ tailPiece p x) :
    x ≤ a.1 0 ∧ a.1 0 ≤ x + 1 ∧ 2 ≤ a.1 1 ∧ a.1 1 ≤ 8 ∧ 0 ≤ a.1 2 ∧ a.1 2 ≤ 5 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  have hmem : point (tailPoints x) i ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
      [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] :=
    List.dropLast_subset _ (List.getElem_mem i.isLt)
  have hxy := Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds _ x (x+1) 2 8
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  have hyz := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 2 8 0 5
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  simp only [serialPiece, Tile.Checker.TreeStock.pos]
  simp
  omega

section FAN
variable {root : Root} (h : AnchoredRoot code hcode hseed root)
include h

/-- The common FAN finish: a local point `q` of the FAN frame. -/
theorem fan_point_cube (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place q) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  have hn := content_n_le h
  have hsc := scale_bound code.tiles.length
  rw [fanFrame_place]
  apply root_point_cube h <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fanStation_cube (c : Fin root.fanWord.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanStation root c).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ c.isLt
  apply fan_point_cube h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_cube (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_cube h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_cube h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_cube h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_cube (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_cube h <;> omega

theorem fanGate_cube (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

end FAN

/-- **Every piece of an anchored dispatch root lies in the owner's cube.** -/
theorem dispatchCube : Tile.Construction.Dispatch.Anchor.DispatchCube code hcode hseed := by
  intro role hroot
  rcases role with ⟨ref, parent, source, index, choice, ce⟩
  have hm : source.moves[index.val]'index.isLt ∈ source.moves := List.getElem_mem _
  show Blocks.blockIndex _ (source.frame.place (source.moves[index.val]'index.isLt).1) =
    Tile.Construction.Encoding.GridLayout.slice.embed source.word.sender
  cases source with
  | cbpStation root phase c trace => exact cbpStation_cube hroot phase c trace hm
  | cbpExtra root phase exit key => exact cbpExtra_cube hroot phase exit key hm
  | cbpReturn root phase exit key => exact cbpReturn_cube hroot phase exit key hm
  | fupStation root pass c => exact fupStation_cube hroot pass c hm
  | fupPrefix root pass => exact fupPrefix_cube hroot pass hm
  | fupSegment root pass segment => exact fupSegment_cube hroot pass segment hm
  | fupHead root pass => exact fupHead_cube hroot pass hm
  | fanStation root c => exact fanStation_cube hroot c hm
  | fanReset root live => exact fanReset_cube hroot live hm
  | fanHead root live => exact fanHead_cube hroot live hm
  | fanGate root live bay => exact fanGate_cube hroot live bay hm

/-- **`RegistrationEnvelope` from the outgoing half alone.** -/
theorem registrationEnvelope_of_outgoing
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode hseed :=
  Tile.Construction.Dispatch.Anchor.registrationEnvelope_of_static dispatchCube out roots


/-- The remaining residuals of `finite_clean_and_root_ownership`, under exactly the field's
premises: the outgoing half of the registration envelope (static, given canonical roots),
canonical roots (`RootsCanonical`, history; owner: the sender induction), no fresh seed
centre, and the first-opening sponsor. The receiver, SELECT and dispatch envelopes are
proved. -/
def CleanRootResiduals : Prop :=
  ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
    Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
        Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
    Tile.Construction.Passes.Lift.LftCodebook.Codebook →
        Tile.Construction.Travel.RouteOK.TrvCodebook →
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
    Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code hcode hseed →
      Nonempty (Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed) ∧
        Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.NoFreshSeedCentre code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed

theorem cleanRootObligations_of (h : CleanRootResiduals) :
    Tile.Construction.Invariant.RootOwnership.CleanRootObligations := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  obtain ⟨⟨out⟩, roots, fresh, sponsor⟩ :=
    h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  exact ⟨registrationEnvelope_of_outgoing out roots, fresh, sponsor⟩


end Tile.Construction.Dispatch.Cube

#print axioms Tile.Construction.Dispatch.Cube.shift_place
#print axioms Tile.Construction.Dispatch.Cube.len_render
#print axioms Tile.Construction.Dispatch.Cube.rawPhaseWord_length
#print axioms Tile.Construction.Dispatch.Cube.anchored_length
#print axioms Tile.Construction.Dispatch.Cube.content_n_le
#print axioms Tile.Construction.Dispatch.Cube.root_point_cube
#print axioms Tile.Construction.Dispatch.Cube.scale_bound
#print axioms Tile.Construction.Dispatch.Cube.cbp_slot_box
#print axioms Tile.Construction.Dispatch.Cube.cbpStation_cube
#print axioms Tile.Construction.Dispatch.Cube.cbpExtra_cube
#print axioms Tile.Construction.Dispatch.Cube.cbpReturn_cube
#print axioms Tile.Construction.Dispatch.Cube.fupStation_cube
#print axioms Tile.Construction.Dispatch.Cube.fupPrefix_cube
#print axioms Tile.Construction.Dispatch.Cube.fupSegment_cube
#print axioms Tile.Construction.Dispatch.Cube.fupHead_cube
#print axioms Tile.Construction.Dispatch.Cube.segment_yz_any
#print axioms Tile.Construction.Dispatch.Cube.tail_box
#print axioms Tile.Construction.Dispatch.Cube.fanStation_cube
#print axioms Tile.Construction.Dispatch.Cube.fanReset_cube
#print axioms Tile.Construction.Dispatch.Cube.fanHead_cube
#print axioms Tile.Construction.Dispatch.Cube.fanGate_cube
#print axioms Tile.Construction.Dispatch.Cube.dispatchCube
#print axioms Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing
#print axioms Tile.Construction.Dispatch.Cube.cleanRootObligations_of
