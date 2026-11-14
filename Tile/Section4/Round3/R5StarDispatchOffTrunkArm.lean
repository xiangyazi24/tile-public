/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDispatchOffTrunk
import Tile.Section4.Round3.R5StarArmConsistent
import Tile.Section4.Round3.R5StarPredSeams

/-! # Off-trunk FAN cells miss the outgoing arm (AMB-PB, paper P17 FAN/arm part)

`R5StarDispatchOffTrunk.dispatch_pre_site` leaves one comparison: a registered owner-`x` FAN
head cell after the chosen bay's fork, or another bay's gate, against the outgoing arm
`armMoves sel.root bay fork`. This module closes it:

* in the bay's OUT frame (pass `0` of leg `0`, `R5StarOutgoingFrames.bayFrame_eq`), an off-trunk
  cell has local `x ∈ [-3, 1]`, `y ∈ [1, 8]` and `z ≤ -2` or `z ≥ 19`
  (`head_after_box`, the bay heights);
* the OUT pass (leg `0`): every OUT source cell has local `z ∈ [-1, 18]` (`out_piece_z`: CBP
  slots `z ≥ 0`, the extra tile `z = 0`, the keyed return `bodyM` `z ≥ -1`, `bt_z`);
* every later leg: the literal chain layouts separate the cell box from every leg rectangle by
  the `x, y` coordinates (`fan_leg_ne`, the pattern of `R5StarArmConsistent.far_rect_ne`).

Hence `dispatch_site_mem`: at every site of `pre sel bay fork` occupied by a registered
owner-`x` dispatch occurrence, that occurrence's move is a move of `pre` (no off-trunk case).
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDispatchOffTrunkArm
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource (WordVersion EntryRef cbpData NativeFrame StringMove)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarDeliveryMoves (pieceMoves placed delivery)
open R5StarDispatchSamePath (OffTrunk move_eq_get)
open R5StarDispatchOffTrunk (fanHead_pos fanGate_pos get_congr fanHead_length)
open R5StarOutgoingLegs (Seg segAt legAt)
open R5StarOutgoingEnvelope (At fr)
open R5StarOutgoingFrames (ptOf legFrame)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. OUT source cells have local height in `[-1, 18]` -/

section Out
open R5OutBtermLiftJ

/-- The heights of the four fixed blocks of the keyed return are at least `-1`. -/
theorem bt_z : ∀ c ∈ tailC ++ segC .first ++ segC .middle ++ headC, -1 ≤ c.2.2 := by
  decide +kernel

theorem shifted_z (c : Pt) (k : ℕ) : (c + sh k).2.2 = c.2.2 := by
  simp only [sh, Prod.snd_add, add_zero]

theorem bodyM_z (k : ℕ) {m} (hm : m ∈ bodyM k) : -1 ≤ (ptOf m.1).2.2 := by
  simp only [bodyM, List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ tailC := List.mem_map_of_mem hx
    have := bt_z x.1 (by simp only [List.mem_append]; tauto)
    show -1 ≤ (x.1 + sh _).2.2
    rw [shifted_z]; exact this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ segC .first := List.mem_map_of_mem hx
    have := bt_z x.1 (by simp only [List.mem_append]; tauto)
    show -1 ≤ (x.1 + sh _).2.2
    rw [shifted_z]; exact this
  · obtain ⟨j, -, -, x, hx, rfl⟩ := R5StarPieceBoxRoutes.mem_segsM hm
    have hc : x.1 ∈ segC .middle := List.mem_map_of_mem hx
    have := bt_z x.1 (by simp only [List.mem_append]; tauto)
    show -1 ≤ (x.1 + sh _).2.2
    rw [shifted_z]; exact this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ headC := by
      simp only [headC, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hx)
    have := bt_z x.1 (by simp only [List.mem_append]; tauto)
    show -1 ≤ (x.1 + sh _).2.2
    rw [shifted_z]; exact this

end Out

/-- **Every OUT source cell has local height at least `-1`.** -/
theorem out_piece_z (P : R5StarOutgoingSource.SourcePiece) (side : Fin 4) (odd : Bool)
    (hk : P.context.kind = .out side odd) (j : Fin 4) {a : StringMove} (ha : a ∈ P.moves j) :
    -1 ≤ (ptOf a.1).2.2 := by
  cases P
  case outStation word side' odd' c trace =>
    simp only [R5StarOutgoingSource.SourcePiece.moves] at ha
    obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp ha
    have hb := R5StarDispatchCube.cbp_slot_box side' odd' _ _ hslot
    have hc := c.isLt
    rw [R5StarDelayCube.ptOf_translate, R5StarOutgoingSource.cbpStationOrigin_eq,
      R5StarDispatchCube.columnOrigin_coords _ _ hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  case outExtra word side' odd' exit =>
    simp only [R5StarOutgoingSource.SourcePiece.moves, List.mem_singleton] at ha
    subst ha
    have hL := exit.final
    rw [R5StarDelayCube.ptOf_translate, R5StarDispatchCube.columnOrigin_coords _ _ (by omega)]
    simp only [Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    omega
  case bterm word side' odd' exit =>
    simp only [R5StarOutgoingSource.SourcePiece.moves] at ha
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp ha
    exact bodyM_z _ hm'
  all_goals simp [R5StarOutgoingSource.SourcePiece.context] at hk

/-! ## 2. Off-trunk cells in FAN-local coordinates -/

/-- FAN head cells after a bay's fork: `x ∈ [-3, 1]`, `y ∈ [18, 25]`, height at most
`bayZ bay - 2`. -/
theorem head_after_box (bay : Fin 3) :
    ∀ q ∈ (FanStructuralRoute.headPoints (-1)).drop (FanStructuralHeadBays.bayForkNat bay + 1),
      -3 ≤ q.1 ∧ q.1 ≤ 1 ∧ 18 ≤ q.2.1 ∧ q.2.1 ≤ 25 ∧ q.2.2 + 2 ≤ FanStructuralCore.bayZ bay := by
  fin_cases bay <;> decide +kernel

/-- The FAN-local region of an off-trunk cell toward `bay`. -/
def FanLocal (bay : Fin 3) (v : Position 3) : Prop :=
  -3 ≤ v 0 ∧ v 0 ≤ 1 ∧ 18 ≤ v 1 ∧ v 1 ≤ 25 ∧
    (v 2 + 2 ≤ FanStructuralCore.bayZ bay ∨ FanStructuralCore.bayZ bay + 19 ≤ v 2)

theorem head_local (bay : Fin 3) (i : Fin (FanStructuralRoute.headPoints (-1)).length)
    (hi : FanStructuralHeadBays.bayForkNat bay < i.val) :
    FanLocal bay (FanStructuralHeadSegments.headPosition i) := by
  have hk : FanStructuralHeadBays.bayForkNat bay + 1 + (i.val - (FanStructuralHeadBays.bayForkNat bay + 1)) =
      i.val := by omega
  have hlt : i.val - (FanStructuralHeadBays.bayForkNat bay + 1) <
      ((FanStructuralRoute.headPoints (-1)).drop (FanStructuralHeadBays.bayForkNat bay + 1)).length := by
    rw [List.length_drop]; have := i.isLt; omega
  have hmem := List.getElem_mem hlt
  rw [List.getElem_drop] at hmem
  have hq := head_after_box bay _ hmem
  have he : (FanStructuralRoute.headPoints (-1))[FanStructuralHeadBays.bayForkNat bay + 1 +
      (i.val - (FanStructuralHeadBays.bayForkNat bay + 1))] = FanStructuralRoute.point
        (FanStructuralRoute.headPoints (-1)) i := by
    simp only [hk, FanStructuralRoute.point]
  rw [he] at hq
  unfold FanLocal FanStructuralHeadSegments.headPosition
  simp only [Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem gate_local {bay b : Fin 3} (hb : b ≠ bay) :
    FanLocal bay (PassDriverSelect.pos (-1) 18 (FanStructuralCore.bayZ b)) := by
  unfold FanLocal
  simp only [PassDriverSelect.pos, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fin_cases b <;> fin_cases bay <;> simp_all [FanStructuralCore.bayZ]

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **An off-trunk dispatch occurrence sits at a FAN-local cell of `sel.root`.** -/
theorem offTrunk_local (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {d : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) (hoff : OffTrunk bay d) :
    ∃ v, FanLocal bay v ∧ d.position = sel.root.fanFrame.place v := by
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [← R5StarDispatchSamePath.owner_eq, hsender, sel.root_sender]
  obtain ⟨hw, hs, hp, hf⟩ :=
    R5StarOriginalDispatchProgram.registered_prospective_original_program cert sel o d hreg howner
  have hP := R5StarRootPhysicalFields.physicalProgramEq_of_original _ _ hw hs hp hf
  have hdone := R5StarBayWord.fanFinalState_done sel.root
  rcases hoff with ⟨root, live, hsrc, hi⟩ | ⟨root, live, b, hsrc, hb⟩
  · have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hlenEq : pieceMoves (.fanHead root live) = pieceMoves (.fanHead sel.root hdone) := by
      subst hroot
      simp only [pieceMoves, R5StarOutgoingSource.Dispatch.SourcePiece.frame,
        R5StarOutgoingSource.Dispatch.SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have h0 : d.index.val < (pieceMoves d.source).length := by
      simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt
    have h1 : d.index.val < (pieceMoves (.fanHead root live)).length :=
      lt_of_lt_of_eq h0 (congrArg (fun P => (pieceMoves P).length) hsrc)
    have hiL : d.index.val < (pieceMoves (.fanHead sel.root hdone)).length :=
      lt_of_lt_of_eq h1 (congrArg List.length hlenEq)
    have hm : (d.position, d.tile) = (pieceMoves (.fanHead sel.root hdone))[d.index.val] :=
      (move_eq_get d).trans ((get_congr (congrArg pieceMoves hsrc) d.index.val h0).trans
        (get_congr hlenEq d.index.val h1))
    refine ⟨_, head_local bay ⟨d.index.val, lt_of_lt_of_eq hiL (fanHead_length sel.root hdone)⟩ hi,
      (congrArg Prod.fst hm).trans (fanHead_pos sel.root hdone _ hiL)⟩
  · have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hgEq : pieceMoves (.fanGate root live b) = pieceMoves (.fanGate sel.root hdone b) := by
      subst hroot
      simp only [pieceMoves, R5StarOutgoingSource.Dispatch.SourcePiece.frame,
        R5StarOutgoingSource.Dispatch.SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have hmem : (d.position, d.tile) ∈ pieceMoves (.fanGate sel.root hdone b) := by
      have := R5StarDispatchSamePath.move_mem d
      rw [hsrc, hgEq] at this
      exact this
    exact ⟨_, gate_local hb, fanGate_pos sel.root hdone b hmem⟩

/-! ## 3. FAN frame in the bay's OUT frame -/

theorem fan_place_bay (root : Root) (bay : Fin 3) (v : Position 3) :
    root.fanFrame.place v = (root.bayFrame bay).place
      (Position.translate (PassDriverSelect.pos 0 (-17) (-FanStructuralCore.bayZ bay)) v) := by
  unfold Root.bayFrame
  rw [R5StarPredSeams.frame_shift_place]
  apply congrArg root.fanFrame.place
  funext k
  fin_cases k <;> simp [Position.translate, PassDriverSelect.pos, Tile.Checker.TreeStock.pos,
    Matrix.vecHead, Matrix.vecTail]

/-- The cell box of an off-trunk cell in the OUT pass frame. -/
def FanBox (w : ScaleR5.Pt) : Prop := -3 ≤ w.1 ∧ w.1 ≤ 1 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ 8

/-! ## 4. Later legs: the literal chain layouts -/

private theorem fan_leg_chain0 (n : Nat) (b : Nat) (j : Int) (w v : ScaleR5.Pt)
    (hb : b < R5StarOutgoingLegs.len (0 : Fin 3)) (h1 : 1 ≤ b)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (0 : Fin 3) b).hi)
    (hw : FanBox w) (hv : R5StarArmConsistent.LocalBox n (segAt (0 : Fin 3) b) v) :
    (legAt n (0 : Fin 3) 0).place 0 w ≠ (legAt n (0 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs,
      List.length_cons, List.length_nil] at hb
  unfold FanBox at hw
  interval_cases b
  all_goals
    simp only [R5StarArmConsistent.LocalBox, segAt, R5StarOutgoingLegs.segs, legAt,
      R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
      List.getD_cons_zero, List.getD_cons_succ,
      R5ChainFootprint.stdBox, R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
      R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
      R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
      Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.fst_add, Prod.snd_add] at hv hj hx hy
    omega

private theorem fan_leg_chain1 (n : Nat) (b : Nat) (j : Int) (w v : ScaleR5.Pt)
    (hb : b < R5StarOutgoingLegs.len (1 : Fin 3)) (h1 : 1 ≤ b)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) b).hi)
    (hw : FanBox w) (hv : R5StarArmConsistent.LocalBox n (segAt (1 : Fin 3) b) v) :
    (legAt n (1 : Fin 3) 0).place 0 w ≠ (legAt n (1 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs,
      List.length_cons, List.length_nil] at hb
  unfold FanBox at hw
  interval_cases b
  all_goals
    simp only [R5StarArmConsistent.LocalBox, segAt, R5StarOutgoingLegs.segs, legAt,
      R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
      List.getD_cons_zero, List.getD_cons_succ,
      R5ChainFootprint.stdBox, R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
      R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
      R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
      Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.fst_add, Prod.snd_add] at hv hj hx hy
    omega

private theorem fan_leg_chain3 (n : Nat) (b : Nat) (j : Int) (w v : ScaleR5.Pt)
    (hb : b < R5StarOutgoingLegs.len (2 : Fin 3)) (h1 : 1 ≤ b)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) b).hi)
    (hw : FanBox w) (hv : R5StarArmConsistent.LocalBox n (segAt (2 : Fin 3) b) v) :
    (legAt n (2 : Fin 3) 0).place 0 w ≠ (legAt n (2 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len, R5StarOutgoingLegs.segs,
      List.length_cons, List.length_nil] at hb
  unfold FanBox at hw
  interval_cases b
  all_goals
    simp only [R5StarArmConsistent.LocalBox, segAt, R5StarOutgoingLegs.segs, legAt,
      R5StarOutgoingLegs.chainLegAt, R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0, R5ChainFootprint.chain1, R5ChainFootprint.chain3,
      List.getD_cons_zero, List.getD_cons_succ,
      R5ChainFootprint.stdBox, R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1,
      R5ChainFootprint.T1, R5ChainFootprint.T31, R5ChainFootprint.T32,
      R5ChainFootprint.T33, R5ChainFootprint.yF, ScaleR5.px,
      Fin.isValue, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.fst_add, Prod.snd_add] at hv hj hx hy
    omega

/-- **The off-trunk cell box misses every later leg of the bay's chain.** -/
theorem fan_leg_ne (n : Nat) (bay : Fin 3) (b : Nat) (j : Int) (w v : ScaleR5.Pt)
    (hb : b < R5StarOutgoingLegs.len bay) (h1 : 1 ≤ b)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n bay b).hi)
    (hw : FanBox w) (hv : R5StarArmConsistent.LocalBox n (segAt bay b) v) :
    (legAt n bay 0).place 0 w ≠ (legAt n bay b).place j v := by
  fin_cases bay
  · exact fan_leg_chain0 n b j w v hb h1 hj0 hj hw hv
  · exact fan_leg_chain1 n b j w v hb h1 hj0 hj hw hv
  · exact fan_leg_chain3 n b j w v hb h1 hj0 hj hw hv

/-! ## 5. The arm -/

theorem same_leg_z_eq (leg : RetentionR5Home.Leg) (i : Int) (u v : ScaleR5.Pt)
    (he : leg.place i u = leg.place i v) : u.2.2 = v.2.2 := by
  change leg.T + ScaleR5.rot (leg.ox+u.1,leg.y+17*i+u.2.1,leg.z+leg.dz*i+u.2.2) leg.j =
    leg.T + ScaleR5.rot (leg.ox+v.1,leg.y+17*i+v.2.1,leg.z+leg.dz*i+v.2.2) leg.j at he
  have hl := R5StarArmConsistent.rot_injective leg.j (add_left_cancel he)
  have hz := congrArg (fun q : ScaleR5.Pt => q.2.2) hl
  simp only at hz
  omega

theorem rot_mod (v : ScaleR5.Pt) {s s' : Nat} (h : s % 4 = s' % 4) :
    ScaleR5.rot v s = ScaleR5.rot v s' := by
  unfold ScaleR5.rot; rw [h]

/-- **An off-trunk dispatch occurrence misses every arm move.** -/
theorem offTrunk_arm_ne (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {d : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) (hoff : OffTrunk bay d) :
    ∀ a ∈ R5StarArmPasses.armMoves sel.root bay fork, a.1 ≠ d.position := by
  intro a ha hpos
  obtain ⟨v, hv, hdv⟩ := offTrunk_local cert sel bay hreg hsender hoff
  obtain ⟨s, idx, i, idx', j, P, Q, f, g, a', b', hs, -, -, hA, -, ha', -, hf, -, hbox, -,
      hma, -⟩ :=
    R5StarArmConsistent.arm_moves_source_pair sel.anchored sel.canonical bay fork ha ha
  obtain ⟨s1, hs1, hAout⟩ := R5StarArmPasses.out_at sel.anchored sel.canonical bay fork
  have hbf := R5StarArmConsistent.at_frame_eq hAout
  obtain ⟨w, hwdef⟩ : ∃ w : Position 3,
      w = Position.translate (PassDriverSelect.pos 0 (-17) (-FanStructuralCore.bayZ bay)) v :=
    ⟨_, rfl⟩
  have hdw : d.position = (fr code.tiles.length sel.root bay s1 0 0).place w := by
    rw [hdv, fan_place_bay sel.root bay v, hbf, hwdef]
  have he : (fr code.tiles.length sel.root bay s idx i).place a'.1 =
      (fr code.tiles.length sel.root bay s1 0 0).place w := by
    rw [← hf, ← hdw, ← hpos, hma]
  unfold fr at he
  rw [R5StarOutgoingFrames.legFrame_place, R5StarOutgoingFrames.legFrame_place] at he
  have hr := R5OutWindowGate.place_inj he
  rw [rot_mod _ (show s1 % 4 = s % 4 by omega)] at hr
  have hleg := R5StarArmConsistent.rot_injective s hr
  have hpw : ptOf w = (v 0, v 1 - 17, v 2 - FanStructuralCore.bayZ bay) := by
    rw [hwdef, R5StarDelayCube.ptOf_translate]
    simp only [PassDriverSelect.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Prod.mk.injEq]
    omega
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := hv
  have hidx := hA.1
  by_cases h0 : idx = 0
  · subst h0
    obtain ⟨-, -, -, -, hcl⟩ := hA
    rw [R5StarOutgoingLegs.seg_zero] at hcl
    obtain ⟨hi0, -, hk, -⟩ := hcl
    subst hi0
    have hz := same_leg_z_eq _ _ _ _ hleg
    rw [hpw] at hz
    simp only at hz
    have hlo := out_piece_z P _ _ hk f.turn ha'
    have hhi : (ptOf a'.1).2.2 ≤ 18 := by
      rw [R5StarOutgoingLegs.seg_zero] at hbox
      exact hbox.2.2.2.2.2
    rcases hv4 with hv4 | hv4 <;> omega
  · have hpass := R5StarArmConsistent.at_pass_le_hi hA
    exact fan_leg_ne code.tiles.length bay idx (i : Int) (ptOf w) (ptOf a'.1) hidx (by omega)
      (Nat.cast_nonneg _) hpass
      (by unfold FanBox; rw [hpw]; simp only; omega) hbox hleg.symm

/-! ## 6. Same-path membership at every `pre` site -/

/-- **Same-path identity for dispatch (site form).** At every site of `pre sel bay fork`
occupied by a registered owner-`x` dispatch occurrence `d`, the occurrence's move is a move of
`pre sel bay fork`. -/
theorem dispatch_site_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {d : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    ∀ a ∈ R5StarDeliveryPrefixStock.pre sel bay fork, a.1 = d.position →
      (d.position, d.tile) ∈ R5StarDeliveryPrefixStock.pre sel bay fork := by
  intro a ha hpos
  rcases R5StarDispatchOffTrunk.dispatch_pre_site cert sel bay fork hreg hsender a ha hpos with
    h | ⟨hoff, harm⟩
  · exact h
  · exact absurd hpos (offTrunk_arm_ne cert sel bay fork hreg hsender hoff a harm)

end
end Tile.Section4.Round3.R5StarDispatchOffTrunkArm

#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.out_piece_z
#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.head_after_box
#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.offTrunk_local
#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.fan_leg_ne
#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.offTrunk_arm_ne
#print axioms Tile.Section4.Round3.R5StarDispatchOffTrunkArm.dispatch_site_mem
