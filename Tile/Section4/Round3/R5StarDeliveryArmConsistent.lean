/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTrunkConsistent
import Tile.Section4.Round3.R5StarArmGeometry
import Tile.Section4.Round3.R5StarArmConsistent
import Tile.Section4.Round3.R5StarArmRootApart
import Tile.Section4.Round3.R5StarFanOutApart

/-! Exact source and frame reductions for comparing the original delivery
with its original outgoing arm. Both full tiles are retained. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryArmConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource (NativeFrame SourcePiece StringMove)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarSourceSelection (SourceSelection)
open R5StarDeliveryMoves (delivery placed)
open R5StarTrunkConsistent (deliveryLevelMoves)
open R5StarOutgoingEnvelope (At fr)
open R5StarOutgoingFrames (ptOf)
noncomputable section

/-- The unchanged original root origin in the sender's centred block frame. -/
def rootCell (n : Nat) (q : Position 3) : ScaleR5.Pt :=
  (-(32 * (R5PayloadScale.r5C n : Int)) - 81 + q 0,
    -(17 * (ScaleR5.heightR5 n : Int)) - 39 + q 1, q 2)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The anchored frame formula uses any representative of its actual turn.
This lets delivery and arm use the same side, without choosing a new frame. -/
theorem root_frame_at {root : Root}
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
    {s : Nat} (hs : root.frame.turn.val = s % 4) (q : Position 3) :
    root.frame.place q = RetentionR5Home.place code.tiles.length
      (Paper.GridLayout.slice.embed root.word.sender) s (rootCell code.tiles.length q) := by
  obtain ⟨s₀,hs₀,hplace⟩ := R5StarOutgoingFrames.root_frame_place ha
  rw [hplace q]
  unfold RetentionR5Home.place ScaleR5.rot
  rw [← hs₀,hs]
  rfl

/-- A collision of the original delivery frame with an actual arm source is
an equality in the literal unrotated chain geometry. -/
theorem source_site_eq_leg {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
    (hs : root.frame.turn.val = s % 4) {P : SourcePiece} {f : NativeFrame}
    (hA : At code.tiles.length root bay s idx i P.context f)
    {q r : Position 3} (he : root.frame.place q = f.place r) :
    rootCell code.tiles.length q =
      (R5StarOutgoingLegs.legAt code.tiles.length bay idx).place (i : Int) (ptOf r) := by
  rw [root_frame_at ha hs q,R5StarArmConsistent.at_frame_eq hA] at he
  simp only [fr,R5StarOutgoingFrames.legFrame_place] at he
  exact R5StarArmConsistent.rot_injective s (R5OutWindowGate.place_inj he)

/-- Earlier SELECT/CBP/FUP levels are southwest of the arm's first row. -/
def EarlySlab (n : Nat) (q : ScaleR5.Pt) : Prop :=
  q.1 ≤ -17 ∧ q.2.1 ≤ R5ChainFootprint.yF n - 26

/-- The full actual source boxes of every original arm leg avoid the earlier
delivery slab. This includes the retained DELAY prefix and east extension. -/
theorem early_ne_leg (n : Nat) (bay : Fin 3) (idx i : Nat)
    (hidx : idx < R5StarOutgoingLegs.len bay) {q v : ScaleR5.Pt}
    (hq : EarlySlab n q)
    (hv : R5StarArmConsistent.LocalBox n (R5StarOutgoingLegs.segAt bay idx) v) :
    q ≠ (R5StarOutgoingLegs.legAt n bay idx).place (i : Int) v := by
  have hp := R5ChainFootprint.params n
  intro he
  have hx := congrArg (fun p : ScaleR5.Pt => p.1) he
  have hy := congrArg (fun p : ScaleR5.Pt => p.2.1) he
  unfold EarlySlab at hq
  fin_cases bay
  all_goals
    simp only [R5StarOutgoingLegs.len,R5StarOutgoingLegs.segs,
      List.length_cons,List.length_nil] at hidx
  all_goals interval_cases idx
  all_goals
    simp only [R5StarArmConsistent.LocalBox,R5StarOutgoingLegs.segAt,
      R5StarOutgoingLegs.segs,R5StarOutgoingLegs.legAt,
      R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0,R5ChainFootprint.chain1,R5ChainFootprint.chain3,
      List.getD_cons_zero,List.getD_cons_succ,R5ChainFootprint.stdBox,
      R5StarDelayCube.dlyBoxR,RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1,
      R5ChainFootprint.T1,R5ChainFootprint.T31,R5ChainFootprint.T32,
      R5ChainFootprint.T33,R5ChainFootprint.yF,ScaleR5.px,
      Nat.reduceMod,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq] at hv hx hy hq
    omega

variable {G : (R5StarHistory.simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}
  {cert : R5StarAdm0.LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The actual delivery move retains its full source tile and exact level;
the SELECT suffix is embedded in its original full row only by membership. -/
theorem delivery_source_level (sel : SourceSelection cert x u) (bay : Fin 3)
    {m : R5StarDeliveryLinks.Move} (hm : m ∈ delivery sel bay) :
    ∃ (k : Fin (sel.root.content.n+12)) (a : StringMove),
      a ∈ deliveryLevelMoves sel bay k ∧ m = (sel.root.frame.place a.1,a.2) := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (R5StarTrunkConsistent.delivery_subset sel bay m hm)
  obtain ⟨k,-,ha⟩ := List.mem_flatMap.mp ha
  refine ⟨k,a,ha,?_⟩
  simpa only [sel.root_frame] using he.symm

open R5StarTrunkConsistent R5StarSelectContinuationConsistent
open R5StarGridNodup

private theorem row_cells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    cells (rowMoves sel k) = (R5StarCbpLevel.cbpLevel (rowOdd sel k)).cells
      (rowBeta sel k) sel.role.word.bits.length := by
  by_cases h : k.val = 0
  · simp only [rowMoves,rowOdd,rowBeta,dif_pos h,if_pos h]
    exact selected_fullRow_cells sel
  · simp only [rowMoves,rowOdd,rowBeta,dif_neg h,if_neg h]
    rw [phaseRow_cells,phase_word_length,selected_root_length]

private theorem row_beta_dom (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    ∀ c, rowBeta sel k c ∈ (R5StarCbpLevel.cbpLevel (rowOdd sel k)).dom := by
  by_cases h : k.val = 0
  · simpa only [rowBeta,rowOdd,dif_pos h,if_pos h,R5StarCbpLevel.cbpLevel] using
      beta_dom (selectedRows sel)
  · simpa only [rowBeta,rowOdd,dif_neg h,if_neg h,phaseBeta,R5StarCbpLevel.cbpLevel] using
      beta_dom (phaseRows sel.root ⟨k.val-1,by omega⟩)

private theorem all_rows_cells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    cells (allRows sel k) = (allData sel k).cells (allBeta sel k) sel.role.word.bits.length := by
  by_cases h : k.val < sel.root.content.n+2
  · simp only [allRows,allData,allBeta,dif_pos h]
    exact row_cells sel _
  · simp only [allRows,allData,allBeta,dif_neg h]
    rw [R5StarFupConsistent.sourceRow_cells,fup_word_length,selected_root_length]

private theorem all_rows_box (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11))
    {a : StringMove} (ha : a ∈ allRows sel k) :
    ∃ c < sel.role.word.bits.length, ∃ v, InBox v ∧ R5Lift1J.P3 a.1 = v + X c := by
  have hmem : R5Lift1J.P3 a.1 ∈ cells (allRows sel k) := List.mem_map_of_mem ha
  rw [all_rows_cells] at hmem
  have hOK : (allData sel k).OK := by
    unfold allData
    split
    · exact R5StarCbpLevel.cbpLevel_ok _
    · exact R5StarFupLevel.fupLevel_ok _ _
  have hdom : ∀ c, allBeta sel k c ∈ (allData sel k).dom := by
    unfold allBeta allData
    split
    · exact row_beta_dom sel _
    · exact R5StarFupConsistent.fupBeta_dom sel.root _
  apply LevelData.cells_box hOK hdom _ hmem
  have := sel.role.column.isLt
  omega

/-- Every actual non-FAN level lies in the earlier slab, using the original
column length and the canonical original root. No z-offset is approximated. -/
theorem all_level_early (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11))
    {a : StringMove} (ha : a ∈ allLevelMoves sel k) :
    EarlySlab code.tiles.length (rootCell code.tiles.length a.1) := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,hc,v,hv,hpoint⟩ := all_rows_box sel k hm
  have hx := congrArg (fun p : Pt => p.1) hpoint
  have hy := congrArg (fun p : Pt => p.2.1) hpoint
  simp only [R5Lift1J.P3,X,Prod.fst_add,Prod.snd_add,add_zero] at hx hy
  have hlen : sel.role.word.bits.length = R5PayloadScale.r5C code.tiles.length + 2 :=
    (selected_root_length sel).symm.trans (R5StarDispatchCube.anchored_length sel.anchored)
  have hn := R5StarOutgoingEnvelope.canonical_n sel.canonical
  have hk := k.isLt
  unfold InBox at hv
  simp only [EarlySlab,rootCell,Position.translate,PassDriverSelect.pos,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Pi.add_apply]
  unfold R5ChainFootprint.yF R5ChainFootprint.Rz RetentionR5Home.hz ScaleR5.passRows
  push_cast
  constructor <;> omega

/-- A full move of any original SELECT/CBP/FUP level misses every full move
of the original arm. Its source box and actual frame come from the arm itself. -/
theorem all_level_arm_ne (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : R5StarOutgoingSource.EntryRef) (k : Fin (sel.root.content.n+11))
    {a : StringMove} (ha : a ∈ allLevelMoves sel k)
    {b : R5StarDeliveryLinks.Move} (hb : b ∈ R5StarArmPasses.armMoves sel.root bay fork) :
    sel.root.frame.place a.1 ≠ b.1 := by
  intro he
  obtain ⟨o,⟨hanchor,-,s,hs,idx,i,hA⟩,hpos,-⟩ :=
    R5StarArmGeometry.armMoves_O sel.anchored sel.canonical bay fork hb
  have hm : o.localMove ∈ o.source.moves o.frame.turn := List.getElem_mem o.index.isLt
  have hbox := (R5StarArmConsistent.at_source_local_box hA hm).2
  have hlocal := source_site_eq_leg hanchor hs hA (q := a.1) (r := o.localMove.1)
    (he.trans hpos.symm)
  exact early_ne_leg code.tiles.length bay idx i hA.1 (all_level_early sel k ha) hbox hlocal

/-- The complete actual delivery before its FAN part misses the original arm.
The TAKE suffix, later SELECT columns, every CBP phase and all nine FUP passes
are covered by their unchanged full-row source memberships. -/
theorem before_fan_arm_ne (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : R5StarOutgoingSource.EntryRef) {a b : R5StarDeliveryLinks.Move}
    (ha : a ∈ (R5StarDeliveryMoves.selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (R5StarDeliveryMoves.phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves sel.root))
    (hb : b ∈ R5StarArmPasses.armMoves sel.root bay fork) : a.1 ≠ b.1 := by
  obtain ⟨m,hm,he⟩ := List.mem_map.mp (select_cbp_fup_subset sel a ha)
  obtain ⟨k,-,hm⟩ := List.mem_flatMap.mp hm
  have hpos : sel.root.frame.place m.1 = a.1 := by
    simpa only [sel.root_frame] using congrArg Prod.fst he
  rw [← hpos]
  exact all_level_arm_ne sel bay fork k hm hb

/-- Every full move of the complete original delivery misses every full move
of its original arm. The final FAN/OUT comparison uses the actual FAN output
and OUT read coupling; the remaining passes miss the checked root box. -/
theorem delivery_arm_ne (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : R5StarOutgoingSource.EntryRef) {a b : R5StarDeliveryLinks.Move}
    (ha : a ∈ delivery sel bay) (hb : b ∈ R5StarArmPasses.armMoves sel.root bay fork) :
    a.1 ≠ b.1 := by
  obtain ⟨o,⟨hanchor,hcanon,s,hs,idx,i,hA⟩,hpos,-⟩ :=
    R5StarArmGeometry.armMoves_O sel.anchored sel.canonical bay fork hb
  have hm : o.localMove ∈ o.source.moves o.frame.turn := List.getElem_mem o.index.isLt
  have hn := R5StarOutgoingEnvelope.canonical_n sel.canonical
  intro he
  have hsite : a.1 = o.frame.place o.localMove.1 := he.trans hpos.symm
  rcases R5StarDeliveryRootBox.delivery_rpt sel bay a ha with hr | hf
  · rw [hn] at hr
    exact R5StarArmRootApart.at_rpt_apart sel.anchored hA hm rfl hs
      (Or.inl le_rfl) hr hsite
  · by_cases hout : R5StarOutgoingLegs.segAt bay idx = .out
    · exact R5StarFanOutApart.fan_out_apart sel.anchored sel.canonical bay bay hs
        hA hout hm a hf hsite
    · have hr := R5StarDeliveryRootBox.fanMoves_rpt sel.anchored bay a hf
      rw [hn] at hr
      exact R5StarArmRootApart.at_rpt_apart sel.anchored hA hm rfl hs
        (Or.inr ⟨hout,le_rfl⟩) hr hsite

/-- The exact cross-list full-tile agreement needed by SiteConsistent on
`pre = delivery ++ armMoves`, with no additional source or geometry premise. -/
theorem delivery_arm_cross (sel : SourceSelection cert x u) (bay : Fin 3)
    (fork : R5StarOutgoingSource.EntryRef) :
    ∀ a ∈ delivery sel bay, ∀ b ∈ R5StarArmPasses.armMoves sel.root bay fork,
      a.1 = b.1 → a.2 = b.2 := by
  intro a ha b hb he
  exact False.elim (delivery_arm_ne sel bay fork ha hb he)


end
#check @root_frame_at
#print axioms root_frame_at
#check @source_site_eq_leg
#print axioms source_site_eq_leg
#check @early_ne_leg
#print axioms early_ne_leg
#check @delivery_source_level
#print axioms delivery_source_level
#check @all_level_early
#print axioms all_level_early
#check @all_level_arm_ne
#print axioms all_level_arm_ne
#check @before_fan_arm_ne
#print axioms before_fan_arm_ne
#check @delivery_arm_ne
#print axioms delivery_arm_ne
#check @delivery_arm_cross
#print axioms delivery_arm_cross
end Tile.Section4.Round3.R5StarDeliveryArmConsistent
