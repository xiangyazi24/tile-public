/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSeamReification
import Tile.Section4.Round3.R5StarActualSeedAdmission
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarOutgoingParity
import Tile.Section4.Round3.R5NativeKeyParams
import Tile.Section4.Round3.R5WordCodec
import Tile.Section4.Round3.R5StarTowerOutputs

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarS4Registration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Checker.FiniteSingletonTrace
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource (SourcePiece NativeFrame WordVersion Occurrence plainTile Engine)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingEnvelope
open FanStructuralWord (chainDigits chainId digVal_chainDigits)
open CarriedWord (outMarks)

noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-! Original final TDN11 outgoing-parent registration. The actual strict-prefix
provenance supplies parity and completed word; birth vacancy excludes the
occupied predecessor before the whole-inventory HEAD inverse is applied.
Adapted from the source-grounded the source analysis candidate. -/

/-! 1. The original final route entry and its original predecessor. -/

theorem tdn11_moves_last (w : WordVersion) (p : Bool) (j : Fin 4) :
    ((SourcePiece.tdnRoute w 11 p).moves j).getLast? =
      some (pos (-1) 18 (-7), R5NativeKeyData.tdnGate j p) := by
  obtain ⟨en, he, hc, ht⟩ := R5TdnRouteJ.gate_ent
  have hlast :
      ((SourcePiece.tdnRoute w 11 p).moves j).getLast? =
        some (pos (-1) 18 (-7),
          plainTile j (GlueLift.liftTile (R5TdnRouteJ.spellT 11 p) en.t)) := by
    simp only [SourcePiece.moves, R5TdnRouteJ.routeBody, List.getLast?_map]
    rw [R5StarPredSeams.getLast?_append_of _ _
      (R5StarPredSeams.getLast?_append_of _ _
        (by rw [List.getLast?_map, he]; rfl))]
    simp only [Option.map_some, R5TdnRouteJ.mvS, hc,
      R5TdnRouteJ.sh32_zero, add_zero]
    rfl
  have hs : GlueLift.liftTile (R5TdnRouteJ.spellT 11 p) en.t =
      R5NativeKeyData.gateSource p := by
    rw [ht]
    change R5Lift1J.relabel (R5TdnRouteJ.spellT 11 p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))) =
      TdnStructuralRoute.shearedRoleTile 11 p
        (.base (.head R5NativeKeyData.gateIdx))
    exact R5TdnRouteJ.roleTileL_spell _ _ _
  rw [hs] at hlast
  change ((SourcePiece.tdnRoute w 11 p).moves j).getLast? =
    some (pos (-1) 18 (-7),
      R5NativeKeyParams.frameTile j (R5NativeKeyData.gateSource p)) at hlast
  simpa only [R5NativeKeyParams.tdnGate_eq_frameTile] using hlast

/-- Only the fixed sheared HEAD position list is reduced here. -/
private theorem head_position_suffix :
    (R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c) =
      (R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c).take
          ((R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c).length - 2) ++
        [(-1, 18, -8), (-1, 18, -7)] := by
  decide +kernel

theorem tdn11_position_suffix (w : WordVersion) (p : Bool) (j : Fin 4) :
    ∃ pre : List (Position 3),
      (((SourcePiece.tdnRoute w 11 p).moves j).map Prod.fst) =
        pre ++ [pos (-1) 18 (-8), pos (-1) 18 (-7)] := by
  let M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 String := GlueLift.liftTile (R5TdnRouteJ.spellT 11 p)
  let pre₀ :=
    ((R5TdnRouteJ.eT.map
      (R5TdnRouteJ.mvS M (R5TdnRouteJ.sh32 ((w.bits.length : Int) - 1)))).map Prod.fst) ++
    ((R5TdnRouteJ.segG R5TdnRouteJ.eLo R5TdnRouteJ.eW M
      w.bits.length w.bits.length).map Prod.fst)
  let hs := R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c
  refine ⟨pre₀ ++ ((hs.take (hs.length - 2)).map R5OutBtermLiftJ.P), ?_⟩
  have hm :
      (((SourcePiece.tdnRoute w 11 p).moves j).map Prod.fst) =
        pre₀ ++ hs.map R5OutBtermLiftJ.P := by
    simp only [SourcePiece.moves, R5TdnRouteJ.routeBody,
      List.map_append, List.map_map, Function.comp_def, pre₀, hs, M,
      R5TdnRouteJ.mvS, R5TdnRouteJ.sh32_zero, add_zero, List.append_assoc] <;> rfl
  rw [hm]
  have hh := congrArg (List.map R5OutBtermLiftJ.P) head_position_suffix
  change hs.map R5OutBtermLiftJ.P =
    (hs.take (hs.length - 2) ++ [(-1,18,-8), (-1,18,-7)]).map
      R5OutBtermLiftJ.P at hh
  rw [hh]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  rfl

theorem tdn11_last_nodes (before : Occurrence) (w : WordVersion) (p : Bool)
    (hs : before.source = .tdnRoute w 11 p)
    (last : before.index.val + 1 = (before.source.moves before.frame.turn).length) :
    before.position = before.frame.place (pos (-1) 18 (-7)) ∧
    before.tile = R5NativeKeyData.tdnGate before.frame.turn p ∧
    before.predecessorPosition = before.frame.place (pos (-1) 18 (-8)) := by
  have hl : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7), R5NativeKeyData.tdnGate before.frame.turn p) := by
    rw [hs]
    exact tdn11_moves_last w p before.frame.turn
  have hm := R5StarPredSeams.getElem_of_getLast?
    (before.source.moves before.frame.turn) before.index.val
    before.index.isLt last hl
  have hm' : before.localMove =
      (pos (-1) 18 (-7), R5NativeKeyData.tdnGate before.frame.turn p) := hm
  refine ⟨congrArg (fun m : PhysicalMove 3 String => before.frame.place m.1) hm',
    congrArg Prod.snd hm', ?_⟩
  obtain ⟨pre, hp⟩ := tdn11_position_suffix w p before.frame.turn
  have hxs : (before.source.moves before.frame.turn).map Prod.fst =
      pre ++ [pos (-1) 18 (-8), pos (-1) 18 (-7)] := by
    rw [hs]
    exact hp
  have hlen := congrArg List.length hxs
  simp only [List.length_map, List.length_append, List.length_cons,
    List.length_nil] at hlen
  have hi : before.index.val = pre.length + 1 := by omega
  have hsub : before.index.val - 1 = pre.length := by omega
  have hk : before.index.val - 1 < (before.source.moves before.frame.turn).length := by omega
  have he := congrArg (fun xs : List (Position 3) => xs[before.index.val - 1]?) hxs
  rw [List.getElem?_map, List.getElem?_eq_getElem hk] at he
  have hr :
      (pre ++ [pos (-1) 18 (-8), pos (-1) 18 (-7)])[before.index.val - 1]? =
        some (pos (-1) 18 (-8)) := by
    rw [hsub, List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  rw [hr] at he
  have hpt : ((before.source.moves before.frame.turn)[before.index.val - 1]'hk).1 =
      pos (-1) 18 (-8) := Option.some.inj he
  unfold Occurrence.predecessorPosition Occurrence.predecessorLocal
  rw [dif_neg (show before.index.val ≠ 0 from by omega), hpt]

theorem tdnGate_support (j : Fin 4) (p : Bool) (e : Direction 3)
    (h : R5NativeKeyData.tdnGate j p e ≠ none) : e = zm ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inr rfl
  all_goals
    exfalso
    apply h
    rw [R5NativeKeyData.tdnGate_apply, R5NativeKeyData.gateSource_eq_headTile]
    fin_cases j <;> rfl

theorem vertical_down (f : NativeFrame) :
    nbr (f.place (pos (-1) 18 (-7))) zm =
      f.place (pos (-1) 18 (-8)) := by
  rcases f with ⟨origin, turn⟩
  funext axis
  fin_cases turn <;> fin_cases axis <;>
    simp [nbr, NativeFrame.place, Position.translate,
      QuarterTurn.rotatePosition, QT.rhoPow, QT.rho, QT.comp,
      pos, zm, Direction.step, AxisSign.coefficient, Pi.single_apply,
      Matrix.vecHead, Matrix.vecTail] <;> ring

theorem vertical_up (f : NativeFrame) :
    nbr (f.place (pos (-1) 18 (-7))) zp =
      f.place (pos (-1) 18 (-6)) := by
  rcases f with ⟨origin, turn⟩
  funext axis
  fin_cases turn <;> fin_cases axis <;>
    simp [nbr, NativeFrame.place, Position.translate,
      QuarterTurn.rotatePosition, QT.rhoPow, QT.rho, QT.comp,
      pos, zp, Direction.step, AxisSign.coefficient, Pi.single_apply,
      Matrix.vecHead, Matrix.vecTail] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Conditional local contact lemma; the raw theorem below supplies every premise. -/
theorem final_tdn_contact (before : Occurrence) (w : WordVersion)
    (hs : before.source = .tdnRoute w 11 false)
    (last : before.index.val + 1 = (before.source.moves before.frame.turn).length)
    (e : Direction 3) (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (hb : 0 < bondStrength R5Platform.glue.interactionLaw before.tile t e)
    (hv : nbr before.position e ∉
      (AuthSource.outgoing before : AuthSource code hcode hseed).Blk) :
    e = zp ∧ (nbr before.position e, t) =
      (before.frame.place (pos (-1) 18 (-6)), R5Q6NativeSpell.readerTile before.frame.turn) := by
  obtain ⟨hpos, htile, hpred⟩ := tdn11_last_nodes before w false hs last
  change 0 < R5Platform.glue.bond (before.tile e) (t e.opposite) at hb
  obtain ⟨g, hg, htface, _⟩ :=
    (GluePhysics.bond_pos_iff R5Platform.glue _ _).mp hb
  have hn : R5NativeKeyData.tdnGate before.frame.turn false e ≠ none := by
    rw [← htile, hg]
    simp
  rcases tdnGate_support before.frame.turn false e hn with rfl | rfl
  · exfalso
    apply hv
    rw [hpos, vertical_down, ← hpred]
    exact R5StarPredCell.predCell_mem_Blk
      (AuthSource.outgoing before : AuthSource code hcode hseed)
  · have hg' := R5Q6NativeSpell.tdnGate_zp_false before.frame.turn
    rw [← htile, hg] at hg'
    have he : g = FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, before.frame.turn) :=
      Option.some.inj hg'
    have hu : t = R5Q6NativeSpell.readerTile before.frame.turn := by
      apply R5StarSeedHeadTransfer.head_star_no_extra _ _ ht
      simpa only [show zp.opposite = zm from by decide, he] using htface
    exact ⟨rfl, Prod.ext (by rw [hpos, vertical_up]) hu⟩

/-! 2. Source truth from the registered strict prefix; fresh context. -/

theorem canonical_final_word_completed (root : Root) (bay : Fin 3)
    (canonical : R5StarDispatchAnchor.CanonicalRoot code hcode root) :
    wFin root bay =
      R5DeliverySource.completedWord code hcode code.tiles.length
        (-root.side) (chainDigits bay) (code.tileOfId root.chosen.val) := by
  have chosen_lt : root.chosen.val < code.tiles.length := by
    rw [← canonical_n canonical]
    exact root.chosen.isLt
  have hr := R5StarChainFactsOfEnvelope.renderedEq_spent
    (R5StarChainFactsOfEnvelope.renderedEq_cK canonical bay) (chainId bay)
  have hm : { mk0 root bay with sstar := none } =
      outMarks root.side
        (CarriedWordSelection.codeContent code hcode (chainDigits bay)
          (MacroSeedR5Word.seedCB code.tiles.length)
          (MacroSeedR5Word.seedProbe code.tiles.length))
        (R5WordCodec.tileIdx code (code.tileOfId root.chosen.val) + 1) := by
    rw [R5WordCodec.tileIdx_tileOfId code hcode _ chosen_lt]
    rfl
  unfold wFin
  rw [R5StarRenderFields.render_congr hr, hm,
    R5DeliverySource.completedWord_eq, neg_neg, digVal_chainDigits]

theorem tdn_word_of_O {root : Root} {bay : Fin 3} {before : Occurrence}
    (hO : O_at code hcode hseed root bay before)
    {word : WordVersion} {pass : Fin 12} {parity : Bool}
    (source : before.source = .tdnRoute word pass parity) :
    word.sender = root.word.sender ∧ word.bits = wFin root bay := by
  obtain ⟨_, _, s, _, idx, i, _, hs, _, _, hcl⟩ := hO
  have hctx : before.source.context = ⟨word, .tdn pass parity⟩ := by
    rw [source]
    rfl
  rw [hctx] at hs hcl
  obtain ⟨hseg, _⟩ := R5StarReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨_, _, _, _, hbits⟩ := hcl
  exact ⟨hs, hbits⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The caller supplies its actual earlier source, never an envelope or
a desired receiver. The result retains the entire source-prescribed word. -/
theorem raw_s4_context (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (before : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (word : WordVersion) (parity : Bool)
    (tdn : before.source = .tdnRoute word 11 parity) :
    ∃ (root : Root) (bay : Fin 3) (r : ReceiverContext code),
      O_at code hcode hseed root bay before ∧
      parity = false ∧
      r.original = word.write (SourcePiece.tdnRoute word 11 parity).output ∧
      r.original.sender = root.word.sender ∧
      r.original.bits =
        R5DeliverySource.completedWord code hcode code.tiles.length
          (-root.side) (chainDigits bay) (code.tileOfId root.chosen.val) ∧
      r.gate = before.ref ∧
      r.head = .birth (history.rank child) ∧
      before.source.handoff before.frame =
        some (.q6 r.original true r.firstFrame) := by
  have ep : history.rank parent < n := by omega
  have src : (T.1 parent ep).source = .outgoing before := source
  obtain ⟨root, bay, hO⟩ :=
    R5StarTowerOutputs.outgoingEnvelopeB raw n T parent ep before src
  have hp : parity = false := o_parityOdd hO tdn
  obtain ⟨hs, hw⟩ := tdn_word_of_O hO tdn
  let delivered := word.write (SourcePiece.tdnRoute word 11 parity).output
  have send : delivered.sender = root.word.sender := hs
  have wb : delivered.bits =
      R5DeliverySource.completedWord code hcode code.tiles.length
        (-root.side) (chainDigits bay) (code.tileOfId root.chosen.val) := by
    change Engine.output (.tdn 11) word.bits = _
    rw [R5StarReceiverInput.tdn_output, hw]
    exact canonical_final_word_completed root bay hO.2.1
  let exit := R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex root.side) bay
  let r :=
    R5StarSeamLifts.contextOnWord hcode root.word.sender exit
      delivered before.ref (.birth (history.rank child))
      (-root.side) (chainDigits bay) (code.tileOfId root.chosen.val) send wb
  have target : before.source.handoff before.frame =
      some (.q6 delivered true (before.frame.shift (pos 0 17 (-7)))) := by
    rw [tdn, R5StarOutgoingParity.tdn11_handoff, hp]
    rfl
  refine ⟨root, bay, r, hO, hp, rfl, send, wb, rfl, rfl, ?_⟩
  exact R5StarSeamLifts.contextOnWord_target hcode
    root bay before delivered (before.frame.shift (pos 0 17 (-7)))
    (.birth (history.rank child)) hO target
    (-root.side) (chainDigits bay) (code.tileOfId root.chosen.val) send wb

/-! 3. The actual native HEAD is the full HEAD of the fresh context. -/

theorem receiverHeadTile_readerTile (r : ReceiverContext code) :
    AuthSource.receiverHeadTile r = R5Q6NativeSpell.readerTile r.firstFrame.turn := by
  change FrozenFrames.tile r.turn
      (Q6StructuralSpelling.physicalSpell
        (Q6StructuralReader.readerTile true .head true .lu)) =
    FrozenFrames.tile r.turn R5SeedFirstAttach.firstReaderTile
  apply congrArg (FrozenFrames.tile r.turn)
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

theorem context_head_of_frame (r : ReceiverContext code) (f : NativeFrame)
    (hf : r.firstFrame = f.shift (pos 0 17 (-7))) :
    r.headPosition = f.place (pos (-1) 18 (-6)) := by
  calc
    r.headPosition = r.firstFrame.place (pos (-1) 1 1) :=
      (R5StarPredSeams.firstFrame_place r _).symm
    _ = f.place (pos (-1) 18 (-6)) := by
      rw [hf, R5StarPredSeams.frame_shift_place]
      apply congrArg f.place
      funext d
      fin_cases d <;> rfl

theorem context_head_tile_of_frame (r : ReceiverContext code) (f : NativeFrame)
    (hf : r.firstFrame = f.shift (pos 0 17 (-7))) :
    AuthSource.receiverHeadTile r = R5Q6NativeSpell.readerTile f.turn := by
  have ht : r.firstFrame.turn = f.turn := by rw [hf]; rfl
  rw [receiverHeadTile_readerTile, ht]

/-! 4. Static coverage of the handoff constructor, not a raw caller premise. -/

theorem q6_handoff_source {piece : SourcePiece} {frame : NativeFrame}
    {v : WordVersion} {q : Bool} {frame' : NativeFrame}
    (target : piece.handoff frame = some (.q6 v q frame')) :
    ∃ w p, piece = .tdnRoute w 11 p := by
  obtain ⟨w, pass, p, hpiece, _⟩ :=
    R5StarPredSeams.handoff_q6_frame target
  have hn : ¬ pass.val < 11 := by
    intro hlt
    have bad := target
    rw [hpiece] at bad
    simp [SourcePiece.handoff, hlt] at bad
  have hpass : pass = (11 : Fin 12) := by
    apply Fin.ext
    have hb := pass.isLt
    change pass.val = 11
    omega
  exact ⟨w, p, by simpa only [hpass] using hpiece⟩

/-! 5. The intended raw consumer, with only the original source-case split. -/

theorem raw_final_tdn_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (before : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (word : WordVersion) (parity : Bool)
    (tdn : before.source = .tdnRoute word 11 parity)
    (last : before.index.val + 1 = (before.source.moves before.frame.turn).length) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  obtain ⟨root, bay, r, hO, hp, horig, hsender, hbits, gate, self, target⟩ :=
    raw_s4_context raw T child atRank parent earlier before source word parity tdn
  have tdn' : before.source = .tdnRoute word 11 false := by
    simpa only [hp] using tdn
  obtain ⟨position, stock, bond, vacant⟩ :=
    R5StarInteriorLift.birth_contact T child atRank parent earlier parentRef
  rw [source] at position bond vacant
  rw [position] at vacant
  obtain ⟨direction, node⟩ := final_tdn_contact before word tdn' last
    (raw.parent child).direction.opposite (history.placement child).tile stock bond vacant
  obtain ⟨_, _, _, _, frame⟩ := R5StarPredSeams.handoff_q6_frame target
  have hpos : (history.placement child).position = r.headPosition :=
    position.trans ((congrArg Prod.fst node).trans
      (context_head_of_frame r before.frame frame).symm)
  have htile : (history.placement child).tile = AuthSource.receiverHeadTile r :=
    (congrArg Prod.snd node).trans
      (context_head_tile_of_frame r before.frame frame).symm
  obtain ⟨column, index, firstColumn, first, firstMove⟩ :=
    R5StarSeamReification.q6FirstMove hcode hseed r
  exact R5StarSeamLifts.s4_lift raw child parent earlier
    (prevOf T child atRank) parentRef before source r column index
    target last gate firstColumn first self firstMove hpos htile

end

end Tile.Section4.Round3.R5StarS4Registration

#check @Tile.Section4.Round3.R5StarS4Registration.raw_s4_context
#check @Tile.Section4.Round3.R5StarS4Registration.raw_final_tdn_admitted

#print axioms Tile.Section4.Round3.R5StarS4Registration.tdn11_moves_last

#print axioms Tile.Section4.Round3.R5StarS4Registration.tdn11_position_suffix

#print axioms Tile.Section4.Round3.R5StarS4Registration.tdn11_last_nodes

#print axioms Tile.Section4.Round3.R5StarS4Registration.tdnGate_support

#print axioms Tile.Section4.Round3.R5StarS4Registration.final_tdn_contact

#print axioms Tile.Section4.Round3.R5StarS4Registration.canonical_final_word_completed

#print axioms Tile.Section4.Round3.R5StarS4Registration.tdn_word_of_O

#print axioms Tile.Section4.Round3.R5StarS4Registration.raw_s4_context

#print axioms Tile.Section4.Round3.R5StarS4Registration.raw_final_tdn_admitted
