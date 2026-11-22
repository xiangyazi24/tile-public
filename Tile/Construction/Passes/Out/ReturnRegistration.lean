/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.ReturnRegistration
import Tile.Construction.Passes.Out.StripWriters

/-! Original OUT extra and nonterminal BTERM parent registration.
The word, exit trace, physical frame and retained choice remain those of
the actual registered outgoing source. Terminal BTERM is a separate seam. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Out.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.EntryAncestry (Reg)
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (keyId)
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)
open Tile.Construction.Dispatch.ReturnRegistration (succ_geometry cell_pred)
open Tile.Construction.Select.ReturnRegistration (cell_head cell_stop cell_guide cell_tail0
  head_blank not_earlier_cell)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

def btermMoves (word : WordVersion) (side : Fin 4) (odd : Bool) : List StringMove :=
  (bodyM (word.bits.length-1)).map fun m =>
    (m.1,Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (spell side odd .bterm) m.2))

theorem btermMoves_length (word : WordVersion) (side : Fin 4) (odd : Bool) :
    (btermMoves word side odd).length = (bodyM (word.bits.length-1)).length := by
  simp only [btermMoves,List.length_map]

theorem btermMoves_get (word : WordVersion) (side : Fin 4) (odd : Bool)
    (i : Nat) (hi : i < (btermMoves word side odd).length) :
    (btermMoves word side odd)[i]'hi =
      (((bodyM (word.bits.length-1))[i]'(by rwa [← btermMoves_length word side odd])).1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (spell side odd .bterm)
            ((bodyM (word.bits.length-1))[i]'(by rwa [← btermMoves_length word side odd])).2)) := by
  simp only [btermMoves,List.getElem_map]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- The actual extra already has its completed final OUT station in its
strict past. No completion of the return or later arm is assumed. -/
theorem extra_station (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (extra : Occurrence) (registered : (T.1 p hp).source = .outgoing extra)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : extra.source = .outExtra word side odd exit) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (station : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing station ∧
      station.source = .outStation word side odd exit.column exit.trace ∧
      station.frame = extra.frame ∧
      station.index.val+1 = (station.source.moves station.frame.turn).length := by
  have zero : extra.index.val = 0 := by
    have hlen : (extra.source.moves extra.frame.turn).length = 1 := by rw [piece]; rfl
    have h := extra.index.isLt
    omega
  obtain ⟨a,ha,station,hs,join,hframe,last⟩ := join_writer T p hp extra registered
    (by rw [piece]; trivial) zero (fun h => by simp only [IsEntry,piece] at h)
  rw [piece] at join
  have hstation : station.source = .outStation word side odd exit.column exit.trace := by
    generalize he : station.source = s at join
    cases join with
    | outReset => rfl
  exact ⟨a,ha,station,hs,hstation,hframe,last⟩

/-- Even an interior BTERM atom retains its actual earlier extra. The
prefix extraction does not require a completed BTERM or a future gate. -/
theorem bterm_extra (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : Occurrence) (registered : (T.1 p hp).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (extra : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing extra ∧
      extra.source = .outExtra word side odd exit ∧ extra.frame = before.frame := by
  have hnot : NotOutStation before.source := by rw [piece]; trivial
  obtain ⟨a0,ha0,r0,h0,s0,f0,i0⟩ :=
    piece_index_writer T _ p hp rfl before registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1,ha1,extra,h1,join,f1,_⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0
      (fun h => by simp only [IsEntry,s0,piece] at h)
  rw [s0,piece] at join
  have he : extra.source = .outExtra word side odd exit := by
    generalize hs : extra.source = s at join
    cases join with
    | outBody => rfl
  have ha : history.rank a1 < history.rank p := lt_of_lt_of_le ha1 ha0
  exact ⟨a1,ha,extra,h1,he,f1.trans f0⟩

def OLast (T : Tower raw n) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (frame : NativeFrame) (j : Nat) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < n)
    (r : Occurrence) (col : Fin word.bits.length) (tr : OutColumn side odd word.bits col),
    (T.1 a ha).source = .outgoing r ∧ r.source = .outStation word side odd col tr ∧
    r.frame = frame ∧ col.val = j ∧ r.index.val+1 = (r.source.moves r.frame.turn).length

/-- Actual completed stations and the actual extra precede every BTERM
prefix. This extracts only existing registered nodes, never a last gate. -/
theorem return_anc (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : Occurrence) (registered : (T.1 p hp).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : before.source = .outExtra word side odd exit ∨
      before.source = .bterm word side odd exit) :
    (∀ j, j ≤ exit.column.val → OLast T word side odd before.frame j) ∧
      ∃ (extra : Occurrence), Reg T (.outgoing extra : AuthSource code hcode hseed) ∧
        extra.source = .outExtra word side odd exit ∧ extra.frame = before.frame := by
  obtain ⟨a,ha,extra,hs,he,hframe⟩ :
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
        (extra : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing extra ∧
        extra.source = .outExtra word side odd exit ∧ extra.frame = before.frame := by
    rcases piece with he | hb
    · exact ⟨p,le_rfl,before,registered,he,rfl⟩
    · obtain ⟨a,ha,extra,hs,he,hf⟩ := bterm_extra T p hp before registered word side odd exit hb
      exact ⟨a,le_of_lt ha,extra,hs,he,hf⟩
  refine ⟨?_,extra,⟨a,_,hs⟩,he,hframe⟩
  obtain ⟨b,hb,station,hbreg,hstation,hf,last⟩ :=
    extra_station T a (lt_of_le_of_lt ha hp) extra hs word side odd exit he
  intro j hj
  obtain ⟨a',ha',r,col,tr,hreg,hsrc,hlast,hfr,hcol,_⟩ :=
    Tile.Construction.Passes.Out.StripWriters.out_chain T word side odd exit.column.val b
      (lt_trans hb (lt_of_le_of_lt ha hp)) station exit.column exit.trace rfl
      hbreg hstation last j hj
  exact ⟨a',_,r,col,tr,hreg,hsrc,hfr.trans (hf.trans hframe),hcol,hlast⟩

theorem guide_mem_prior (r : Occurrence) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (col : Fin word.bits.length) (tr : OutColumn side odd word.bits col)
    (piece : r.source = .outStation word side odd col tr)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.frame.place (Position.translate (cbpStationOrigin side odd word.bits.length col.val)
      (Tile.Construction.Select.Select.pos 31 8 6)) ∈ (AuthSource.outgoing r :
          AuthSource code hcode hseed).prior := by
  obtain ⟨x,hx,hx1⟩ := Tile.Construction.Select.GuideOccupied.guide_slot side odd tr.row.b tr.row.bp
  change _ ∈ ((r.source.moves r.frame.turn).take r.index.val).map fun m => r.frame.place m.1
  have hlen : (r.source.moves r.frame.turn).length =
      ((cbpData side odd).slots tr.row.b tr.row.bp).length := by
    rw [piece]
    simp only [SourcePiece.moves,List.length_map]
  have hi : r.index.val = ((cbpData side odd).slots tr.row.b tr.row.bp).length-1 := by omega
  rw [hi]
  generalize hm : r.source.moves r.frame.turn = M at hlen
  rw [piece] at hm
  simp only [SourcePiece.moves] at hm
  rw [← hm,← List.map_take,List.map_map,← List.dropLast_eq_take]
  exact List.mem_map.mpr ⟨x,hx,by simp [hx1]⟩

theorem reg_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (r : Occurrence) (registered : Reg T (.outgoing r : AuthSource code hcode hseed))
    (position : r.position = (history.placement c).position) : False := by
  obtain ⟨a,ha,hs⟩ := registered
  have hnode := (T.1 a ha).node_eq
  rw [hs] at hnode
  have hp : (history.placement a).position = r.position := (congrArg Prod.fst hnode).symm
  exact not_earlier_cell c a (by omega) (hp.trans position)

theorem guide_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (frame : NativeFrame) (j : Nat)
    (registered : OLast T word side odd frame j)
    (position : frame.place (Position.translate (cbpStationOrigin side odd word.bits.length j)
      (Tile.Construction.Select.Select.pos 31 8 6)) = (history.placement c).position) : False := by
  obtain ⟨a,ha,r,col,tr,hs,hsrc,hf,hcol,last⟩ := registered
  have hq := guide_mem_prior (code := code) (hcode := hcode) (hseed := hseed)
    r word side odd col tr hsrc last
  rw [hf,hcol,← hs] at hq
  obtain ⟨g,hg,hpos⟩ := Tile.Construction.Tower.BlockedOccupied.prior_cells_earlier T _ a ha rfl _
      hq
  exact not_earlier_cell c g (by omega) (hpos.trans position)

theorem prior_mem_Blk (before : Occurrence) (q : Position 3)
    (member : q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
      fun m => before.frame.place m.1) :
    q ∈ (AuthSource.outgoing before : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ member)

theorem stop_mem_Blk (before : Occurrence) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd) (piece : before.source = .bterm word side odd exit) :
    before.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.outgoing before : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing before : AuthSource code hcode hseed) =
      some (.outgoing ⟨word,.out side odd⟩ before.frame) := by
    simp only [stage,piece,SourcePiece.context]
  rw [hs]
  change _ ∈ (needs hcode hseed (.outgoing ⟨word,.out side odd⟩ before.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,before.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

theorem extra_position (before : Occurrence) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd) (piece : before.source = .outExtra word side odd exit) :
    before.position = before.frame.place (Position.translate
      (columnOrigin word.bits.length (word.bits.length-1))
          (Tile.Construction.Select.Select.pos 31 2 0)) := by
  have zero : before.index.val = 0 := by
    have hlen : (before.source.moves before.frame.turn).length = 1 := by rw [piece]; rfl
    have h := before.index.isLt
    omega
  have hm : before.localMove =
      (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
        (Tile.Checker.TreeStock.pos 31 2 0),
       Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
         (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
           ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t)))) := by
    apply Option.some.inj
    change some ((before.source.moves before.frame.turn)[before.index.val]'before.index.isLt) = _
    rw [← List.getElem?_eq_getElem before.index.isLt]
    have he := congrArg (fun src : SourcePiece => (src.moves before.frame.turn)[before.index.val]?)
        piece
    exact he.trans (by rw [zero]; rfl)
  have hp : before.position = before.frame.place
      (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
        (Tile.Checker.TreeStock.pos 31 2 0)) :=
    congrArg (fun m : StringMove => before.frame.place m.1) hm
  rw [hp]
  congr 2

theorem choiceStep_of_eq (a b : Occurrence) (same : b.choice = a.choice) : ChoiceStep a b := by
  unfold ChoiceStep
  rw [← same]
  rcases b.choice with _ | r <;> simp




theorem outgoing_return_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (hd : d.source = .outExtra word side odd exit ∨
      (d.source = .bterm word side odd exit ∧
        d.index.val+1 < (d.source.moves d.frame.turn).length)) :
    ∃ after : Occurrence, SourceSuccessor d after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = d.ref ∧
      after.source = .bterm word side odd exit ∧ after.choice = d.choice ∧
      after.frame = d.frame ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc p hp hpar
  rw [hs] at position positive fresh
  have hp' : history.rank p < n := by omega
  have hs' : (T.1 p hp').source = .outgoing d := hs
  have hL : 0 < word.bits.length := by have := exit.final; omega
  have hcol : exit.column.val = word.bits.length - 1 := by
    have := exit.final; omega
  have hanc := return_anc T p hp' d hs' word side odd exit
    (hd.imp id And.left)
  obtain ⟨dref, dpar, dsrc, F, hcompat, hwne, didx, dch, dceq⟩ := d
  simp only at hd hanc
  have hf : F.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    rcases hd with he | ⟨he,_⟩ <;> rw [he] at hcompat <;> exact hcompat
  rcases hd with hd | ⟨hd, hlast⟩ <;> subst hd
  · -- the extra
    obtain ⟨i0, hi0⟩ := didx
    have h0 : i0 = 0 := by
      have := hi0
      simp [SourcePiece.moves, SourcePiece.moves] at this
      omega
    subst h0
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side with hj
    set O := cbpStationOrigin side odd
      word.bits.length exit.column.val with hO
    have hmpos : (AuthSource.outgoing (⟨dref, dpar, .outExtra word side odd exit, F, hcompat, hwne,
        ⟨0, hi0⟩, dch, dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) := by
      change F.place (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
          (Tile.Construction.Select.Select.pos 31 2 0)) = _
      rw [hO,cbpStationOrigin_eq,hcol]
    have hdtile : (⟨dref, dpar, .outExtra word side odd exit, F, hcompat, hwne, ⟨0, hi0⟩, dch,
        dceq⟩ :
        Occurrence).tile =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          ((cbpData side odd).head (keyId .bterm))) := by
      change Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          ((cbpData side odd).head
            ((cbpData side odd).keyOf exit.trace.row.t))) = _
      rw [exit.live]
      rfl
    have hmtile : (AuthSource.outgoing (⟨dref, dpar, .outExtra word side odd exit, F, hcompat, hwne,
        ⟨0, hi0⟩, dch, dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          ((cbpData side odd).head (keyId .bterm))) := hdtile
    have hpred : (AuthSource.outgoing (⟨dref, dpar, .outExtra word side odd exit, F, hcompat, hwne,
        ⟨0, hi0⟩, dch, dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).predCell =
        F.place (Position.translate O (Tile.Construction.Select.Select.pos 31 1 0)) := by
      change F.place (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
          (Tile.Construction.Select.Select.pos 31 1 0)) = _
      rw [hO,cbpStationOrigin_eq,hcol]
    rw [hmpos] at position
    rw [hmtile] at positive
    obtain ⟨e, he⟩ : ∃ e, turnJ j e = (raw.parent c).direction.opposite :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [← he] at positive position
    obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
    have hnb : ∀ q, nbr (F.place (Position.translate O
        (Tile.Construction.Select.Select.pos 31 2 0))) (turnJ j q) =
        F.place (nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0)) q) := by
      intro q
      rw [← hf]
      exact place_nbr F _ q
    by_cases hym : e = Tile.Construction.Family.SelectKeyedRoute.ym
    · exfalso
      subst hym
      apply fresh
      rw [position, hnb, cell_pred, ← hpred]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    by_cases hzp : e = Tile.Construction.Family.SelectKeyedRoute.zp
    · subst hzp
      rw [Tile.Construction.Return.KeyedReturnLinks.head_zp, Option.map_some] at hX
      have hopp : (turnJ j Tile.Construction.Family.SelectKeyedRoute.zp).opposite =
          turnJ j Tile.Construction.Family.SelectKeyedRoute.zm :=
        (Tile.Construction.Family.OwnedFrame.turnJ_opp _
            Tile.Construction.Family.SelectKeyedRoute.zp).symm
      rw [hopp, ← Option.some.inj hX] at hT
      have hc' := Tile.Construction.Return.KeyedFibre.star_fibre side odd .bterm
        (.tailEdge 0) (by decide) _ stock _ hT
      have hs'' : (Tile.Construction.Return.KeyedFibre.σ side).symm
          (turnJ j Tile.Construction.Family.SelectKeyedRoute.zm) =
          Tile.Construction.Family.SelectKeyedRoute.zm := Equiv.symm_apply_apply _ _
      rw [Tile.Construction.Return.KeyedFibre.Concl, hs''] at hc'
      have hxt : (history.placement c).tile =
          Tile.Construction.Return.KeyedFibre.keyedTile side odd .bterm (.tailRest 0) := by
        rcases hc' with ⟨r', hr', hxr⟩ | ⟨-, hz⟩
        · rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r') _ _ hr' with ⟨h1, -⟩ | h2
          · simp only [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
              Tile.Construction.Passes.Out.BtermLiftJ.RT.role.injEq] at h1
            subst h1
            exact hxr
          · exact absurd h2 (by decide)
        · exact absurd hz (by decide)
      obtain ⟨C, hC⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (word.bits.length - 1)
      have hb0 : 0 < (btermMoves word side odd).length := by
        rw [btermMoves_length, hC]; simp
      have hget0 := btermMoves_get word side odd 0 hb0
      rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hC] at hget0
      let after : Occurrence := ⟨.birth (history.rank c), dref, .bterm word side odd exit, F,
          hcompat, hwne,
        ⟨0, hb0⟩, dch, dceq⟩
      have hapos : after.position = F.place (P ((0, 2, 1) +
          sh (word.bits.length - 1 + 1))) := by
        change F.place ((btermMoves word side odd)[0]'hb0).1 = _
        rw [hget0]
        rfl
      have hatile : after.tile = Tile.Construction.Frames.Frozen.tile j (GlueLift.liftTile
          (spell side odd .bterm) (sourceFaces (.tailRest 0))) := by
        change ((btermMoves word side odd)[0]'hb0).2 = _
        rw [hget0]
        rfl
      have hcell : nbr (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
          Tile.Construction.Family.SelectKeyedRoute.zp =
          P ((0, 2, 1) + sh (word.bits.length - 1 + 1)) := by
        rw [hO, hcol]
        exact cell_tail0 side odd _ hL
      have hgeo := succ_geometry F j (hf)
        (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))
        (P ((0, 2, 1) + sh (word.bits.length - 1 + 1)))
        Tile.Construction.Family.SelectKeyedRoute.zp hcell
        ((cbpData side odd).head (keyId .bterm))
        (sourceFaces (.tailRest 0))
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
        (spell side odd .bterm)
        (spell side odd .bterm (.tailEdge 0))
        (Tile.Construction.Return.KeyedReturnLinks.head_zp _ _ _) (by
          have h := Tile.Construction.Return.KeyedReturnLinks.tail0_zm
          change sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm = _ at h
          change Option.map _
              (sourceFaces (.tailRest 0) Tile.Construction.Family.SelectKeyedRoute.zm) = _
          rw [h]
          rfl)
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          (P ((0, 2, 1) + sh (word.bits.length - 1 + 1)))
          (Position.translate O (Tile.Construction.Select.Select.pos 31 2 0))) := by
        have ho : columnOrigin word.bits.length (word.bits.length-1) = O := by
            rw [hO,cbpStationOrigin_eq,hcol]
        change F.direction (Tile.Construction.Select.Select.routeDirection
            ((btermMoves word side odd)[0]'hb0).1
          (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
              (Tile.Construction.Select.Select.pos 31 2 0))) = _
        rw [ho,hget0]
        rfl
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · refine .join _ _ (.outBody word side odd exit) rfl ?_ rfl ?_
        · rfl
        · rfl
      · rfl
      · rw [hin, hapos]
        change _ = F.place (Position.translate (columnOrigin word.bits.length (word.bits.length-1))
            (Tile.Construction.Select.Select.pos 31 2 0))
        have ho : columnOrigin word.bits.length (word.bits.length-1) = O := by
            rw [hO,cbpStationOrigin_eq,hcol]
        rw [ho]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hcell, hapos]
        · rw [hxt, hatile]
          rfl
    · exfalso
      rw [head_blank side odd .bterm e hym hzp] at hX
      cases hX
  · -- a return body cell
    set j := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side with hj
    obtain ⟨i, hi⟩ := didx
    have hlast' : i + 1 < (btermMoves word side odd).length := hlast
    have hiB : i + 1 < (bodyM (word.bits.length - 1)).length := by
      rw [← btermMoves_length word side odd]; exact hlast'
    have hget := btermMoves_get word side odd i hi
    have hget1 := btermMoves_get word side odd (i + 1) hlast'
    have hpos : (AuthSource.outgoing (⟨dref, dpar, .bterm word side odd exit, F, hcompat, hwne,
        ⟨i, hi⟩, dch, dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.1 =
        (placeMove side odd .bterm F
          ((bodyM (word.bits.length - 1))[i]'(by omega))).1 := by
      change F.place ((btermMoves word side odd)[i]'hi).1 = _
      rw [hget]
      rfl
    have hdtile : (⟨dref, dpar, .bterm word side odd exit, F, hcompat, hwne, ⟨i, hi⟩, dch, dceq⟩ :
        Occurrence).tile =
        (placeMove side odd .bterm F
          ((bodyM (word.bits.length - 1))[i]'(by omega))).2 := by
      change ((btermMoves word side odd)[i]'hi).2 = _
      rw [hget]
      rfl
    have htile : (AuthSource.outgoing (⟨dref, dpar, .bterm word side odd exit, F, hcompat, hwne,
        ⟨i, hi⟩, dch, dceq⟩ :
        Occurrence) : AuthSource code hcode hseed).move.2 =
        (placeMove side odd .bterm F
          ((bodyM (word.bits.length - 1))[i]'(by omega))).2 := hdtile
    rw [htile] at positive
    rw [hpos] at position
    rcases Tile.Construction.Return.KeyedReturnContact.body_contact side odd .bterm F
        (hf) (word.bits.length - 1) i hiB
        (history.placement c).tile stock _ positive with
      ⟨hnb, hxt⟩ | ⟨q, hq, hnb⟩ | ⟨q, hq, hnb⟩
    · let after : Occurrence := ⟨.birth (history.rank c), dref, .bterm word side odd exit, F,
        hcompat, hwne,
        ⟨i + 1, hlast'⟩, dch, dceq⟩
      have hapos : after.position = (placeMove side odd .bterm F
          ((bodyM (word.bits.length - 1))[i + 1]'hiB)).1 := by
        change F.place ((btermMoves word side odd)[i + 1]'hlast').1 = _
        rw [hget1]
        rfl
      have hatile : after.tile = (placeMove side odd .bterm F
          ((bodyM (word.bits.length - 1))[i + 1]'hiB)).2 := by
        change ((btermMoves word side odd)[i + 1]'hlast').2 = _
        rw [hget1]
        rfl
      have hpl : after.predecessorLocal =
          ((bodyM (word.bits.length - 1))[i]'(by omega)).1 := by
        rw [Occurrence.predecessorLocal,
          dif_neg (show ¬ after.index.val = 0 from Nat.succ_ne_zero i)]
        change ((btermMoves word side odd)[i]'hi).1 = _
        rw [hget]
      have hin : after.inputFace = F.direction (Tile.Construction.Select.Select.routeDirection
          ((bodyM (word.bits.length - 1))[i + 1]'hiB).1
          ((bodyM (word.bits.length - 1))[i]'(by omega)).1) := by
        rw [Occurrence.inputFace, hpl]
        change F.direction (Tile.Construction.Select.Select.routeDirection
            ((btermMoves word side odd)[i + 1]'hlast').1 _) = _
        rw [hget1]
      obtain ⟨out, l, hxy, ha, hb⟩ := Tile.Construction.Return.KeyedReturnLinks.body_chain
        (word.bits.length - 1) i hiB
      have hgeo := succ_geometry F j (hf)
        ((bodyM (word.bits.length - 1))[i]'(by omega)).1
        ((bodyM (word.bits.length - 1))[i + 1]'hiB).1 out hxy
        ((bodyM (word.bits.length - 1))[i]'(by omega)).2
        ((bodyM (word.bits.length - 1))[i + 1]'hiB).2
        (spell side odd .bterm)
        (spell side odd .bterm)
        (spell side odd .bterm l)
        (by rw [ha]; rfl) (by rw [hb]; rfl)
      refine ⟨after, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · exact .serial _ _ rfl rfl rfl (choiceStep_of_eq _ _ rfl)
      · change F.place ((btermMoves word side odd)[i]'hi).1 = F.place after.predecessorLocal
        rw [hpl, hget]
      · rw [hin, hapos]
        change _ = F.place ((btermMoves word side odd)[i]'hi).1
        rw [hget]
        exact hgeo.1
      · obtain ⟨g, hg1, hg2⟩ := hgeo.2
        refine ⟨g, ?_, ?_⟩
        · rw [hin, hatile]
          exact hg1
        · rw [hin, hdtile]
          exact hg2
      · refine Prod.ext ?_ ?_
        · rw [position, hnb, hapos]
        · rw [hxt, hatile]
    · exfalso
      have hcp := position.trans hnb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range] at hc'
      rcases hc' with rfl | rfl | ⟨k, hk, rfl⟩
      · obtain ⟨e,hreg,he,hframe⟩ := hanc.2
        have hepos := extra_position e word side odd exit he
        rw [hframe] at hepos
        apply reg_cell T c hc e hreg
        rw [hepos,hcp,cell_head side odd _ hL,cbpStationOrigin_eq]
        congr 2
      · apply fresh
        rw [hcp, cell_stop]
        exact stop_mem_Blk _ word side odd exit rfl
      · apply guide_cell T c hc word side odd F k (hanc.1 k (by omega))
        rw [hcp, cell_guide side odd _ k (by omega)]
        try rfl
    · exfalso
      apply fresh
      rw [position, hnb]
      apply prior_mem_Blk
      change _ ∈ ((btermMoves word side odd).take i).map _
      simp only [btermMoves, ← List.map_take, List.map_map]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

theorem bind_transfer (before after : Occurrence) (word : WordVersion)
    (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (source : before.source = .outExtra word side odd exit ∨
      before.source = .bterm word side odd exit)
    (target : after.source = .bterm word side odd exit)
    (choice : after.choice = before.choice) (frame : after.frame = before.frame)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String))
    (binding : before.ChoiceBinding seed event) : after.ChoiceBinding seed event := by
  cases hc : before.choice <;> rcases source with source | source <;>
    simp only [Occurrence.ChoiceBinding,source,target,choice,frame,hc] at binding ⊢
  all_goals exact binding

/-- The original outgoing OUT extra and every nonterminal BTERM birth.
All actual word, exit, choice and native frame data are preserved. -/
theorem raw_outgoing_return_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (source : before.source = .outExtra word side odd exit ∨
      (before.source = .bterm word side odd exit ∧
        before.index.val+1 < (before.source.moves before.frame.turn).length)) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,succ,href,hparent,hsrc,hchoice,hframe,node⟩ :=
    outgoing_return_node T c hc p hp hpar before registered word side odd exit source
  have hcb := (prevOf T c hc p hp).choice_bound
  rw [registered] at hcb
  obtain ⟨hdref,hbind,hearly⟩ := hcb
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.outgoing after) node.symm
    ⟨href,?_,?_⟩ trivial ?_ ?_ ?_
  · exact bind_transfer before after word side odd exit (source.imp id And.left)
      hsrc hchoice hframe _ _ hbind
  · intro ref choice
    rw [hchoice] at choice
    left
    rcases hearly ref choice with earlier | self
    · cases ref with
      | seed _ => trivial
      | birth k =>
        change k < history.rank c
        have : k < history.rank p := earlier
        omega
    · rw [self,hdref]
      exact hp
  · change after.parent = _
    rw [hparent,hdref]
  · rw [registered]
    exact AuthSourceEdge.outgoing before after succ
  · intro d h
    cases h

end

#check @outgoing_return_node
#check @raw_outgoing_return_admitted
#print axioms extra_station
#print axioms bterm_extra
#print axioms return_anc
#print axioms guide_mem_prior
#print axioms outgoing_return_node
#print axioms bind_transfer
#print axioms raw_outgoing_return_admitted

end Tile.Construction.Passes.Out.ReturnRegistration

