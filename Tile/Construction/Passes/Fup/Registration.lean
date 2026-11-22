/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.ReturnRegistration
import Tile.Construction.Passes.Fup.Contact
import Tile.Construction.Passes.Fup.PieceOwned
import Tile.Construction.Passes.Fup.FanEntryRecipeCover
import Tile.Construction.Orientation.Fan

/-! Original FUP return-piece parent registration.
The installed whole-U* contact theorem, original numeric route certificates
and strict-past blockers register every prefix, segment and head atom of
all nine passes, including the final FAN header handoff. Station-parent
registration remains a separate source case. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

/-- The two original FAN launch-label masks have only the north output
direction. This reads two mask leaves, without scanning source rows. -/
theorem fan_mask_direction (c : Nat) (hc : c = 7884 ∨ c = 7885)
    (d : Direction 3)
    (hd : Tile.Construction.Passes.Fup.Check.bit (Tile.Construction.Passes.Fup.Check.maskOf c)
      (Tile.Construction.Passes.Fup.Check.idx d) = true) : d = Tile.Checker.TreeStock.zp := by
  rcases hc with rfl | rfl <;>
    rcases d with ⟨axis, sign⟩ <;> fin_cases axis <;> cases sign <;>
    revert hd <;> decide +kernel

/-- A non-input FAN launch face of a genuine source row points north.
The direction follows from the checked original row mask. -/
theorem fan_face_direction (k : Nat) (hk : k < 7884)
    (p : Direction 3) (hp : Tile.Construction.Passes.Fup.Check.predOf k = some p)
    (d : Direction 3) (notInput : d ≠ p)
    (c : Label) (face : Tile.Construction.Passes.Fup.Check.rowTile k d = some c)
    (fan : c.val = 7884 ∨ c.val = 7885) : d = Tile.Checker.TreeStock.zp := by
  obtain ⟨p', hp', mask⟩ := Tile.Construction.Passes.Fup.Check.out_mask
    Tile.Construction.Passes.Fup.CheckRun.fupCheck_true k hk
  rw [hp] at hp'
  cases hp'
  exact fan_mask_direction c.val fan d (mask d c face notInput)

/-- The two original reference placeholders are genuine reference stock
receivers; neither belongs to the installed owned FUP source family. -/
theorem bonus_mem (p : Bool) : Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈ tileSet := by
  cases p
  · exact inventoryTileAt_mem 7885 (by decide)
  · exact inventoryTileAt_mem 7884 (by decide)

theorem bonus_not_owned (p : Bool) :
    Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∉
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  intro owned
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset] at owned
  exact (Finset.mem_sdiff.mp owned).2 (Tile.Construction.Intake.MigratedCore.fupLaunchTile_excluded
      p)

/-- An original FAN launch code has the corresponding reference bonus
receiver. This uses the two already checked boundary-row identities. -/
theorem fan_numeric_receiver (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile)
    (c : Label) (face : t Tile.Checker.TreeStock.zp = some c)
    (fan : c.val = 7884 ∨ c.val = 7885) :
    ∃ p, Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
      receivers t Tile.Checker.TreeStock.zp := by
  have candidate : ∃ p, Tile.Construction.Intake.MigratedCore.fupLaunchTile p
      Tile.Checker.TreeStock.zm = some c := by
    rcases fan with hc | hc
    · have he : c = (⟨7884, by decide⟩ : Label) := Fin.ext hc
      subst c
      exact ⟨true, by rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]; rfl⟩
    · have he : c = (⟨7885, by decide⟩ : Label) := Fin.ext hc
      subst c
      exact ⟨false, by rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]; rfl⟩
  obtain ⟨p, hp⟩ := candidate
  refine ⟨p, ?_⟩
  rw [receivers, face]
  change Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
    portFiber (Tile.Checker.TreeStock.zm, some c)
  rw [← portIndex_lookup,
    PortIndex.mem_lookup_iff _ tileSet portIndex_check]
  exact ⟨bonus_mem p, hp⟩

/-- A FAN contact at an internal checked step can only point at one of
that step's actual blocker cells: it cannot be its owned FUP successor.
The row masks, reference receiver fibre and owned-next proof together
exclude the boundary placeholder without assuming a FAN classifier. -/
theorem internal_fan_blocked
    (occupied : Finset (Position 3)) (current next : Position 3 ×
      Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex occupied
      ⟨current, out, next⟩)
    (ownedNext : next.2 ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (k : Nat) (hk : k < 7884) (currentRow : current.2 =
        Tile.Construction.Passes.Fup.Check.rowTile k)
    (p : Direction 3) (hp : Tile.Construction.Passes.Fup.Check.predOf k = some p)
    (d : Direction 3) (notInput : d ≠ p) (c : Label)
    (face : current.2 d = some c) (fan : c.val = 7884 ∨ c.val = 7885) :
    nbr current.1 d ∈ occupied := by
  have north := fan_face_direction k hk p hp d notInput c (currentRow ▸ face) fan
  obtain ⟨bonus, receives⟩ := fan_numeric_receiver current.2 c (north ▸ face) fan
  have incoming : Tile.Construction.Intake.MigratedCore.fupLaunchTile bonus ∈
      indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2 d := by
    rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue, north]
    exact receives
  by_cases forward : d = out
  · rw [forward, step.2.2.1] at incoming
    have eq := Finset.mem_singleton.mp incoming
    exact False.elim (bonus_not_owned bonus (eq ▸ ownedNext))
  · rcases step.2.2.2 d forward with blocked | empty
    · exact blocked
    · rw [empty] at incoming
      simpa using incoming

/-- The four original FUP source constructors, with their actual root.
Station sources occur here only to retain earlier-rank input provenance. -/
inductive FupSource (root : Dispatch.Root) : Dispatch.SourcePiece → Prop where
  | station (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
      FupSource root (.fupStation root pass c)
  | pre (pass : Fin 9) : FupSource root (.fupPrefix root pass)
  | segment (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
      FupSource root (.fupSegment root pass s)
  | head (pass : Fin 9) : FupSource root (.fupHead root pass)

/-- Every emitted tile is an installed owned FUP row. The payload and
physical rendering are the original source entries, not inferred labels. -/
theorem source_owned_move {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : FupSource root s) (m : StringMove) (member : m ∈ s.moves) :
    ∃ t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile,
      t ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock ∧ m.2 =
          Dispatch.fupTile root.side t := by
  cases source with
  | station pass c =>
      change m ∈ Dispatch.fupMoves root.side _ _ at member
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      exact ⟨_, Tile.Construction.Passes.Fup.PieceOwned.station_owned pass (root.fupParity pass)
        ((root.fupWord pass).bits[c.val]'c.isLt) e he, rfl⟩
  | pre pass =>
      change m ∈ Dispatch.fupMoves root.side _ _ at member
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      exact ⟨_, Tile.Construction.Passes.Fup.PieceOwned.prefix_owned pass (root.fupParity pass) e
          he, rfl⟩
  | segment pass s =>
      change m ∈ Dispatch.fupMoves root.side _ _ at member
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      exact ⟨_, Tile.Construction.Passes.Fup.PieceOwned.segment_owned pass (root.fupParity pass)
        (decide (s.val = 0)) e he, rfl⟩
  | head pass =>
      change m ∈ Dispatch.fupMoves root.side _ _ at member
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      exact ⟨_, Tile.Construction.Passes.Fup.PieceOwned.head_owned pass (root.fupParity pass) e he,
          rfl⟩

theorem source_family {root : Dispatch.Root} (r : Dispatch.Occurrence)
    (source : FupSource root r.source) :
    r.tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        (Tile.Construction.Labels.Inventory.Fam.fup root.side)).stock := by
  obtain ⟨t, owned, tile⟩ := source_owned_move source r.localMove
    (List.getElem_mem r.index.isLt)
  rw [show r.tile = Dispatch.fupTile root.side t from tile]
  exact Tile.Construction.Dispatch.PresenterChainA.fupRender_mem root.side t owned

/-- The source graph itself identifies every possible FUP predecessor.
No future source completion is used to extract this disjunction. -/
theorem fup_join_parent {root : Dispatch.Root} {before after : Dispatch.SourcePiece}
    (source : FupSource root after) (join : Dispatch.PieceJoin before after) :
    FupSource root before ∨
      ∃ (phase : Fin (root.content.n+1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        before = .cbpReturn root phase exit key ∧ phase.val = root.content.n := by
  cases source <;> cases join <;>
    first
    | exact Or.inl (FupSource.station _ _)
    | exact Or.inl (FupSource.pre _)
    | exact Or.inl (FupSource.segment _ _)
    | exact Or.inl (FupSource.head _)
    | exact Or.inr ⟨_, _, _, rfl, by assumption⟩

theorem fup_parent {root : Dispatch.Root} {before after : Dispatch.Occurrence}
    (source : FupSource root after.source)
    (edge : Dispatch.SourceSuccessor before after) :
    FupSource root before.source ∨
      ∃ (phase : Fin (root.content.n+1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        before.source = .cbpReturn root phase exit key ∧
        phase.val = root.content.n ∧ before.index.val+1 = before.source.moves.length := by
  rcases edge.graph with ⟨same, index, choice⟩ | ⟨index, refine, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (same ▸ source)
  · unfold Dispatch.PendingRefinement at refine
    split at refine
    next old ph col tr new ph' col' tr' oldSource childSource =>
      rw [childSource] at source
      cases source
    · exact refine.elim
  · rcases fup_join_parent source join with h | ⟨ph, ex, key, hs, final⟩
    · exact Or.inl h
    · exact Or.inr ⟨ph, ex, key, hs, final, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay oldSource childSource =>
      rw [childSource] at source
      cases source
    · exact branch.elim

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Earlier registered blockers are occupied in the genuine finite past,
also when the current occurrence is itself below the tower's upper bound. -/
theorem registered_fresh (T : Tower raw N) (a b : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank b) :
    (history.placement b).position ∉ (T.1 a ha).source.Blk := by
  intro member
  obtain ⟨past⟩ := history.finitePast_nonempty b
  have occupied := Tile.Construction.Tower.BlockedOccupied.blk_occupied T a b ha earlier past
    (history.placement b).position member
  exact occupied (Tile.Construction.Invariant.ParentPresent.past_canAttach b past).2.1

/-- The assigned input recovered at an actual registered FUP node points
at its genuine blocked predecessor. This is propagated through earlier
nodes, instead of evaluating the original input table at every source row. -/
def InputBlocked (root : Dispatch.Root) (r : Dispatch.Occurrence) : Prop :=
  ∃ (k : Nat) (hk : k < 7884) (p : Direction 3),
    r.tile = Tile.Construction.Passes.Fup.Contact.fupTile root.side k ∧
    Tile.Construction.Passes.Fup.Check.predOf k = some p ∧
    nbr r.position (Tile.Construction.Passes.Fup.Contact.R root.side p) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk

/-- A genuine FUP-to-FUP source edge propagates the assigned input. Both
the predecessor and vacancy come from earlier Tower data at the caller. -/
theorem input_step {root : Dispatch.Root} (before after : Dispatch.Occurrence)
    (old : InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root before)
    (source : FupSource root after.source)
    (edge : Dispatch.SourceSuccessor before after)
    (fresh : after.position ∉ (AuthSource.dispatch before : AuthSource code hcode hseed).Blk) :
    InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root after := by
  obtain ⟨k, hk, p, tile, hp, blocked⟩ := old
  let e := after.inputFace.opposite
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have de : Tile.Construction.Passes.Fup.Contact.R root.side d = e := Equiv.apply_symm_apply _ _
  have next : nbr before.position e = after.position := by
    rw [← edge.adjacent]
    exact nbr_nbr_opposite _ _
  have notInput : d ≠ p := by
    intro equal
    apply fresh
    rw [← next, ← de, equal]
    exact blocked
  obtain ⟨label, childFace, parentFace⟩ := edge.port
  change before.tile e = some label at parentFace
  rw [tile, Tile.Construction.Passes.Fup.Contact.fupTile_apply] at parentFace
  obtain ⟨x, hx, hlabel⟩ := Option.map_eq_some_iff.mp parentFace
  obtain ⟨c, hc, hname⟩ := Option.map_eq_some_iff.mp hx
  have child : after.tile (Tile.Construction.Passes.Fup.Contact.R root.side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          root.side)
        (Tile.Construction.Passes.Fup.String.labelName root.side c)) := by
    rw [de]
    simp only [e, Direction.opposite_opposite]
    rw [childFace, ← hlabel, ← hname]
  obtain ⟨k', q, hk', hq, ht, hd⟩ := Tile.Construction.Passes.Fup.Contact.fup_partner
    Tile.Construction.Passes.Fup.CheckRun.fupCheck_true root.side k hk p hp d notInput c hc
      root.side after.tile (source_family after source) child
  refine ⟨k', hk', q, ht, hq, ?_⟩
  have input : Tile.Construction.Passes.Fup.Contact.R root.side q = after.inputFace := by
    rw [← hd, de]
    exact Direction.opposite_opposite _
  rw [input, edge.adjacent, edge.position]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
      (AuthSource.dispatch after : AuthSource code hcode hseed)

theorem edge_positive {before after : Dispatch.Occurrence}
    (edge : Dispatch.SourceSuccessor before after) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.tile
        after.tile
      after.inputFace.opposite := by
  obtain ⟨label, child, parent⟩ := edge.port
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond _ _
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  exact ⟨label, parent, by simpa only [Direction.opposite_opposite] using child,
    Nat.one_pos⟩

/-- The only non-FUP predecessor is the actual last CBP phase. Its
checked launch inverse supplies the initial FUP input, without a new
first-row or input-table evaluation. -/
theorem input_cbp_step {root : Dispatch.Root} (before after : Dispatch.Occurrence)
    (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (source : before.source = .cbpReturn root phase exit key)
    (final : phase.val = root.content.n)
    (last : before.index.val+1 = before.source.moves.length)
    (edge : Dispatch.SourceSuccessor before after)
    (stock : after.tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (fresh : after.position ∉ (AuthSource.dispatch before : AuthSource code hcode hseed).Blk) :
    InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root after := by
  have hkey : exit.key = .fup := by
    rw [key]
    have chosen := root.chosen.isLt
    simp only [Dispatch.Root.phaseKey, final]
    split_ifs <;> first | rfl | omega
  have endpoint := Tile.Construction.Dispatch.ReturnRegistration.return_endpoint
    root phase exit key before source last
  have tile : before.tile = Tile.Construction.Passes.Cbp.FupLaunch.launchTile root.side
      (root.phaseParity phase.val) := by
    rw [endpoint.2.1, hkey]
    rfl
  have inputBack : nbr before.position Tile.Checker.TreeStock.zm =
      before.predecessorPosition := by
    rw [endpoint.1, endpoint.2.2]
    have fixed : ∀ j : Fin 4, Tile.Construction.Family.OwnedFrame.turnJ j
        Tile.Checker.TreeStock.zm =
        Tile.Checker.TreeStock.zm := by decide
    rw [← fixed (root.phaseFrame phase.val).turn,
        Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  let e := after.inputFace.opposite
  have next : nbr before.position e = after.position := by
    rw [← edge.adjacent]
    exact nbr_nbr_opposite _ _
  have notInput : e ≠ Tile.Checker.TreeStock.zm := by
    intro same
    apply fresh
    rw [← next, same, inputBack]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch before : AuthSource code hcode hseed)
  have positive := edge_positive edge
  rw [tile] at positive
  rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact root.side
    (root.phaseParity phase.val) after.tile e stock positive with
    input | ⟨k, hk, hp, ht, he⟩
  · exact False.elim (notInput input.1)
  · refine ⟨k, hk, Tile.Checker.TreeStock.zm, ht, hp, ?_⟩
    have direction : Tile.Construction.Passes.Fup.Contact.R root.side Tile.Checker.TreeStock.zm =
        after.inputFace := by
      have he' : e.opposite = Tile.Construction.Passes.Fup.Contact.R root.side
          Tile.Checker.TreeStock.zm := he
      exact he'.symm.trans (Direction.opposite_opposite _)
    rw [direction, edge.adjacent, edge.position]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch after : AuthSource code hcode hseed)

/-- Actual earlier Tower nodes provide the assigned-input invariant.
The recursion descends strictly through raw parents and never assumes a
registration of the birth whose source is currently being constructed. -/
theorem registered_input (T : Tower raw N) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < N),
      history.rank a = k → ∀ (r : Dispatch.Occurrence)
        (registered : (T.1 a ha).source = .dispatch r)
        (root : Dispatch.Root), FupSource root r.source →
        InputBlocked (code := code) (hcode := hcode) (hseed := hseed) root r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha rank r registered root source
    obtain ⟨-, ⟨-, initial, birth⟩, -, -⟩ := T.2 a ha
    cases href : (raw.parent a).atom.ref with
    | seed x =>
      have impossible := initial x href
      rw [registered] at impossible
      exact impossible.elim
    | birth m =>
      obtain ⟨b, hb, hm, edge⟩ := birth m href
      have hbN : history.rank b < N := lt_trans hb ha
      change AuthSourceEdge (.birth (history.rank a)) (T.1 b hbN).source
        (T.1 a ha).source at edge
      rw [registered] at edge
      generalize old : (T.1 b hbN).source = previous at edge
      cases edge with
      | selectDispatch before choice after root' phase column trace oldPiece body last
          word sender job version anchor side parity frame zero columnZero first pending =>
        rw [oldPiece] at source
        cases source
      | dispatch before after successor =>
        have fresh : r.position ∉
            (AuthSource.dispatch before : AuthSource code hcode hseed).Blk := by
          have h := registered_fresh T b a hbN hb
          rw [old] at h
          have node := congrArg Prod.fst (T.1 a ha).node_eq
          rw [registered] at node
          change r.position = (history.placement a).position at node
          rwa [node]
        rcases fup_parent source successor with hbefore | ⟨ph, ex, key, hs, final, last⟩
        · have invariant := ih (history.rank b) (rank ▸ hb) b hbN rfl before old root hbefore
          exact input_step before r invariant source successor fresh
        · have stock := history.placement_mem a
          have node := congrArg Prod.snd (T.1 a ha).node_eq
          rw [registered] at node
          change r.tile = (history.placement a).tile at node
          rw [← node] at stock
          exact input_cbp_step before r ph ex key hs final last successor stock fresh

theorem row_stock (k : Nat) (hk : k < 7884) : Tile.Construction.Passes.Fup.Check.rowTile k ∈
    tileSet := by
  have bound : k < tileRows.length := by rw [tileRows_length]; change k < 7886; omega
  unfold Tile.Construction.Passes.Fup.Check.rowTile
  rw [Tile.Construction.Passes.Fup.Contact.nth_eq tileRows k
      Tile.Construction.Passes.Fup.Check.blank bound]
  change (tileRows[k]).toPhysical ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem bound, rfl⟩)

/-- Same-side full physical contact transports back to the original
numeric reference receiver fibre. No tile is reconstructed from a label. -/
theorem numeric_contact (side : Fin 4) (k k' : Nat) (hk' : k' < 7884)
    (e : Direction 3)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fup.Contact.fupTile side k)
          (Tile.Construction.Passes.Fup.Contact.fupTile side k') e) :
    Tile.Construction.Passes.Fup.Check.rowTile k' ∈ receivers
        (Tile.Construction.Passes.Fup.Check.rowTile k)
      ((Tile.Construction.Passes.Fup.Contact.R side).symm e) := by
  obtain ⟨label, ha, hb⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at ha hb
  obtain ⟨name, hn, hlabel⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨c, hc, hcname⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨name', hn', hlabel'⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨c', hc', hcname'⟩ := Option.map_eq_some_iff.mp hn'
  have names : Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Fup.String.outerFrame side)
      (Tile.Construction.Passes.Fup.String.labelName side c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side c) := by
    rw [hcname', hlabel', hcname, hlabel]
  have same : c' = c := (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side c c' names).2
  subst c'
  rw [Tile.Construction.Passes.Fup.Contact.R_symm_opposite] at hc'
  rw [receivers, hc]
  change Tile.Construction.Passes.Fup.Check.rowTile k' ∈ portFiber
    (((Tile.Construction.Passes.Fup.Contact.R side).symm e).opposite, some c)
  rw [← portIndex_lookup, PortIndex.mem_lookup_iff _ tileSet portIndex_check]
  exact ⟨row_stock k' hk', hc'⟩

theorem fan_label_code (side : Fin 4) (c : Label)
    (label : String)
    (name : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
        side) (Tile.Construction.Passes.Fup.String.labelName side c) = label)
    (fan : label = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fup.String.outerFrame side)
        (Tile.Construction.Passes.Fup.String.fanEven side) ∨
      label = Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          side) (Tile.Construction.Passes.Fup.String.fanOdd side)) :
    c.val = 7884 ∨ c.val = 7885 := by
  rcases fan with even | odd
  · have h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
      side) (Tile.Construction.Passes.Fup.String.labelName side c) =
        Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side (⟨7884, by decide⟩ : Label)) :=
              name.trans even
    exact Or.inl (congrArg Fin.val (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _
        h).2)
  · have h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
      side) (Tile.Construction.Passes.Fup.String.labelName side c) =
        Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side (⟨7885, by decide⟩ : Label)) :=
              name.trans odd
    exact Or.inr (congrArg Fin.val (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _
        h).2)

/-- The original reference step resolves an actual whole-U* contact into
its exact full-tile successor or one of its original blocked cells. -/
theorem checked_contact (side : Fin 4) (k : Nat) (hk : k < 7884)
    (input : Direction 3) (assigned : Tile.Construction.Passes.Fup.Check.predOf k = some input)
    (occupied : Finset (Position 3)) (current next : Position 3 ×
      Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) (out : Direction 3)
    (row : current.2 = Tile.Construction.Passes.Fup.Check.rowTile k)
    (step : LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex occupied
        ⟨current,out,next⟩)
    (ownedNext : next.2 ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fup.Contact.fupTile side k) u e)
    (notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R side input) :
    (e = Tile.Construction.Passes.Fup.Contact.R side out ∧ u = Dispatch.fupTile side next.2) ∨
      nbr current.1 ((Tile.Construction.Passes.Fup.Contact.R side).symm e) ∈ occupied := by
  let d := (Tile.Construction.Passes.Fup.Contact.R side).symm e
  have de : Tile.Construction.Passes.Fup.Contact.R side d = e := Equiv.apply_symm_apply _ _
  have dne : d ≠ input := by intro h; exact notInput (de.symm.trans (congrArg _ h))
  rcases Tile.Construction.Passes.Fup.Contact.fup_positive_contact side k hk u e stock positive with
    ⟨p, hp, contact⟩
  rw [assigned] at hp
  cases hp
  rcases contact with incoming | ⟨k', q, hk', hq, tile, direction⟩ |
    ⟨fanSide, label, fanStock, parentFace, childFace, launch⟩
  · exact False.elim (notInput incoming.1)
  · have hpos := positive
    rw [tile] at hpos
    have receives := numeric_contact side k k' hk' e hpos
    have member : Tile.Construction.Passes.Fup.Check.rowTile k' ∈
        indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2 d := by
      rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue, row]
      exact receives
    by_cases forward : d = out
    · rw [forward, step.2.2.1] at member
      have nextRow := Finset.mem_singleton.mp member
      exact Or.inl ⟨de.symm.trans (congrArg _ forward),
        tile.trans (congrArg (Dispatch.fupTile side) nextRow)⟩
    · rcases step.2.2.2 d forward with blocked | empty
      · exact Or.inr blocked
      · rw [empty] at member
        simpa using member
  · rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at parentFace
    obtain ⟨name, hn, hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    obtain ⟨c, hc, hname⟩ := Option.map_eq_some_iff.mp hn
    have fanCode := fan_label_code side c label (by rw [hname, hlabel]) launch
    apply Or.inr
    exact internal_fan_blocked occupied current next out step ownedNext k hk row
      input assigned d dne c (row.symm ▸ hc) fanCode

/-- Extract one original checked step while retaining where every
occupied cell came from: fixed blockers or the actual earlier prefix. -/
theorem checked_step : ∀ (i : Nat) (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = true →
    (bound : i+1 < route.length) →
    ∃ (past : Finset (Position 3)) (out : Direction 3),
      LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex past
        ⟨decodeEntry (route[i]'(by omega)), out, decodeEntry (route[i+1]'bound)⟩ ∧
      ∀ q ∈ past, q ∈ occupied.map cellPos ∨
        q ∈ ((route.take i).map fun e => cellPos e.cell)
  | 0, occupied, a :: b :: rest, checked, bound => by
      have sound := rawRouteCheck_sound Tile.Construction.Passes.Fup.FanJForm.refFup
        Tile.Construction.Passes.Fup.FanJForm.refFup_glue _ _ checked
      obtain ⟨⟨out, step⟩, tail⟩ := sound
      refine ⟨_, out, step, ?_⟩
      intro q member
      exact Or.inl (List.mem_toFinset.mp member)
  | i+1, occupied, a :: b :: rest, checked, bound => by
      have tail := Tile.Construction.Passes.Fup.Links.check_tail checked
      obtain ⟨past, out, step, origin⟩ := checked_step i (a.cell :: occupied) (b :: rest)
        tail (by simp only [List.length_cons] at bound ⊢; omega)
      refine ⟨past, out, step, ?_⟩
      intro q member
      rcases origin q member with base | earlier
      · rcases List.mem_cons.mp base with equal | base
        · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
        · exact Or.inl base
      · exact Or.inr (List.mem_cons_of_mem _ earlier)
  | _, occupied, [], checked, bound => by simp at bound
  | _, occupied, [a], checked, bound => by
                                          simp only [List.length_cons, List.length_nil]
                                              at bound; omega

/-- The original entry of any already registered FUP piece occurs no
later than its current atom. Only earlier raw parents are traversed. -/
theorem piece_zero (T : Tower raw N) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < N),
      history.rank a = k → ∀ (r : Dispatch.Occurrence),
      (T.1 a ha).source = .dispatch r →
      ∀ root, FupSource root r.source →
      ∃ (b : history.NonseedOccurrence) (hb : history.rank b < N)
        (w : Dispatch.Occurrence), history.rank b ≤ history.rank a ∧
        (T.1 b hb).source = .dispatch w ∧ w.source = r.source ∧ w.index.val = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha rank r registered root source
    by_cases zero : r.index.val = 0
    · exact ⟨a, ha, r, le_rfl, registered, rfl, zero⟩
    obtain ⟨-, ⟨-, initial, birth⟩, -, -⟩ := T.2 a ha
    cases href : (raw.parent a).atom.ref with
    | seed x =>
      have impossible := initial x href
      rw [registered] at impossible
      exact impossible.elim
    | birth m =>
      obtain ⟨b, hb, hm, edge⟩ := birth m href
      have hbN := lt_trans hb ha
      change AuthSourceEdge (.birth (history.rank a)) (T.1 b hbN).source (T.1 a ha).source at edge
      rw [registered] at edge
      generalize old : (T.1 b hbN).source = previous at edge
      cases edge with
      | selectDispatch before choice after root' phase column trace oldPiece body last
          word sender job version anchor side parity frame first columnZero indexZero pending =>
        rw [oldPiece] at source
        cases source
      | dispatch before after successor =>
        rcases successor.graph with ⟨same, index, choice⟩ | ⟨index, refine, choice⟩ |
          ⟨join, last, first, choice⟩ | ⟨branch⟩
        · obtain ⟨c, hc, w, hle, hw, hs, hz⟩ :=
            ih (history.rank b) (rank ▸ hb) b hbN rfl before old root (same ▸ source)
          exact ⟨c, hc, w, le_trans hle (Nat.le_of_lt hb), hw, hs.trans same, hz⟩
        · unfold Dispatch.PendingRefinement at refine
          split at refine
          next oldRoot ph col tr newRoot ph' col' tr' oldSource childSource =>
            rw [childSource] at source
            cases source
          · exact refine.elim
        · exact False.elim (zero first)
        · unfold Dispatch.FanBranch at branch
          split at branch
          next oldRoot live newRoot live' bay oldSource childSource =>
            rw [childSource] at source
            cases source
          · exact branch.elim

/-- The source's entry-parent cell is in the genuine strict past even
when the current index is interior to that piece. -/
theorem producer_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (source : FupSource root r.source) :
    r.frame.place r.source.producer ≠ (history.placement c).position := by
  obtain ⟨b, hb, w, hle, hw, hs, hz⟩ := piece_zero T _ a ha rfl r registered root source
  have fresh := registered_fresh T b c hb (lt_of_le_of_lt hle earlier)
  rw [hw] at fresh
  intro position
  apply fresh
  have parent : w.predecessorPosition = r.frame.place r.source.producer := by
    unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
    rw [dif_pos hz]
    change w.source.frame.place w.source.producer = r.source.frame.place r.source.producer
    rw [hs]
  rw [← position, ← parent]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
      (AuthSource.dispatch w : AuthSource code hcode hseed)

inductive ReturnSource (root : Dispatch.Root) (pass : Fin 9) : Dispatch.SourcePiece → Prop where
  | pre : ReturnSource root pass (.fupPrefix root pass)
  | segment (s : Fin (root.fupWord pass).bits.length) :
      ReturnSource root pass (.fupSegment root pass s)
  | head : ReturnSource root pass (.fupHead root pass)

theorem ReturnSource.fup {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) : FupSource root s := by
  cases source
  · exact .pre _
  · exact .segment _ _
  · exact .head _

/-- Every actual return piece has its already registered reset prefix.
The prefix itself may be the current node; all traversal is toward earlier
raw parents and does not require completion of the current piece. -/
theorem prefix_ancestor (T : Tower raw N) (a : history.NonseedOccurrence)
    (ha : history.rank a < N) (r : Dispatch.Occurrence)
    (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b < N)
      (w : Dispatch.Occurrence), history.rank b ≤ history.rank a ∧
      (T.1 b hb).source = .dispatch w ∧ w.source = .fupPrefix root pass := by
  have positive := Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_length_pos root pass
  let zero : Fin (root.fupWord pass).bits.length := ⟨0, positive⟩
  generalize piece : r.source = original at source
  cases source with
  | pre => exact ⟨a, ha, r, le_rfl, registered, piece⟩
  | segment s =>
      by_cases first : s.val = 0
      · obtain ⟨b, hb, w, earlier, hw, hs, last⟩ :=
          Tile.Construction.Passes.Fup.FanReadCover.fupZeroSegment_completed_prefix T _ a ha rfl r
              registered
            root pass s first piece
        exact ⟨b, hb, w, earlier.le, hw, hs⟩
      · obtain ⟨b, hb, w, earlier, hw, hs, last⟩ :=
          Tile.Construction.Passes.Fup.FanExitCapCover.fupSegment_earlier_segment T _ a ha rfl r
              registered
            root pass s zero piece (by change 0 < s.val; omega)
        obtain ⟨c, hc, v, earlier', hv, hvsource, last'⟩ :=
          Tile.Construction.Passes.Fup.FanReadCover.fupZeroSegment_completed_prefix T _ b hb rfl w
              hw
            root pass zero rfl hs
        exact ⟨c, hc, v, (lt_trans earlier' earlier).le, hv, hvsource⟩
  | head =>
      obtain ⟨b, hb, w, earlier, hw, hs, last⟩ :=
        Tile.Construction.Passes.Fup.FanExitCapCover.fupHead_completed_segment T a ha r registered
          root pass piece zero
      obtain ⟨c, hc, v, earlier', hv, hvsource, last'⟩ :=
        Tile.Construction.Passes.Fup.FanReadCover.fupZeroSegment_completed_prefix T _ b hb rfl w hw
          root pass zero rfl hs
      exact ⟨c, hc, v, (lt_trans earlier' earlier).le, hv, hvsource⟩

/-- All forward stations of this actual return pass are already completed
strictly before the current atom, including its own reset prefix. -/
theorem completed_station (T : Tower raw N) (a : history.NonseedOccurrence)
    (ha : history.rank a < N) (r : Dispatch.Occurrence)
    (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source)
    (target : Fin (root.fupWord pass).bits.length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b < N)
      (w : Dispatch.Occurrence), history.rank b < history.rank a ∧
      (T.1 b hb).source = .dispatch w ∧ w.source = .fupStation root pass target ∧
      w.index.val+1 = w.source.moves.length := by
  obtain ⟨p, hp, reset, resetRank, resetReg, resetSource⟩ :=
    prefix_ancestor T a ha r registered root pass source
  obtain ⟨b, hb, station, column, earlier, stationReg, stationSource, last, lastColumn⟩ :=
    Tile.Construction.Passes.Fup.FanReadCover.fupPrefix_last_station T _ p hp rfl reset resetReg
        root pass resetSource
  have stationRank := lt_of_lt_of_le earlier resetRank
  by_cases equal : target.val = column.val
  · have same : target = column := Fin.ext equal
    subst target
    exact ⟨b, hb, station, stationRank, stationReg, stationSource, last⟩
  · obtain ⟨c, hc, w, beforeStation, hw, hs, last'⟩ :=
      Tile.Construction.Passes.Fup.FanReadCover.fupStation_earlier_column T _ b hb rfl station
          stationReg
        root pass column target stationSource (by have bound := target.isLt; omega)
    exact ⟨c, hc, w, lt_trans beforeStation stationRank, hw, hs, last'⟩

/-- Every cell of an actual completed station has an original earlier
writer and therefore cannot be the current birth cell. -/
theorem station_cell_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source)
    (column : Fin (root.fupWord pass).bits.length) (q : Position 3)
    (listed : q ∈ (Dispatch.SourcePiece.fupStation root pass column).moves.map
      (fun m => (root.fupFrame pass).place m.1)) :
    q ≠ (history.placement c).position := by
  obtain ⟨b, hb, station, hbRank, stationReg, stationSource, last⟩ :=
    completed_station T a ha r registered root pass source column
  have stationListed : q ∈ station.source.moves.map (fun m => station.frame.place m.1) := by
    simpa only [Dispatch.Occurrence.frame, stationSource, Dispatch.SourcePiece.frame] using listed
  obtain ⟨d, hd, writer, hle, writerReg, writerSource, writerPosition⟩ :=
    Tile.Construction.Passes.Fup.FanReadCover.completed_fupStation_writer T b hb station stationReg
        root pass
      column stationSource last q stationListed
  intro equal
  apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c d
    (lt_of_le_of_lt hle (lt_trans hbRank earlier))
  have node := congrArg Prod.fst (T.1 d hd).node_eq
  rw [writerReg] at node
  exact node.symm.trans (writerPosition.trans equal)

theorem ReturnSource.frame_eq {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) : s.frame = root.fupFrame pass := by
  cases source <;> rfl

theorem moves_cell (side : Fin 4) (frame : NativeFrame) (offset : Position 3)
    (entries : List Entry) (q : Cell) (member : ∃ e ∈ entries, e.cell = q) :
    frame.place (Position.translate offset (cellPos q)) ∈
      (Dispatch.fupMoves side offset entries).map (fun m => frame.place m.1) := by
  obtain ⟨e, he, eq⟩ := member
  simp only [Dispatch.fupMoves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨e, he, ?_⟩
  change frame.place (Position.translate offset (cellPos e.cell)) = _
  rw [eq]

theorem station_guide_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source)
    (column : Fin (root.fupWord pass).bits.length) :
    (root.fupFrame pass).place
      (Position.translate (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver
          (root.fupParity pass))
        (root.fupWord pass).bits.length column.val) (Tile.Checker.TreeStock.pos 31 8 6)) ≠
        (history.placement c).position := by
  apply station_cell_not_birth T c a ha earlier r registered root pass source column
  change _ ∈ (Dispatch.fupMoves root.side _ _).map _
  exact moves_cell root.side (root.fupFrame pass) _ _ ((31 : Int),8,6)
    (Tile.Construction.Passes.Fup.PassTables.station_guide pass (root.fupParity pass)
      ((root.fupWord pass).bits[column.val]'column.isLt))

/-- The left stop is part of the unchanged original current-pass strip. -/
theorem stop_mem_Blk (root : Dispatch.Root) (pass : Fin 9) (r : Dispatch.Occurrence)
    (source : ReturnSource root pass r.source) :
    (root.fupFrame pass).place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.dispatch r : AuthSource code hcode hseed) =
      some (.dispatch root (.fup pass)) := by
    generalize hs : r.source = s at source
    cases source <;> simp only [stage] <;> rw [hs] <;> rfl
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.dispatch root (.fup pass))).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop, (root.fupFrame pass).place
      (Tile.Checker.TreeStock.pos (-1) 8 4)⟩, ?_, rfl⟩
  simp [strip]

theorem prefix_blocker_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : r.source = .fupPrefix root pass)
    (q : Cell) (member : q ∈ [((31 : Int),1,0),((31 : Int),8,6)]) :
    (root.fupFrame pass).place (Position.translate
      (columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1))
      (cellPos q)) ≠ (history.placement c).position := by
  have hsource : ReturnSource root pass r.source := source ▸
      Tile.Construction.Passes.Fup.Registration.ReturnSource.pre
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have h := producer_not_birth T c a ha earlier r registered root hsource.fup
    simpa only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame,
      Dispatch.SourcePiece.producer, cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Checker.TreeStock.pos] using h
  · have positive := Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_length_pos root pass
    let last : Fin (root.fupWord pass).bits.length := ⟨(root.fupWord pass).bits.length-1,by omega⟩
    have h := station_guide_not_birth T c a ha earlier r registered root pass hsource last
    rw [Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity pass) last.isLt] at h
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (show (root.fupWord pass).bits.length-1 <
      (root.fupWord pass).bits.length by omega)]
    exact h

theorem segment_blocker_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupSegment root pass s)
    (q : Cell) (member : q ∈ [((31 : Int),8,5),
      if s.val+1 = (root.fupWord pass).bits.length then ((-1 : Int),8,4) else ((-1 : Int),8,6)]) :
    (root.fupFrame pass).place (Position.translate
      ((Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
        ((root.fupWord pass).bits.length-1-s.val)) (cellPos q)) ≠
          (history.placement c).position := by
  have hsource : ReturnSource root pass r.source := source ▸
      Tile.Construction.Passes.Fup.Registration.ReturnSource.segment s
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have h := producer_not_birth T c a ha earlier r registered root hsource.fup
    simpa only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame,
      Dispatch.SourcePiece.producer, cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Checker.TreeStock.pos] using h
  · by_cases final : s.val+1 = (root.fupWord pass).bits.length
    · rw [if_pos final, Tile.Construction.Passes.Fup.Links.routeOrigin]
      have zero : (root.fupWord pass).bits.length-1-s.val = 0 := by omega
      rw [zero]
      have h := registered_fresh T a c ha earlier
      rw [registered] at h
      have hz : Position.translate (Tile.Checker.TreeStock.pos (32 * (0 : Int)) 0 0)
          (cellPos ((-1 : Int),8,4)) = Tile.Checker.TreeStock.pos (-1) 8 4 := by
              funext axis; fin_cases axis <;> rfl
      simp only [Nat.cast_zero]
      rw [hz]
      intro same
      exact h (same ▸ stop_mem_Blk root pass r hsource)
    · rw [if_neg final, Tile.Construction.Passes.Fup.Links.routeOrigin]
      let column : Fin (root.fupWord pass).bits.length :=
        ⟨(root.fupWord pass).bits.length-2-s.val, by have bound := s.isLt; omega⟩
      have h := station_guide_not_birth T c a ha earlier r registered root pass hsource column
      rw [Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity pass) column.isLt]
          at h
      have point : Position.translate
          (Tile.Checker.TreeStock.pos (32 * ((root.fupWord pass).bits.length-1-s.val : Nat)) 0 0)
          (cellPos ((-1 : Int),8,6)) =
          Position.translate (Tile.Checker.TreeStock.pos (32 * (column.val : Int)) 0 0)
              (Tile.Checker.TreeStock.pos 31 8 6) := by
        have bound := s.isLt
        have index : (root.fupWord pass).bits.length-1-s.val = column.val+1 := by
            dsimp [column]; omega
        rw [index]
        funext axis
        fin_cases axis <;> simp [Position.translate, cellPos, Tile.Checker.TreeStock.pos,
          Tile.Construction.Passes.Fup.PieceGenerated.pos, Nat.cast_add, Nat.cast_one] <;> ring
      rwa [point]

/-! The following four projections merely expose the original return
constructors to their already checked numeric-route API. -/
def returnEntries : Dispatch.SourcePiece → List Entry
  | .fupPrefix root pass => Tile.Construction.Passes.Fup.RouteTables.prefixTable pass
                              (root.fupParity pass)
  | .fupSegment root pass s => Tile.Construction.Passes.Fup.RouteTables.segTable pass
      (root.fupParity pass) (decide (s.val = 0))
  | .fupHead root pass => Tile.Construction.Passes.Fup.RouteTables.headTable pass
                              (root.fupParity pass)
  | _ => []

def returnOffset : Dispatch.SourcePiece → Position 3
  | .fupPrefix root pass => columnOrigin (root.fupWord pass).bits.length
      ((root.fupWord pass).bits.length-1)
  | .fupSegment root pass s => (Tile.Construction.Passes.Fup.Route.routeDriver pass
                                  (root.fupParity pass)).origin
      ((root.fupWord pass).bits.length-1-s.val)
  | _ => 0

def returnBlockers : Dispatch.SourcePiece → List Cell
  | .fupPrefix .. => [((31 : Int),1,0),((31 : Int),8,6)]
  | .fupSegment root pass s => [((31 : Int),8,5),
      if s.val+1 = (root.fupWord pass).bits.length then ((-1 : Int),8,4) else ((-1 : Int),8,6)]
  | .fupHead .. => [((-1 : Int),8,5)]
  | _ => []

def returnExit : Dispatch.SourcePiece → List Entry
  | .fupPrefix root pass => [Tile.Construction.Passes.Fup.RouteTables.prefixExit pass
      (root.fupParity pass)]
  | .fupSegment root pass s => [Tile.Construction.Passes.Fup.RouteTables.segExit pass
      (root.fupParity pass)
      (decide (s.val+1 = (root.fupWord pass).bits.length))]
  | _ => []

theorem return_moves {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) :
    s.moves = Dispatch.fupMoves root.side (returnOffset s) (returnEntries s) := by
  cases source <;> rfl

theorem return_check {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) :
    rawRouteCheck (returnBlockers s) (returnEntries s ++ returnExit s) = true := by
  cases source with
  | pre => exact Tile.Construction.Passes.Fup.Route.prefix_check pass (root.fupParity pass)
  | segment s =>
      simpa only [returnBlockers,returnEntries,returnExit,decide_eq_true_eq]
        using Tile.Construction.Passes.Fup.Route.seg_check pass (root.fupParity pass)
            (decide (s.val = 0))
          (decide (s.val+1 = (root.fupWord pass).bits.length))
  | head =>
      simpa only [returnBlockers,returnEntries,returnExit,List.append_nil,
        Tile.Construction.Passes.Fup.RouteTables.headBody_append] using
          Tile.Construction.Passes.Fup.Route.head_check pass (root.fupParity pass)

theorem return_owned {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) :
    ∀ e ∈ returnEntries s, inventoryTileAt e.row ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  cases source with
  | pre => exact Tile.Construction.Passes.Fup.PieceOwned.prefix_owned pass (root.fupParity pass)
  | segment s => exact Tile.Construction.Passes.Fup.PieceOwned.segment_owned pass
                  (root.fupParity pass) (decide (s.val = 0))
  | head => exact Tile.Construction.Passes.Fup.PieceOwned.head_owned pass (root.fupParity pass)

theorem return_blockers_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source)
    (q : Cell) (member : q ∈ returnBlockers r.source) :
    (root.fupFrame pass).place (Position.translate (returnOffset r.source) (cellPos q)) ≠
      (history.placement c).position := by
  generalize piece : r.source = s at source
  cases source with
  | pre =>
      rw [piece] at member
      exact prefix_blocker_not_birth T c a ha earlier r registered root pass piece q member
  | segment s =>
      rw [piece] at member
      exact segment_blocker_not_birth T c a ha earlier r registered root pass s piece q member
  | head =>
      rw [piece] at member
      have point : q = ((-1 : Int),8,5) := List.mem_singleton.mp member
      subst q
      have hfup : FupSource root r.source := piece ▸ FupSource.head pass
      have h := producer_not_birth T c a ha earlier r registered root hfup
      simpa only [Dispatch.Occurrence.frame, piece, Dispatch.SourcePiece.frame,
        Dispatch.SourcePiece.producer, returnOffset, cellPos, Position.translate,
        Tile.Construction.Passes.Fup.PieceGenerated.pos, Tile.Checker.TreeStock.pos,
        Pi.zero_apply, zero_add] using h

theorem return_length {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) : s.moves.length = (returnEntries s).length := by
  rw [return_moves source]
  simp only [Dispatch.fupMoves,List.length_map]

theorem return_get {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) (i : Nat) (bound : i < s.moves.length) :
    s.moves[i]'bound =
      (Position.translate (returnOffset s)
        (decodeEntry ((returnEntries s)[i]'(by rwa [← return_length source]))).1,
        Dispatch.fupTile root.side
          (decodeEntry ((returnEntries s)[i]'(by rwa [← return_length source]))).2) := by
  simp only [return_moves source,Dispatch.fupMoves,List.getElem_map]

theorem render_injective (side : Fin 4) : Function.Injective (Dispatch.fupTile side) := by
  intro a b equal
  exact GlueLift.liftTile_injective (Tile.Construction.Passes.Fup.String.labelName side)
      (Tile.Construction.Passes.Fup.String.labelName_injective side)
    (Tile.Construction.Frames.Frozen.tile_injective (Tile.Construction.Passes.Fup.String.outerFrame
        side) equal)

theorem return_direction {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) (d : Direction 3) :
    s.frame.direction d = Tile.Construction.Passes.Fup.Contact.R root.side d := by
  rw [source.frame_eq]
  change Tile.Construction.Family.OwnedFrame.turnJ root.frame.turn d = _
  rw [root.frame_eq, Tile.Construction.Passes.Fup.Contact.cbpFrame_eq]

theorem translate_nbr (offset x : Position 3) (d : Direction 3) :
    nbr (Position.translate offset x) d = Position.translate offset (nbr x d) := by
  funext axis
  simp only [nbr,Position.translate_apply]
  abel

theorem return_choice {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) (i : Nat) : s.choiceReached i = false := by
  cases source <;> rfl

theorem return_prior {root : Dispatch.Root} {pass : Fin 9} {s : Dispatch.SourcePiece}
    (source : ReturnSource root pass s) (frame : NativeFrame) (i : Nat) :
    (s.moves.take i).map (fun m => frame.place m.1) =
      ((returnEntries s).take i).map
        (fun e => frame.place (Position.translate (returnOffset s) (cellPos e.cell))) := by
  rw [return_moves source]
  simp only [Dispatch.fupMoves,← List.map_take,List.map_map,Function.comp_def]
  rfl

/-- The physical next birth after any nonterminal original FUP prefix,
segment or head atom is its exact next source node. Original word,
frame, row, reference and retained binding are unchanged. -/
theorem raw_fup_return_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnSource root pass r.source)
    (nonterminal : r.index.val+1 < r.source.moves.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧
      after.source = r.source ∧ after.index.val = r.index.val+1 ∧
      after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  obtain ⟨k, hk, input, oldTile, assigned, inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root source.fup
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position,equal]
    exact inputBlocked
  let entries := returnEntries r.source
  let suffix := returnExit r.source
  let offset := returnOffset r.source
  have indexBound : r.index.val < entries.length := by
    simpa only [entries,← return_length source] using r.index.isLt
  have nextBound : r.index.val+1 < entries.length := by
    simpa only [entries,← return_length source] using nonterminal
  have fullBound : r.index.val+1 < (entries ++ suffix).length := by
    simp only [List.length_append]
    omega
  obtain ⟨past, out, step, origin⟩ := checked_step (code := code) r.index.val
      (returnBlockers r.source)
    (entries ++ suffix) (return_check source) fullBound
  rw [List.getElem_append_left indexBound, List.getElem_append_left nextBound] at step
  have move := return_get source r.index.val r.index.isLt
  have tile : r.tile = Dispatch.fupTile root.side (decodeEntry entries[r.index.val]).2 :=
    congrArg Prod.snd move
  have row : (decodeEntry entries[r.index.val]).2 = Tile.Construction.Passes.Fup.Check.rowTile k :=
    render_injective root.side (tile.symm.trans oldTile)
  have ownedNext : (decodeEntry entries[r.index.val+1]).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock :=
    return_owned source _ (List.getElem_mem nextBound)
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := checked_contact root.side k hk input assigned past
    (decodeEntry entries[r.index.val]) (decodeEntry entries[r.index.val+1]) out row step ownedNext
      (history.placement c).tile e stock nativePositive notInput
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e := by
    exact (return_direction source d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate offset (nbr (decodeEntry entries[r.index.val]).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate offset (decodeEntry entries[r.index.val]).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position,oldPosition,← direction]
    change nbr (r.frame.place (Position.translate offset (decodeEntry entries[r.index.val]).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translate_nbr]
  rcases classification with ⟨forward, exactTile⟩ | blocked
  · have afterNone : r.choice = none := by
      have h := r.choice_eq.trans (return_choice source r.index.val)
      cases choice : r.choice with
      | none => rfl
      | some ref => rw [choice] at h; cases h
    let after : Dispatch.Occurrence :=
      ⟨.birth (history.rank c),r.ref,r.source,⟨r.index.val+1,nonterminal⟩,none,
        by simpa only [Option.isSome_none] using (return_choice source (r.index.val+1)).symm⟩
    have afterMove := return_get source (r.index.val+1) nonterminal
    have childPosition : (history.placement c).position = after.position := by
      rw [placed]
      have eq : d = out := by
        dsimp [d]
        rw [forward]
        exact Equiv.symm_apply_apply _ _
      rw [eq,step.1]
      exact (congrArg (fun m : StringMove => r.frame.place m.1) afterMove).symm
    have childTile : (history.placement c).tile = after.tile :=
      exactTile.trans (congrArg Prod.snd afterMove).symm
    have predecessor : after.predecessorLocal = r.localMove.1 := by
      change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl
    have incoming : after.inputFace = e.opposite := by
      have reverse : nbr (Position.translate offset (decodeEntry entries[r.index.val+1]).1)
          out.opposite = Position.translate offset (decodeEntry entries[r.index.val]).1 := by
        rw [translate_nbr,← step.1]
        rw [nbr_nbr_opposite]
      have oldLocal : r.localMove = _ := move
      have nextLocal : after.localMove = _ := afterMove
      change r.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
      rw [predecessor,oldLocal,nextLocal,
        Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
      exact (return_direction source out.opposite).trans
        ((Tile.Construction.Passes.Fup.Contact.R_opposite root.side out).trans
            (congrArg Direction.opposite forward.symm))
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,?_,?_,?_⟩
      · unfold Dispatch.ChoiceStep
        rw [afterNone]
        exact Or.inl rfl
      · change r.frame.place r.localMove.1 = r.frame.place after.predecessorLocal
        rw [predecessor]
      · rw [incoming,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,hparent,hchild⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
          _ positive
        refine ⟨label,?_,?_⟩
        · rw [incoming,← childTile]
          exact hchild
        · rw [incoming,Direction.opposite_opposite]
          exact hparent
    exact ⟨after,successor,rfl,rfl,rfl,rfl,rfl,Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q,member,point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply return_blockers_not_birth T c a haN ha r reg root pass source q member
      rw [← source.frame_eq, point]
      exact placed.symm
    · rw [List.take_append_of_le_length (Nat.le_of_lt indexBound)] at prior
      have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨entry,member,point⟩ := List.mem_map.mp prior
        change _ ∈ (r.source.moves.take r.index.val).map (fun m => r.frame.place m.1)
        rw [return_prior source]
        refine List.mem_map.mpr ⟨entry,member,?_⟩
        change r.frame.place (Position.translate offset (cellPos entry.cell)) = _
        rw [point]
      exact False.elim (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))

/-- Original raw registration for the nonterminal prefix/segment/head
parent domain. Station reader cases and terminal FAN stay separate. -/
theorem raw_fup_return_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (source : r.source = .fupPrefix root pass ∨
      (∃ s : Fin (root.fupWord pass).bits.length, r.source = .fupSegment root pass s) ∨
      r.source = .fupHead root pass)
    (nonterminal : r.index.val+1 < r.source.moves.length) :
    Admitted raw c (prevOf T c hc) := by
  have actualSource : ReturnSource root pass r.source := by
    rcases source with first | ⟨segment, middle⟩ | last
    · exact first ▸ Tile.Construction.Passes.Fup.Registration.ReturnSource.pre
    · exact middle ▸ Tile.Construction.Passes.Fup.Registration.ReturnSource.segment segment
    · exact last ▸ Tile.Construction.Passes.Fup.Registration.ReturnSource.head
  obtain ⟨after,successor,href,hparent,hsource,hindex,hnone,node⟩ :=
    raw_fup_return_node T c hc a ha parent r registered root pass actualSource nonterminal
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
    (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.dispatch r after successor
  · intro d hd
    cases hd
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

/-- The terminal return joins use the original appended exit, with the
next piece's complete first row and its actual source producer. -/
inductive ReturnJoinSource (root : Dispatch.Root) (pass : Fin 9) : Dispatch.SourcePiece → Prop
  | pre : ReturnJoinSource root pass (.fupPrefix root pass)
  | segment (s : Fin (root.fupWord pass).bits.length) :
      ReturnJoinSource root pass (.fupSegment root pass s)

theorem ReturnJoinSource.returnSource {root : Dispatch.Root} {pass : Fin 9}
    {s : Dispatch.SourcePiece} (h : ReturnJoinSource root pass s) : ReturnSource root pass s := by
  cases h with
  | pre => exact Tile.Construction.Passes.Fup.Registration.ReturnSource.pre
  | segment s => exact Tile.Construction.Passes.Fup.Registration.ReturnSource.segment s

private theorem entry_last_cell (entries : List Entry) (q : Cell)
    (h : entries.getLast?.map Entry.cell = some q) (i : Nat)
    (hi : i+1 = entries.length) : (entries[i]'(by omega)).cell = q := by
  rw [List.getLast?_eq_getElem?, show entries.length-1 = i by omega,
    List.getElem?_eq_getElem (by omega)] at h
  exact Option.some.inj h

private theorem first_of_head {α : Type*} (entries : List α) (entry : α)
    (head : entries.head? = some entry) : ∃ bound : 0 < entries.length,
      entries.get ⟨0,bound⟩ = entry := by
  cases entries with
  | nil => cases head
  | cons first rest => exact ⟨Nat.succ_pos _,Option.some.inj head⟩

private theorem rendered_head (side : Fin 4) (offset : Position 3)
    (entries : List Entry) (entry : Entry) (h : entries.head? = some entry) :
    (Dispatch.fupMoves side offset entries).head? = some
      (Position.translate offset (decodeEntry entry).1,Dispatch.fupTile side
          (decodeEntry entry).2) := by
  cases entries with
  | nil => cases h
  | cons first rest =>
      have same := Option.some.inj h
      subst first
      rfl

/-- The east flag of FUP segment `s`: the first segment (`s = 0`) is the east one. -/
private abbrev eastSegment (s : Nat) : Bool := decide (s = 0)

private theorem return_join_target {root : Dispatch.Root} {pass : Fin 9}
    {s : Dispatch.SourcePiece} (source : ReturnJoinSource root pass s)
    (i : Nat) (last : i+1 = s.moves.length) :
    ∃ (next : Dispatch.SourcePiece) (entry : Entry),
      ReturnSource root pass next ∧ Dispatch.PieceJoin s next ∧
      next.frame = s.frame ∧ returnExit s = [entry] ∧
      next.moves.head? = some
        (Position.translate (returnOffset s) (decodeEntry entry).1,
          Dispatch.fupTile root.side (decodeEntry entry).2) ∧
      next.producer = (s.moves[i]'(by omega)).1 := by
  have old := source.returnSource
  have oldLast : i+1 = (returnEntries s).length := by rwa [← return_length old]
  cases source with
  | pre =>
      have positive := Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_length_pos root pass
      let next : Fin (root.fupWord pass).bits.length := ⟨0,positive⟩
      refine ⟨.fupSegment root pass next,Tile.Construction.Passes.Fup.RouteTables.prefixExit pass
        (root.fupParity pass),Tile.Construction.Passes.Fup.Registration.ReturnSource.segment next,
        Dispatch.PieceJoin.fupFirstSegment root pass next rfl,rfl,rfl,?_,?_⟩
      · have head := rendered_head root.side
          ((Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
            ((root.fupWord pass).bits.length-1-next.val)) _ _
          (Tile.Construction.Passes.Fup.RouteTables.segTable_head pass (root.fupParity pass) true)
        simpa only [Dispatch.SourcePiece.moves,returnOffset,next,Fin.val_mk,
          Nat.sub_zero,decide_true,Tile.Construction.Passes.Fup.RouteTables.prefixExit,
          Tile.Construction.Passes.Fup.Links.routeOrigin,
              Tile.Construction.Passes.Fup.Links.columnOrigin_eq
            (L := (root.fupWord pass).bits.length)
            (c := (root.fupWord pass).bits.length-1) (by omega)] using head
      · have cell := entry_last_cell (code := code) _ _
          (Tile.Construction.Passes.Fup.RouteTables.prefixTable_last pass (root.fupParity pass)) i
              oldLast
        rw [return_get old i (by omega)]
        change Position.translate _ (Tile.Checker.TreeStock.pos 31 8 5) =
          Position.translate _ (decodeEntry _).1
        change Position.translate _ (Tile.Checker.TreeStock.pos 31 8 5) =
          Position.translate _ (cellPos _)
        simp only [returnEntries]
        rw [cell]
        simp only [returnOffset,next,Fin.val_mk,Nat.sub_zero,
          Tile.Construction.Passes.Fup.Links.routeOrigin,
              Tile.Construction.Passes.Fup.Links.columnOrigin_eq
            (L := (root.fupWord pass).bits.length)
            (c := (root.fupWord pass).bits.length-1) (by omega)]
        rfl
  | segment segment =>
      have cell := entry_last_cell (code := code) _ _
        (Tile.Construction.Passes.Fup.RouteTables.segTable_fork pass (root.fupParity pass)
          (eastSegment segment.val)) i oldLast
      by_cases final : segment.val+1 = (root.fupWord pass).bits.length
      · refine ⟨.fupHead root pass,Tile.Construction.Passes.Fup.RouteTables.segExit pass
          (root.fupParity pass) true,Tile.Construction.Passes.Fup.Registration.ReturnSource.head,
          Dispatch.PieceJoin.fupHead root pass segment final,rfl,?_,?_,?_⟩
        · simp only [returnExit,final,decide_true]
        · have head := rendered_head root.side 0 _ _
            (Tile.Construction.Passes.Fup.RouteTables.headTable_head pass (root.fupParity pass))
          have index : (root.fupWord pass).bits.length-1-segment.val = 0 := by omega
          simpa only [Dispatch.SourcePiece.moves,returnOffset,
              Tile.Construction.Passes.Fup.RouteTables.segExit,
            if_true,Tile.Construction.Passes.Fup.Links.routeOrigin,index,Nat.cast_zero,mul_zero,
            Tile.Construction.Passes.Fup.Links.pos_zero] using head
        · rw [return_get old i (by omega)]
          change Tile.Checker.TreeStock.pos (-1) 8 5 =
            Position.translate _ (cellPos _)
          simp only [returnEntries]
          rw [cell]
          have index : (root.fupWord pass).bits.length-1-segment.val = 0 := by omega
          simp only [returnOffset,Tile.Construction.Passes.Fup.Links.routeOrigin,index,
              Nat.cast_zero,mul_zero]
          funext axis
          fin_cases axis <;> rfl
      · have bound := segment.isLt
        let next : Fin (root.fupWord pass).bits.length := ⟨segment.val+1,by omega⟩
        have index : (root.fupWord pass).bits.length-1-segment.val =
            ((root.fupWord pass).bits.length-1-next.val)+1 := by dsimp [next]; omega
        have shift (y z : Int) :
            Position.translate ((Tile.Construction.Passes.Fup.Route.routeDriver pass
                (root.fupParity pass)).origin
              ((root.fupWord pass).bits.length-1-next.val)) (Tile.Checker.TreeStock.pos 31 y z) =
            Position.translate ((Tile.Construction.Passes.Fup.Route.routeDriver pass
                (root.fupParity pass)).origin
              ((root.fupWord pass).bits.length-1-segment.val)) (Tile.Checker.TreeStock.pos (-1) y
                  z) := by
          rw [Tile.Construction.Passes.Fup.Links.routeOrigin,
              Tile.Construction.Passes.Fup.Links.routeOrigin,index]
          funext axis
          fin_cases axis <;> simp [Position.translate,Tile.Checker.TreeStock.pos,
                              Nat.cast_add] <;> ring
        refine ⟨.fupSegment root pass next,Tile.Construction.Passes.Fup.RouteTables.segExit pass
          (root.fupParity pass) false,Tile.Construction.Passes.Fup.Registration.ReturnSource.segment
              next,
          Dispatch.PieceJoin.fupSegment root pass segment next rfl,rfl,?_,?_,?_⟩
        · simp only [returnExit,final,decide_false]
        · have head := rendered_head root.side
            ((Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
              ((root.fupWord pass).bits.length-1-next.val)) _ _
            (Tile.Construction.Passes.Fup.RouteTables.segTable_head pass (root.fupParity pass)
                false)
          have east : ¬ (next.val = 0) := by simp [next]
          change (Dispatch.fupMoves root.side _
            (Tile.Construction.Passes.Fup.RouteTables.segTable pass (root.fupParity pass)
              (eastSegment next.val))).head? = _
          rw [eastSegment, decide_eq_false east, head]
          apply congrArg some
          apply Prod.ext
          · exact shift 8 4
          · rfl
        · rw [return_get old i (by omega)]
          change Position.translate _ (Tile.Checker.TreeStock.pos 31 8 5) =
            Position.translate _ (cellPos _)
          simp only [returnEntries]
          rw [cell]
          exact shift 8 5

private theorem append_exit_get (entries : List Entry) (entry : Entry) (i : Nat)
    (bound : i < (entries ++ [entry]).length) (last : i = entries.length) :
    (entries ++ [entry])[i]'bound = entry := by
  subst i
  rw [List.getElem_append_right (show entries.length ≤ entries.length from le_rfl)]
  simp only [Nat.sub_self,List.getElem_cons_zero]

private theorem return_join_choice {root : Dispatch.Root} {pass : Fin 9}
    {s : Dispatch.SourcePiece} (source : ReturnJoinSource root pass s)
    (r after : Dispatch.Occurrence) (same : r.source = s) (none : after.choice = none) :
    Dispatch.JoinChoice r after := by
  cases source <;> simp only [Dispatch.JoinChoice,same] <;> exact none

/-- The actual terminal prefix/segment birth is the first full node of
its original joined segment or head. No completed future piece is assumed. -/
theorem raw_fup_join_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : ReturnJoinSource root pass r.source)
    (last : r.index.val+1 = r.source.moves.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧
      after.index.val = 0 ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  have oldSource := source.returnSource
  obtain ⟨next,entry,nextSource,join,frameEq,exitEq,nextHead,producer⟩ :=
    return_join_target (code := code) source r.index.val last
  obtain ⟨nextBound,nextMove⟩ := first_of_head next.moves _ nextHead
  let after : Dispatch.Occurrence :=
    ⟨.birth (history.rank c),r.ref,next,⟨0,nextBound⟩,none,
      by simpa only [Option.isSome_none] using (return_choice nextSource 0).symm⟩
  have afterFrame : after.frame = r.frame := frameEq
  have afterMove : after.localMove =
      (Position.translate (returnOffset r.source) (decodeEntry entry).1,
        Dispatch.fupTile root.side (decodeEntry entry).2) := nextMove
  have predecessor : after.predecessorLocal = r.localMove.1 := producer
  obtain ⟨position,stock,positive,fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  obtain ⟨k,hk,input,oldTile,assigned,inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root oldSource.fup
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position,equal]
    exact inputBlocked
  let entries := returnEntries r.source
  let offset := returnOffset r.source
  have indexBound : r.index.val < entries.length := by
    simpa only [entries,← return_length oldSource] using r.index.isLt
  have terminal : r.index.val+1 = entries.length := by
    simpa only [entries,← return_length oldSource] using last
  have fullBound : r.index.val+1 < (entries ++ [entry]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have check : rawRouteCheck (returnBlockers r.source) (entries ++ [entry]) = true := by
    rw [← exitEq]
    exact return_check oldSource
  obtain ⟨past,out,step,origin⟩ := checked_step (code := code) r.index.val
    (returnBlockers r.source) (entries ++ [entry]) check fullBound
  have exitGet : (entries ++ [entry])[r.index.val+1]'fullBound = entry :=
    append_exit_get entries entry _ fullBound terminal
  rw [List.getElem_append_left indexBound,exitGet] at step
  have move := return_get oldSource r.index.val r.index.isLt
  have tile : r.tile = Dispatch.fupTile root.side (decodeEntry entries[r.index.val]).2 :=
    congrArg Prod.snd move
  have row : (decodeEntry entries[r.index.val]).2 = Tile.Construction.Passes.Fup.Check.rowTile k :=
    render_injective root.side (tile.symm.trans oldTile)
  obtain ⟨actualNext,ownedNext,nextTile⟩ := source_owned_move nextSource.fup
    after.localMove (List.getElem_mem after.index.isLt)
  have nativeNext : (decodeEntry entry).2 = actualNext :=
    render_injective root.side ((congrArg Prod.snd afterMove).symm.trans nextTile)
  have nativeOwned : (decodeEntry entry).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
    rw [nativeNext]
    exact ownedNext
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := checked_contact root.side k hk input assigned past
    (decodeEntry entries[r.index.val]) (decodeEntry entry) out row step nativeOwned
    (history.placement c).tile e stock nativePositive notInput
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e := by
    exact (return_direction oldSource d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate offset (nbr (decodeEntry entries[r.index.val]).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate offset (decodeEntry entries[r.index.val]).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position,oldPosition,← direction]
    change nbr (r.frame.place (Position.translate offset (decodeEntry entries[r.index.val]).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translate_nbr]
  rcases classification with ⟨forward,exactTile⟩ | blocked
  · have childPosition : (history.placement c).position = after.position := by
      rw [placed]
      have eq : d = out := by
        dsimp [d]
        rw [forward]
        exact Equiv.symm_apply_apply _ _
      rw [eq,step.1]
      change _ = after.frame.place after.localMove.1
      rw [afterFrame,afterMove]
    have childTile : (history.placement c).tile = after.tile :=
      exactTile.trans (congrArg Prod.snd afterMove).symm
    have incoming : after.inputFace = e.opposite := by
      have reverse : nbr (Position.translate offset (decodeEntry entry).1) out.opposite =
          Position.translate offset (decodeEntry entries[r.index.val]).1 := by
        rw [translate_nbr,← step.1,nbr_nbr_opposite]
      change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
      have oldLocal : r.localMove = _ := move
      rw [afterFrame,predecessor,oldLocal,afterMove,
        Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
      exact (return_direction oldSource out.opposite).trans
        ((Tile.Construction.Passes.Fup.Contact.R_opposite root.side out).trans
            (congrArg Direction.opposite forward.symm))
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨Dispatch.SourceGraph.join r after join last rfl ?_,rfl,?_,?_,?_⟩
      · exact return_join_choice source r after rfl rfl
      · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
        rw [afterFrame,predecessor]
      · rw [incoming,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,hparent,hchild⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
          _ positive
        refine ⟨label,?_,?_⟩
        · rw [incoming,← childTile]
          exact hchild
        · rw [incoming,Direction.opposite_opposite]
          exact hparent
    exact ⟨after,successor,rfl,rfl,rfl,rfl,Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q,member,point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply return_blockers_not_birth T c a haN ha r reg root pass oldSource q member
      rw [← oldSource.frame_eq,point]
      exact placed.symm
    · rw [List.take_append_of_le_length (Nat.le_of_lt indexBound)] at prior
      have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨priorEntry,member,point⟩ := List.mem_map.mp prior
        change _ ∈ (r.source.moves.take r.index.val).map (fun m => r.frame.place m.1)
        rw [return_prior oldSource]
        refine List.mem_map.mpr ⟨priorEntry,member,?_⟩
        change r.frame.place (Position.translate offset (cellPos priorEntry.cell)) = _
        rw [point]
      exact False.elim (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))

/-- Complete original prefix and segment parent registration, including
all terminal joins. The final head-to-FAN case is not part of this domain. -/
theorem raw_fup_prefix_segment_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (source : r.source = .fupPrefix root pass ∨
      ∃ s : Fin (root.fupWord pass).bits.length, r.source = .fupSegment root pass s) :
    Admitted raw c (prevOf T c hc) := by
  by_cases nonterminal : r.index.val+1 < r.source.moves.length
  · apply raw_fup_return_admitted raw T c hc a ha parent r registered root pass _ nonterminal
    rcases source with first | middle
    · exact Or.inl first
    · exact Or.inr (Or.inl middle)
  · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
    have actualSource : ReturnJoinSource root pass r.source := by
      rcases source with first | ⟨s,middle⟩
      · exact first ▸ ReturnJoinSource.pre
      · exact middle ▸ ReturnJoinSource.segment s
    obtain ⟨after,successor,href,hparent,hindex,hnone,node⟩ :=
      raw_fup_join_node T c hc a ha parent r registered root pass actualSource last
    have binding := (prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
      (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
    · change after.parent = .birth (history.rank a)
      exact hparent.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.dispatch r after successor
    · intro d hd
      cases hd
      exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

/-! The first eight heads hand off to the actual next pass's station
column zero. The ninth head-to-FAN inverse remains a separate source case. -/
private theorem fup_direction {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : FupSource root s) (d : Direction 3) :
    s.frame.direction d = Tile.Construction.Passes.Fup.Contact.R root.side d := by
  cases source <;> change Tile.Construction.Family.OwnedFrame.turnJ root.frame.turn d = _ <;>
    rw [root.frame_eq,Tile.Construction.Passes.Fup.Contact.cbpFrame_eq]

private theorem head_last_local {code : CanonicalTargetCode 2} (root : Dispatch.Root) (pass : Fin 9)
    (r : Dispatch.Occurrence) (source : r.source = .fupHead root pass)
    (last : r.index.val+1 = r.source.moves.length) :
    r.localMove.1 = Tile.Checker.TreeStock.pos (-1) 18 7 := by
  have oldSource : ReturnSource root pass r.source := source ▸
      Tile.Construction.Passes.Fup.Registration.ReturnSource.head
  have cells : (Tile.Construction.Passes.Fup.RouteTables.headTable pass
      (root.fupParity pass)).getLast?.map
      Entry.cell = some ((-1 : Int),18,7) := by
    rw [← Tile.Construction.Passes.Fup.RouteTables.headBody_append]
    rw [List.getLast?_append,List.getLast?_singleton]
    change some (Tile.Construction.Passes.Fup.RouteTables.headLast pass
        (root.fupParity pass)).cell = _
    exact congrArg some (Tile.Construction.Passes.Fup.RouteTables.headLast_cell pass
        (root.fupParity pass))
  have bound : r.index.val+1 = (Tile.Construction.Passes.Fup.RouteTables.headTable pass
      (root.fupParity pass)).length := by
    have h := last.trans (return_length oldSource)
    simpa only [source,returnEntries] using h
  have cell := entry_last_cell (code := code) _ _ cells r.index.val bound
  have move : r.localMove = _ := return_get oldSource r.index.val r.index.isLt
  rw [move]
  change Position.translate (returnOffset r.source)
    (cellPos ((returnEntries r.source)[r.index.val]'(by rw [← return_length oldSource]; exact
                                                            r.index.isLt)).cell) = _
  simp only [source,returnEntries,returnOffset]
  rw [cell]
  funext axis
  fin_cases axis <;> rfl

private theorem head_next_target {code : CanonicalTargetCode 2} (root : Dispatch.Root)
    (pass : Fin 9) (hasNext : pass.val < 8)
    (r : Dispatch.Occurrence) (source : r.source = .fupHead root pass)
    (last : r.index.val+1 = r.source.moves.length) (ref : EntryRef) :
    ∃ after : Dispatch.Occurrence, FupSource root after.source ∧
      Dispatch.SourceGraph r after ∧ after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.position = r.frame.place (Position.translate (returnOffset r.source)
        (decodeEntry (Tile.Construction.Passes.Fup.SeamTables.nextLU pass
            (root.fupParity pass))).1) ∧
      after.tile = Dispatch.fupTile root.side
        (decodeEntry (Tile.Construction.Passes.Fup.SeamTables.nextLU pass
            (root.fupParity pass))).2 ∧
      r.position = after.predecessorPosition ∧
      after.inputFace = Tile.Construction.Passes.Fup.Contact.R root.side
          Tile.Checker.TreeStock.zm := by
  let next : Fin 9 := ⟨pass.val+1,by omega⟩
  have step : next.val = pass.val+1 := rfl
  let column : Fin (root.fupWord next).bits.length :=
    ⟨0,Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_length_pos root next⟩
  let piece := Dispatch.SourcePiece.fupStation root next column
  have pieceSource : FupSource root piece := FupSource.station next column
  let first : Entry := ((-1 : Int),1,1,Tile.Construction.Passes.Fup.Tables.launchRow next
      (root.fupParity next))
  have head : piece.moves.head? = some
      (Tile.Checker.TreeStock.pos (-1) 1 1,Dispatch.fupTile root.side (decodeEntry first).2) := by
    have h := rendered_head root.side
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity next))
        (root.fupWord next).bits.length column.val) _ _
      (Tile.Construction.Passes.Fup.Tables.stationTable_head next (root.fupParity next)
        ((root.fupWord next).bits[column.val]'column.isLt))
    have zero : stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity next))
        (root.fupWord next).bits.length column.val = 0 := by
      rw [Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity next) column.isLt]
      dsimp [column]
      exact Tile.Construction.Passes.Fup.Links.pos_zero
    change (Dispatch.fupMoves root.side _ _).head? = _
    rw [zero] at h ⊢
    have point : Position.translate (0 : Position 3) (decodeEntry first).1 =
        Tile.Checker.TreeStock.pos (-1) 1 1 := by
      funext axis
      fin_cases axis <;> rfl
    change _ = some (Position.translate 0 (decodeEntry first).1,
      Dispatch.fupTile root.side (decodeEntry first).2) at h
    rw [point] at h
    exact h
  obtain ⟨bound,headMove⟩ := first_of_head piece.moves _ head
  let after : Dispatch.Occurrence :=
    ⟨ref,r.ref,piece,⟨0,bound⟩,none,by rfl⟩
  have afterMove : after.localMove =
      (Tile.Checker.TreeStock.pos (-1) 1 1,Dispatch.fupTile root.side (decodeEntry first).2) :=
          headMove
  have beforeFrame : r.frame = root.fupFrame pass := congrArg Dispatch.SourcePiece.frame source
  have afterFrame : after.frame = root.fupFrame next := rfl
  have afterProducer : after.predecessorLocal = Tile.Checker.TreeStock.pos (-1) 1 0 := by
    change Position.translate (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver
        (root.fupParity next))
      (root.fupWord next).bits.length column.val) (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity next) column.isLt]
    dsimp [column]
    funext axis
    fin_cases axis <;> rfl
  have nextParity : root.fupParity next = !root.fupParity pass := by
    unfold Dispatch.Root.fupParity
    rw [step,Tile.Construction.Passes.Fup.Links.parAt_succ]
  have nextIndex : next = pass+1 := Fin.ext (by
    rw [Tile.Construction.Passes.Fup.Stage.succ_val pass hasNext,step])
  refine ⟨after,pieceSource,?_,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · apply Dispatch.SourceGraph.join r after
      (source ▸ Dispatch.PieceJoin.fupPass root pass next step column rfl) last rfl
    simp only [Dispatch.JoinChoice,source]
    rfl
  · change after.frame.place after.localMove.1 = _
    rw [afterFrame,afterMove,beforeFrame,Tile.Construction.Passes.Fup.Links.fupFrame_succ root pass
        next step]
    congr 1
    simp only [source,returnOffset]
    funext axis
    fin_cases axis <;> rfl
  · change after.localMove.2 = _
    rw [afterMove]
    simp only [first,Tile.Construction.Passes.Fup.SeamTables.nextLU,decodeEntry]
    rw [nextParity,nextIndex]
    rfl
  · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
    rw [beforeFrame,head_last_local (code := code) root pass r source last,afterFrame,
      afterProducer,Tile.Construction.Passes.Fup.Links.fupFrame_succ root pass next step]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  · change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
      after.predecessorLocal) = _
    rw [afterMove,afterProducer]
    have direction : Tile.Construction.Select.Select.routeDirection
        (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0) = Tile.Checker.TreeStock.zm := by
      apply Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      funext axis
      fin_cases axis <;> rfl
    rw [direction]
    exact fup_direction pieceSource _

/-- Every original nonfinal-pass head parent registers the first full
station node of its actual successor pass. Pass eight is deliberately excluded. -/
theorem raw_fup_head_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : r.source = .fupHead root pass)
    (hasNext : pass.val < 8) (last : r.index.val+1 = r.source.moves.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  have oldSource : ReturnSource root pass r.source := source ▸
      Tile.Construction.Passes.Fup.Registration.ReturnSource.head
  obtain ⟨after,nextSource,graph,href,hparent,hnone,nextPosition,nextTile,predecessor,incoming⟩ :=
    head_next_target (code := code) root pass hasNext r source last (.birth (history.rank c))
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  obtain ⟨k,hk,input,oldTile,assigned,inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root oldSource.fup
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position,equal]
    exact inputBlocked
  let entries := returnEntries r.source
  let offset := returnOffset r.source
  let entry := Tile.Construction.Passes.Fup.SeamTables.nextLU pass (root.fupParity pass)
  have indexBound : r.index.val < entries.length := by
    simpa only [entries,← return_length oldSource] using r.index.isLt
  have terminal : r.index.val+1 = entries.length := by
    simpa only [entries,← return_length oldSource] using last
  have fullBound : r.index.val+1 < (entries ++ [entry]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have check : rawRouteCheck (returnBlockers r.source) (entries ++ [entry]) = true := by
    simpa only [source,returnBlockers,entries,returnEntries,entry] using
      Tile.Construction.Passes.Fup.HandoffCheck.handoff_check pass (root.fupParity pass) hasNext
  obtain ⟨past,out,step,origin⟩ := checked_step (code := code) r.index.val
    (returnBlockers r.source) (entries ++ [entry]) check fullBound
  have exitGet := append_exit_get entries entry _ fullBound terminal
  rw [List.getElem_append_left indexBound,exitGet] at step
  have move := return_get oldSource r.index.val r.index.isLt
  have tile : r.tile = Dispatch.fupTile root.side (decodeEntry entries[r.index.val]).2 :=
    congrArg Prod.snd move
  have row : (decodeEntry entries[r.index.val]).2 = Tile.Construction.Passes.Fup.Check.rowTile k :=
    render_injective root.side (tile.symm.trans oldTile)
  obtain ⟨native,owned,rendered⟩ := source_owned_move nextSource after.localMove
    (List.getElem_mem after.index.isLt)
  have nativeEq : (decodeEntry entry).2 = native :=
    render_injective root.side (nextTile.symm.trans rendered)
  have nativeOwned : (decodeEntry entry).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
    rw [nativeEq]
    exact owned
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := checked_contact root.side k hk input assigned past
    (decodeEntry entries[r.index.val]) (decodeEntry entry) out row step nativeOwned
    (history.placement c).tile e stock nativePositive notInput
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e := by
    exact (return_direction oldSource d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate offset (nbr (decodeEntry entries[r.index.val]).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate offset (decodeEntry entries[r.index.val]).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position,oldPosition,← direction]
    change nbr (r.frame.place (Position.translate offset (decodeEntry entries[r.index.val]).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translate_nbr]
  rcases classification with ⟨forward,exactTile⟩ | blocked
  · have nativeCurrent : (decodeEntry entries[r.index.val]).1 =
        Tile.Checker.TreeStock.pos (-1) 18 7 := by
      have current := head_last_local (code := code) root pass r source last
      have oldLocal : r.localMove = _ := move
      rw [oldLocal] at current
      simpa only [entries,source,returnOffset,Position.translate,Pi.zero_apply,zero_add] using
          current
    have reverse : nbr (decodeEntry entry).1 out.opposite =
        (decodeEntry entries[r.index.val]).1 := by rw [← step.1,nbr_nbr_opposite]
    have outOpposite : out.opposite = Tile.Checker.TreeStock.zm := by
      have rd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse
      rw [nativeCurrent] at rd
      exact rd.symm.trans (by rfl)
    have childPosition : (history.placement c).position = after.position := by
      rw [placed]
      have eq : d = out := by
        dsimp [d]
        rw [forward]
        exact Equiv.symm_apply_apply _ _
      rw [eq,step.1]
      exact nextPosition.symm
    have childTile : (history.placement c).tile = after.tile := exactTile.trans nextTile.symm
    have face : after.inputFace = e.opposite := by
      rw [incoming,forward,← Tile.Construction.Passes.Fup.Contact.R_opposite,outOpposite]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph,hparent,predecessor,?_,?_⟩
      · rw [face,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,hparentTile,hchild⟩ := Tile.Construction.Orientation.Projection.positive_faces
          _ _ _ positive
        refine ⟨label,?_,?_⟩
        · rw [face,← childTile]
          exact hchild
        · rw [face,Direction.opposite_opposite]
          exact hparentTile
    exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q,member,point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply return_blockers_not_birth T c a haN ha r reg root pass oldSource q member
      rw [← oldSource.frame_eq,point]
      exact placed.symm
    · rw [List.take_append_of_le_length (Nat.le_of_lt indexBound)] at prior
      have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨priorEntry,member,point⟩ := List.mem_map.mp prior
        change _ ∈ (r.source.moves.take r.index.val).map (fun m => r.frame.place m.1)
        rw [return_prior oldSource]
        refine List.mem_map.mpr ⟨priorEntry,member,?_⟩
        change r.frame.place (Position.translate offset (cellPos priorEntry.cell)) = _
        rw [point]
      exact False.elim (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))

/-- Full original head-parent registration for passes zero through seven,
including the terminal head-to-next-station join. -/
theorem raw_fup_nonfinal_head_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : r.source = .fupHead root pass)
    (hasNext : pass.val < 8) : Admitted raw c (prevOf T c hc) := by
  by_cases nonterminal : r.index.val+1 < r.source.moves.length
  · exact raw_fup_return_admitted raw T c hc a ha parent r registered root pass
      (Or.inr (Or.inr source)) nonterminal
  · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
    obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
      raw_fup_head_node T c hc a ha parent r registered root pass source hasNext last
    have binding := (prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
      (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
    · change after.parent = .birth (history.rank a)
      exact hparent.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.dispatch r after successor
    · intro d hd
      cases hd
      exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

/-! The last head has a FAN-owned child, not a reference FUP bonus row.
The original station grammar determines its whole header LU tile. -/
private theorem fan_header_native (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (owned : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) (p : Bool) (d : Direction 3)
    (face : t d = some (.north (.lo p .header 3))) :
    t = Tile.Construction.Passes.Fan.StructuralReader.readerTile p .header false .lu ∧ d =
        Tile.Checker.TreeStock.zm := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at owned
  rcases owned with station | route
  · obtain ⟨q,s,b,point,member⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp station
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry q s b (point,t)
        member d
      (.north (.lo p .header 3)) face with privateFace | ⟨state,first,direction,label⟩
    · exact False.elim (privateFace trivial)
    · have parity : q = p := by cases label; rfl
      subst q
      subst s
      exact ⟨congrArg Prod.snd first,direction⟩
  · obtain ⟨⟨q,role⟩,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp route
    obtain ⟨q',impossible⟩ := Tile.Construction.Orientation.Fan.role_shared q role d
      (.north (.lo p .header 3)) face trivial
    cases impossible

private theorem fan_header_physical (side : Fin 4) (p : Bool) (u : PhysicalTile 3 String)
    (e : Direction 3) (fanSide : Fin 4)
    (owned : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        (Tile.Construction.Labels.Inventory.Fam.fan fanSide)).stock)
    (face : u e.opposite = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.north (.lo p .header 3))))) :
    u = Dispatch.fanTile side (Tile.Construction.Passes.Fan.StructuralReader.readerTile p .header
        false .lu) ∧
      e = Tile.Construction.Passes.Fup.Contact.R side Tile.Checker.TreeStock.zp := by
  obtain ⟨t,typed,rfl⟩ := Tile.Construction.Orientation.Fan.mem_fan_stock fanSide u owned
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame fanSide)).symm e.opposite
  have direction : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame fanSide) d = e.opposite :=
    Equiv.apply_symm_apply _ _
  rw [← direction,Tile.Construction.Orientation.Fan.fanTile_face] at face
  obtain ⟨g,native,name⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨sameSide,sameLabel⟩ := Tile.Construction.Orientation.Fan.framed_inj name
  subst fanSide
  subst g
  obtain ⟨whole,input⟩ := fan_header_native t typed p d native
  refine ⟨congrArg (Dispatch.fanTile side) whole,?_⟩
  have back : e.opposite = Tile.Construction.Passes.Fup.Contact.R side
      Tile.Checker.TreeStock.zm := by
    rw [← direction,input]
    rfl
  calc
    e = e.opposite.opposite := (Direction.opposite_opposite e).symm
    _ = (Tile.Construction.Passes.Fup.Contact.R side Tile.Checker.TreeStock.zm).opposite :=
        congrArg Direction.opposite back
    _ = Tile.Construction.Passes.Fup.Contact.R side Tile.Checker.TreeStock.zp :=
      (Tile.Construction.Passes.Fup.Contact.R_opposite side Tile.Checker.TreeStock.zm).symm

private theorem row_owned (k : Nat) (hk : k < 7884) :
    Tile.Construction.Passes.Fup.Check.rowTile k ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have bound : k < tileRows.length := by rw [tileRows_length]; change k < 7886; omega
  have row : Tile.Construction.Passes.Fup.Check.rowTile k = inventoryTileAt k := by
    rw [inventoryTileAt_eq_get k bound]
    unfold Tile.Construction.Passes.Fup.Check.rowTile
    rw [Tile.Construction.Passes.Fup.Contact.nth_eq _ k _ bound]
  rw [row]
  exact Tile.Construction.Intake.MigratedCore.inventoryTileAt_owned k hk

private theorem fan_reference_tile (p : Bool) :
    (decodeEntry (Tile.Construction.Passes.Fup.FanTables.fanLU p)).2 =
        Tile.Construction.Intake.MigratedCore.fupLaunchTile p := by
  rfl

/-- The checked reference launch rules out owned FUP receivers and the
source FAN header grammar identifies the complete physical child. -/
private theorem checked_fan_contact (side : Fin 4) (k : Nat) (hk : k < 7884)
    (input : Direction 3) (assigned : Tile.Construction.Passes.Fup.Check.predOf k = some input)
    (occupied : Finset (Position 3)) (current next : Position 3 ×
      Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) (out : Direction 3)
    (row : current.2 = Tile.Construction.Passes.Fup.Check.rowTile k)
    (step : LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex occupied
        ⟨current,out,next⟩)
    (p : Bool) (reference : next.2 = Tile.Construction.Intake.MigratedCore.fupLaunchTile p)
    (north : out = Tile.Checker.TreeStock.zp)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fup.Contact.fupTile side k) u e)
    (notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R side input) :
    (e = Tile.Construction.Passes.Fup.Contact.R side out ∧
      u = Dispatch.fanTile side (Tile.Construction.Passes.Fan.StructuralReader.readerTile
          (!p) .header false .lu)) ∨
      nbr current.1 ((Tile.Construction.Passes.Fup.Contact.R side).symm e) ∈ occupied := by
  let d := (Tile.Construction.Passes.Fup.Contact.R side).symm e
  have de : Tile.Construction.Passes.Fup.Contact.R side d = e := Equiv.apply_symm_apply _ _
  have dne : d ≠ input := by intro h; exact notInput (de.symm.trans (congrArg _ h))
  obtain ⟨assignedInput,hinput,contact⟩ :=
    Tile.Construction.Passes.Fup.Contact.fup_positive_contact side k hk u e stock positive
  rw [assigned] at hinput
  cases hinput
  rcases contact with incoming | ⟨k',q,hk',hq,tile,direction⟩ |
      ⟨fanSide,label,fanStock,parentFace,childFace,launch⟩
  · exact False.elim (notInput incoming.1)
  · have numericPositive := positive
    rw [tile] at numericPositive
    have receives := numeric_contact side k k' hk' e numericPositive
    have member : Tile.Construction.Passes.Fup.Check.rowTile k' ∈
        indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2 d := by
      rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue,row]
      exact receives
    by_cases forward : d = out
    · rw [forward,step.2.2.1] at member
      have equal := Finset.mem_singleton.mp member
      have owned := row_owned k' hk'
      rw [equal,reference] at owned
      exact False.elim (bonus_not_owned p owned)
    · rcases step.2.2.2 d forward with blocked | empty
      · exact Or.inr blocked
      · rw [empty] at member
        simpa using member
  · rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at parentFace
    obtain ⟨name,hn,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    obtain ⟨c,hc,hname⟩ := Option.map_eq_some_iff.mp hn
    have nameEq : Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fup.String.outerFrame side)
        (Tile.Construction.Passes.Fup.String.labelName side c) =
        label := by rw [hname,hlabel]
    have fanCode := fan_label_code side c label nameEq launch
    have nativeFace : current.2 d = some c := row.symm ▸ hc
    have nativeNorth : d = Tile.Checker.TreeStock.zp :=
      fan_face_direction k hk input assigned d dne c hc fanCode
    have member : Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
        indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2
            Tile.Checker.TreeStock.zp := by
      rw [← north,step.2.2.1,reference]
      exact Finset.mem_singleton_self _
    rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue] at member
    rw [nativeNorth] at nativeFace
    rw [receivers,nativeFace] at member
    change Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
        portFiber (Tile.Checker.TreeStock.zm,some c) at member
    rw [← portIndex_lookup,PortIndex.mem_lookup_iff _ tileSet portIndex_check] at member
    have codeEq : c = (if p then ⟨7884,by decide⟩ else ⟨7885,by decide⟩ : Label) :=
      Option.some.inj (member.2.symm.trans (Tile.Construction.Passes.Fan.Links.launch_zm p))
    have header : label = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
        (Tile.Construction.Passes.Fan.String.labelName side (.north (.lo (!p) .header 3))) := by
      rw [← nameEq,codeEq]
      exact congrArg (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fup.String.outerFrame side))
          (Tile.Construction.Passes.Fan.Links.launch_label side p)
    rw [header] at childFace
    obtain ⟨whole,physicalNorth⟩ := fan_header_physical side (!p) u e fanSide fanStock childFace
    exact Or.inl ⟨physicalNorth.trans (congrArg (Tile.Construction.Passes.Fup.Contact.R side)
        north.symm),whole⟩

private theorem head_fan_target {code : CanonicalTargetCode 2}
    (root : Dispatch.Root) (r : Dispatch.Occurrence)
    (source : r.source = .fupHead root 8)
    (last : r.index.val+1 = r.source.moves.length) (ref : EntryRef) :
    ∃ after : Dispatch.Occurrence,
      Dispatch.SourceGraph r after ∧ after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.position = r.frame.place (Position.translate (returnOffset r.source)
        (decodeEntry (Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8))).1) ∧
      after.tile = Dispatch.fanTile root.side
        (Tile.Construction.Passes.Fan.StructuralReader.readerTile (!root.fupParity 8) .header
            false .lu) ∧
      r.position = after.predecessorPosition ∧
      after.inputFace = Tile.Construction.Passes.Fup.Contact.R root.side
          Tile.Checker.TreeStock.zm := by
  let column : Fin root.fanWord.bits.length :=
    ⟨0,Tile.Construction.Passes.Fup.FanExitCapGeometry.fan_length_pos root⟩
  let piece := Dispatch.SourcePiece.fanStation root column
  have zero : stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
      root.fanWord.bits.length column.val = 0 := by
    rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos
        (D := Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
      rfl column.isLt]
    dsimp [column]
    exact Tile.Construction.Passes.Fup.Links.pos_zero
  have state : root.fanStateAt column.val = .header :=
      Tile.Construction.Passes.Fan.Links.fanStateAt_zero root
  have head : piece.moves.head? = some (Tile.Checker.TreeStock.pos (-1) 1 1,
      Dispatch.fanTile root.side (Tile.Construction.Passes.Fan.StructuralReader.readerTile
          root.fanParity .header false .lu)) := by
    have native : (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
        (root.fanStateAt column.val)
        (root.fanWord.bits[column.val]'column.isLt)).head? =
        some (Tile.Checker.TreeStock.pos (-1) 1 1,
          Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
              (root.fanStateAt column.val) false .lu) :=
      Tile.Construction.Passes.Fan.Driver.template_head _ _ _
    change ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
        (root.fanStateAt column.val)
      (root.fanWord.bits[column.val]'column.isLt)).map (fun m =>
        (Position.translate (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver
            root.fanParity)
          root.fanWord.bits.length column.val) m.1,Dispatch.fanTile root.side m.2))).head? = _
    rw [List.head?_map,native]
    simp only [Option.map_some,zero,state]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  obtain ⟨bound,headMove⟩ := first_of_head piece.moves _ head
  let after : Dispatch.Occurrence := ⟨ref,r.ref,piece,⟨0,bound⟩,none,by rfl⟩
  have afterMove : after.localMove = (Tile.Checker.TreeStock.pos (-1) 1 1,
      Dispatch.fanTile root.side (Tile.Construction.Passes.Fan.StructuralReader.readerTile
          root.fanParity .header false .lu)) := headMove
  have beforeFrame : r.frame = root.fupFrame 8 := congrArg Dispatch.SourcePiece.frame source
  have afterFrame : after.frame = root.fanFrame := rfl
  have afterProducer : after.predecessorLocal = Tile.Checker.TreeStock.pos (-1) 1 0 := by
    change Position.translate (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver
        root.fanParity)
      root.fanWord.bits.length column.val) (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [zero]
    funext axis
    fin_cases axis <;> rfl
  refine ⟨after,?_,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · apply Dispatch.SourceGraph.join r after
      (source ▸ Dispatch.PieceJoin.fupFan root 8 rfl column rfl) last rfl
    simp only [Dispatch.JoinChoice,source]
    rfl
  · change after.frame.place after.localMove.1 = _
    rw [afterFrame,afterMove,beforeFrame,Tile.Construction.Passes.Fan.Links.fanFrame_place root]
    congr 1
    simp only [source,returnOffset]
    funext axis
    fin_cases axis <;> rfl
  · change after.localMove.2 = _
    rw [afterMove,Tile.Construction.Passes.Fan.Links.fanParity_eq root]
  · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
    rw [beforeFrame,head_last_local (code := code) root 8 r source last,afterFrame,
      afterProducer,Tile.Construction.Passes.Fan.Links.fanFrame_place root]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  · change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
      after.predecessorLocal) = _
    rw [afterMove,afterProducer]
    have direction : Tile.Construction.Select.Select.routeDirection
        (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0) = Tile.Checker.TreeStock.zm := by
      apply Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      funext axis
      fin_cases axis <;> rfl
    rw [direction]
    change Tile.Construction.Family.OwnedFrame.turnJ root.frame.turn Tile.Checker.TreeStock.zm = _
    rw [root.frame_eq,Tile.Construction.Passes.Fup.Contact.cbpFrame_eq]

/-- The last original FUP head registers the actual FAN header LU, with the whole tile derived from
the source family. -/
theorem raw_fup_fan_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (source : r.source = .fupHead root 8)
        (last : r.index.val+1 = r.source.moves.length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  have oldSource : ReturnSource root 8 r.source := source ▸
      Tile.Construction.Passes.Fup.Registration.ReturnSource.head
  obtain ⟨after,graph,href,hparent,hnone,nextPosition,nextTile,predecessor,incoming⟩ :=
    head_fan_target (code := code) root r source last (.birth (history.rank c))
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  obtain ⟨k,hk,input,oldTile,assigned,inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root oldSource.fup
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position,equal]
    exact inputBlocked
  let entries := returnEntries r.source
  let offset := returnOffset r.source
  let entry := Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8)
  have indexBound : r.index.val < entries.length := by
    simpa only [entries,← return_length oldSource] using r.index.isLt
  have terminal : r.index.val+1 = entries.length := by
    simpa only [entries,← return_length oldSource] using last
  have fullBound : r.index.val+1 < (entries ++ [entry]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have check : rawRouteCheck (returnBlockers r.source) (entries ++ [entry]) = true := by
    simpa only [source,returnBlockers,entries,returnEntries,entry] using
      Tile.Construction.Passes.Fup.FanTables.fan_handoff_check (root.fupParity 8)
  obtain ⟨past,out,step,origin⟩ := checked_step (code := code) r.index.val
    (returnBlockers r.source) (entries ++ [entry]) check fullBound
  have exitGet := append_exit_get entries entry _ fullBound terminal
  rw [List.getElem_append_left indexBound,exitGet] at step
  have move := return_get oldSource r.index.val r.index.isLt
  have tile : r.tile = Dispatch.fupTile root.side (decodeEntry entries[r.index.val]).2 :=
    congrArg Prod.snd move
  have row : (decodeEntry entries[r.index.val]).2 = Tile.Construction.Passes.Fup.Check.rowTile k :=
    render_injective root.side (tile.symm.trans oldTile)
  have nativeCurrent : (decodeEntry entries[r.index.val]).1 =
      Tile.Checker.TreeStock.pos (-1) 18 7 := by
    have current := head_last_local (code := code) root 8 r source last
    have oldLocal : r.localMove = _ := move
    rw [oldLocal] at current
    simpa only [entries,source,returnOffset,Position.translate,Pi.zero_apply,zero_add] using current
  have reverse : nbr (decodeEntry entry).1 out.opposite =
      (decodeEntry entries[r.index.val]).1 := by rw [← step.1,nbr_nbr_opposite]
  have outOpposite : out.opposite = Tile.Checker.TreeStock.zm := by
    have rd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse
    rw [nativeCurrent] at rd
    exact rd.symm.trans (by rfl)
  have outNorth : out = Tile.Checker.TreeStock.zp := by
    calc
      out = out.opposite.opposite := (Direction.opposite_opposite out).symm
      _ = Tile.Checker.TreeStock.zp := congrArg Direction.opposite outOpposite
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := checked_fan_contact root.side k hk input assigned past
    (decodeEntry entries[r.index.val]) (decodeEntry entry) out row step
    (root.fupParity 8) (fan_reference_tile _) outNorth
    (history.placement c).tile e stock nativePositive notInput
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e := by
    exact (return_direction oldSource d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate offset (nbr (decodeEntry entries[r.index.val]).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate offset (decodeEntry entries[r.index.val]).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position,oldPosition,← direction]
    change nbr (r.frame.place (Position.translate offset (decodeEntry entries[r.index.val]).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translate_nbr]
  rcases classification with ⟨forward,exactTile⟩ | blocked
  · have childPosition : (history.placement c).position = after.position := by
      rw [placed]
      have eq : d = out := by
        dsimp [d]
        rw [forward]
        exact Equiv.symm_apply_apply _ _
      rw [eq,step.1]
      exact nextPosition.symm
    have childTile : (history.placement c).tile = after.tile := exactTile.trans nextTile.symm
    have face : after.inputFace = e.opposite := by
      rw [incoming,forward,← Tile.Construction.Passes.Fup.Contact.R_opposite,outOpposite]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph,hparent,predecessor,?_,?_⟩
      · rw [face,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,hparentTile,hchild⟩ := Tile.Construction.Orientation.Projection.positive_faces
          _ _ _ positive
        refine ⟨label,?_,?_⟩
        · rw [face,← childTile]
          exact hchild
        · rw [face,Direction.opposite_opposite]
          exact hparentTile
    exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q,member,point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply return_blockers_not_birth T c a haN ha r reg root 8 oldSource q member
      rw [← oldSource.frame_eq,point]
      exact placed.symm
    · rw [List.take_append_of_le_length (Nat.le_of_lt indexBound)] at prior
      have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨priorEntry,member,point⟩ := List.mem_map.mp prior
        change _ ∈ (r.source.moves.take r.index.val).map (fun m => r.frame.place m.1)
        rw [return_prior oldSource]
        refine List.mem_map.mpr ⟨priorEntry,member,?_⟩
        change r.frame.place (Position.translate offset (cellPos priorEntry.cell)) = _
        rw [point]
      exact False.elim (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))


/-- Every original FUP head parent, including the final pass's FAN child,
registers its complete actual successor under the original raw binders. -/
theorem raw_fup_head_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9) (source : r.source = .fupHead root pass) :
    Admitted raw c (prevOf T c hc) := by
  by_cases hasNext : pass.val < 8
  · exact raw_fup_nonfinal_head_admitted raw T c hc a ha parent r registered root pass source
      hasNext
  · have final : pass = 8 := Fin.ext (by have := pass.isLt; omega)
    subst pass
    by_cases nonterminal : r.index.val+1 < r.source.moves.length
    · exact raw_fup_return_admitted raw T c hc a ha parent r registered root 8
        (Or.inr (Or.inr source)) nonterminal
    · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
      obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
        raw_fup_fan_node T c hc a ha parent r registered root source last
      have binding := (prevOf T c hc a ha).choice_bound
      rw [registered] at binding
      refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
        (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
      · change after.parent = .birth (history.rank a)
        exact hparent.trans binding.1
      · rw [registered]
        exact AuthSourceEdge.dispatch r after successor
      · intro d hd
        cases hd
        exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

/-- Complete original return-piece parent registration for all nine
passes: prefix, every segment, and every head including the FAN handoff. -/
theorem raw_fup_return_total_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (source : r.source = .fupPrefix root pass ∨
      (∃ s : Fin (root.fupWord pass).bits.length, r.source = .fupSegment root pass s) ∨
      r.source = .fupHead root pass) : Admitted raw c (prevOf T c hc) := by
  rcases source with first | middle | head
  · exact raw_fup_prefix_segment_admitted raw T c hc a ha parent r registered root pass
      (Or.inl first)
  · exact raw_fup_prefix_segment_admitted raw T c hc a ha parent r registered root pass
      (Or.inr middle)
  · exact raw_fup_head_admitted raw T c hc a ha parent r registered root pass head

end
end Tile.Construction.Passes.Fup.Registration

#print axioms Tile.Construction.Passes.Fup.Registration.fan_mask_direction
#print axioms Tile.Construction.Passes.Fup.Registration.fan_face_direction

#print axioms Tile.Construction.Passes.Fup.Registration.internal_fan_blocked

#print axioms Tile.Construction.Passes.Fup.Registration.input_step

#print axioms Tile.Construction.Passes.Fup.Registration.registered_input

#print axioms Tile.Construction.Passes.Fup.Registration.checked_contact

#print axioms Tile.Construction.Passes.Fup.Registration.producer_not_birth

#print axioms Tile.Construction.Passes.Fup.Registration.station_cell_not_birth

#print axioms Tile.Construction.Passes.Fup.Registration.segment_blocker_not_birth

#print axioms Tile.Construction.Passes.Fup.Registration.return_blockers_not_birth

#check @Tile.Construction.Passes.Fup.Registration.raw_fup_return_node
#check @Tile.Construction.Passes.Fup.Registration.raw_fup_return_admitted
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_return_node
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_return_admitted

#check @Tile.Construction.Passes.Fup.Registration.raw_fup_join_node
#check @Tile.Construction.Passes.Fup.Registration.raw_fup_prefix_segment_admitted
#print axioms Tile.Construction.Passes.Fup.Registration.return_join_target
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_join_node
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_prefix_segment_admitted

#check @Tile.Construction.Passes.Fup.Registration.raw_fup_head_node
#check @Tile.Construction.Passes.Fup.Registration.raw_fup_nonfinal_head_admitted
#print axioms Tile.Construction.Passes.Fup.Registration.head_next_target
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_head_node
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_nonfinal_head_admitted

#print axioms Tile.Construction.Passes.Fup.Registration.fan_header_native
#print axioms Tile.Construction.Passes.Fup.Registration.fan_header_physical
#print axioms Tile.Construction.Passes.Fup.Registration.checked_fan_contact

#check @Tile.Construction.Passes.Fup.Registration.raw_fup_fan_node
#check @Tile.Construction.Passes.Fup.Registration.raw_fup_head_admitted
#check @Tile.Construction.Passes.Fup.Registration.raw_fup_return_total_admitted
#print axioms Tile.Construction.Passes.Fup.Registration.head_fan_target
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_fan_node
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_head_admitted
#print axioms Tile.Construction.Passes.Fup.Registration.raw_fup_return_total_admitted
