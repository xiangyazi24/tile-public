/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntrySf
import Tile.Construction.Intake.Stock
import Tile.Construction.Intake.Sites
import Tile.Construction.Progress.CaseAssembly
import Tile.Construction.Passes.Out.OutgoingEnvelope
import Tile.Construction.Return.RetInstalled
import Tile.Construction.Native.CD
import Tile.Gadgets.CertifiedRouteFromRouteOK
import Tile.Construction.Select.GateKinds

/-! # The prescribed claim, RET, CD and SELECT-entry script

Forward reference-route bonds are transported through the installed RET and CD face maps.
The claim supplies the first RET bond; the CD side gate supplies the final even SELECT LU.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.PreEntryScript
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseClaimNoEntry
open Tile.Gadgets.CertifiedRouteFromRouteOK
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A reference route edge records only its adjacent cells and equal facing labels. -/
def Shared {L : Type*} (a b : PhysicalMove 3 L) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l : L, b.2 e = some l ∧ a.2 e.opposite = some l

/-- The static forward bonds of a checked reference route. -/
theorem shared_of_routeOK {L : Type*} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position 3)) (route : List (PhysicalMove 3 L))
    (hroute : RouteOK S index occupied route) : List.IsChain Shared route := by
  have hc := routeOK_positiveChain S index hindex occupied route hroute
  have hc' := (List.isChain_map _).mp hc
  apply hc'.imp
  intro a b h
  obtain ⟨e, hp, hb⟩ := h
  obtain ⟨l, hl, hr, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  exact ⟨e, hp, l, hl, hr⟩

/-- Equal reference faces remain equal under a placement and its installed spelling. -/
theorem shared_map {L : Type*} (ρ : Position 3 → Position 3)
    (σ : Direction 3 → Direction 3) (f : PhysicalTile 3 L → PhysicalTile 3 String)
    (g : L → String)
    (hstep : ∀ p e, ρ (Position.translate e.step p) = Position.translate (σ e).step (ρ p))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite)
    {a b : PhysicalMove 3 L} (h : Shared a b)
    (ha : ∀ e l, a.2 e = some l → f a.2 (σ e) = some (g l))
    (hb : ∀ e l, b.2 e = some l → f b.2 (σ e) = some (g l)) :
    Shared (ρ a.1, f a.2) (ρ b.1, f b.2) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨σ e, ?_, g l, hb e l hl, ?_⟩
  · change Position.translate (σ e).step (ρ b.1) = ρ a.1
    rw [← hstep, hp]
  · change f a.2 (σ e).opposite = some (g l)
    rw [← hopp]
    exact ha e.opposite l hr

/-- Transport a complete reference chain using face facts for its actual members. -/
theorem shared_chain_map {L : Type*} (ρ : Position 3 → Position 3)
    (σ : Direction 3 → Direction 3) (f : PhysicalTile 3 L → PhysicalTile 3 String)
    (g : L → String)
    (hstep : ∀ p e, ρ (Position.translate e.step p) = Position.translate (σ e).step (ρ p))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite)
    (route : List (PhysicalMove 3 L)) (hc : List.IsChain Shared route)
    (hf : ∀ a ∈ route, ∀ e l, a.2 e = some l → f a.2 (σ e) = some (g l)) :
    List.IsChain Shared (route.map fun a => (ρ a.1, f a.2)) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact shared_map ρ σ f g hstep hopp
    (List.isChain_iff_getElem.mp hc i hi)
    (hf _ (List.getElem_mem (by omega))) (hf _ (List.getElem_mem hi))

/-- Shared installed labels give the positive simulator bond required by a script. -/
theorem shared_link {a b : PhysicalMove 3 String} (h : Shared a b) :
    Tile.Construction.Intake.Chain.Link hcode hseed a b := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨e, hp, (GluePhysics.bond_pos_iff _ _ _).mpr ?_⟩
  exact ⟨l, hl, hr, Tile.Construction.Intake.Chain.strength_pos l⟩

/-- Every reference RET-route tile is one of its installed source rows. -/
theorem ret_reference_mem (n m : Nat) :
    ∀ a ∈ Tile.Construction.Return.RetNativeJ.retRoute n m,
      a.2 ∈ Tile.Construction.Return.Generated.tileSet := by
  let first := Tile.Construction.Return.Generated.decodeEntry
    (Tile.Construction.Return.WinnerReturnForced.atE
        (Tile.Construction.Return.WinnerReturnForced.aAnchor m n)
        Tile.Construction.Return.WinnerReturnForced.startHead)
  obtain ⟨rest, hr⟩ : ∃ rest, Tile.Construction.Return.RetNativeJ.retRoute n m = first :: rest := by
    unfold Tile.Construction.Return.RetNativeJ.retRoute
        Tile.Construction.Return.WinnerReturnForced.mv
    rw [Tile.Construction.Return.WinnerReturnForced.walk_cons']
    exact ⟨_, rfl⟩
  have hc := Tile.Construction.Return.RetNativeJ.retRoute_ok n m
  rw [hr] at hc
  have hf : first.2 ∈ Tile.Construction.Return.RetNativeJ.refRet.tileSet := by
    change Tile.Construction.Return.Generated.inventoryTileAt
        Tile.Construction.Return.WinnerReturnForced.startHead.row ∈
      Tile.Construction.Return.Generated.tileSet
    have head_mem : Tile.Construction.Return.WinnerReturnForced.startHead ∈
        Tile.Construction.Return.Generated.startT := by
      rw [Tile.Construction.Return.WinnerReturnForced.startT_cons]
      exact List.mem_cons_self ..
    exact Tile.Construction.Return.Generated.inventoryTileAt_mem _
        (Tile.Construction.Return.RetRows.start_row_lt _ head_mem)
  have hm := routeOK_tiles_mem Tile.Construction.Return.RetNativeJ.refRet
      Tile.Construction.Return.Generated.portIndex
    (by rw [Tile.Construction.Return.RetNativeJ.refRet_tileSet]; exact
            Tile.Construction.Return.Generated.portIndex_check)
    _ first rest hf hc
  rw [hr]
  exact hm

/-- The receiver RET reference certificate supplies all forward shared faces. -/
theorem ret_reference_chain (n m : Nat) :
    List.IsChain Shared (Tile.Construction.Return.RetNativeJ.retRoute n m) :=
  shared_of_routeOK Tile.Construction.Return.RetNativeJ.refRet
      Tile.Construction.Return.Generated.portIndex
    (by rw [Tile.Construction.Return.RetNativeJ.refRet_tileSet]; exact
            Tile.Construction.Return.Generated.portIndex_check)
    _ _ (Tile.Construction.Return.RetNativeJ.retRoute_ok n m)

/-- The actual repaired RET spelling preserves its complete forward chain, including C′. -/
theorem ret_placed_chain (c : ReceiverContext code) :
    List.IsChain Shared ((Tile.Construction.Return.RetNativeJ.retRoute c.retWidth c.height).map
        fun a =>
      ((c.retFrame hcode hseed).ρ a.1, Tile.Construction.Return.RetResidue.fS 2 c.side a.2)) := by
  refine shared_chain_map (c.retFrame hcode hseed).ρ
      (Tile.Construction.Return.RetNativeJ.rotD 2 c.side)
    (Tile.Construction.Return.RetResidue.fS 2 c.side) (Tile.Construction.Return.RetLabels.spellL
        c.side)
    (c.retFrame hcode hseed).step (Tile.Construction.Return.CdInstalledRepair.rotD_opposite c.side)
    _ (ret_reference_chain c.retWidth c.height) ?_
  intro a ha e l hl
  obtain ⟨i, hi, ht⟩ :=
    (Tile.Construction.Return.Generated.tileSet_inventory_iff a.2).mp
      (ret_reference_mem c.retWidth c.height a ha)
  rw [← ht, Tile.Construction.Return.RetRows.fS_face c.side hi]
  rw [← ht] at hl
  rw [hl]
  rfl

/-- The installed RET schedule begins immediately above its own claim. -/
theorem ret_moves_cons (c : ReceiverContext code) :
    ∃ rest, c.retMoves hcode hseed =
      (Position.translate Tile.Construction.Race.Race55Source.zp.step (c.centre hcode hseed),
        Tile.Construction.Native.RetLaunch.startTile 2 c.side) :: rest := by
  rw [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR,
      Tile.Construction.Return.WinnerReturnForced.walk_cons']
  simp only [Tile.Construction.Return.WinnerReturnForced.mv, List.map_cons]
  refine ⟨_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  change ((Tile.Construction.Return.RetNativeJ.retFrame (c.centre hcode hseed) 2 c.side c.retWidth
      c.height).ρ
      (Tile.Construction.Return.Generated.cellPos
        (Tile.Construction.Return.WinnerReturnForced.atE
            (Tile.Construction.Return.WinnerReturnForced.aAnchor c.height c.retWidth)
          Tile.Construction.Return.WinnerReturnForced.startHead).cell),
      Tile.Construction.Return.RetResidue.fS 2 c.side
        (Tile.Construction.Return.Generated.inventoryTileAt
            Tile.Construction.Return.WinnerReturnForced.startHead.row)) = _
  rw [Tile.Construction.Return.RetNativeJ.retFrame_start,
      Tile.Construction.Return.RetResidue.startSeamS]

/-- The claim and the first installed RET tile share the vertical climb label. -/
theorem claim_ret_first (c : ReceiverContext code) :
    Shared (c.centre hcode hseed, c.claimTile)
      (Position.translate Tile.Construction.Race.Race55Source.zp.step (c.centre hcode hseed),
        Tile.Construction.Native.RetLaunch.startTile 2 c.side) := by
  refine ⟨Tile.Construction.Race.Race55Source.zm, ?_,
    Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
        (c.side, .climb)),
    Tile.Construction.Native.RetLaunch.start_down 2 c.side, ?_⟩
  · exact nbr_nbr_opposite (c.centre hcode hseed) Tile.Construction.Race.Race55Source.zp
  · exact Tile.Construction.Native.CommonRaceSourceDecoder.framedClaim_launch 2 c.side

/-- The receiver's CD placement carries neighbours by RET's same direction map. -/
theorem cd_place_step (c : ReceiverContext code) (p : Position 3) (e : Direction 3) :
    c.cdPlace hcode hseed (Position.translate e.step p) =
      Position.translate (Tile.Construction.Return.RetNativeJ.rotD 2 c.side e).step
          (c.cdPlace hcode hseed p) := by
  unfold ReceiverContext.cdPlace
  have ht : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff c.cdWidth)
      (Position.translate e.step p) =
      Position.translate e.step (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
          c.cdWidth) p) := by
    simp only [Position.translate]
    abel
  rw [ht]
  exact (c.retFrame hcode hseed).step _ e

/-- Every CD route tile is a member of the small reference stock. -/
theorem cd_reference_mem (k : Nat) :
    ∀ a ∈ Tile.Construction.Return.CdNativeJ.routeM k, a.2 ∈
        Tile.Construction.Return.CdNativeJ.refSys.tileSet := by
  let first := Tile.Construction.Return.CdNativeJ.toMove (Tile.Construction.Return.CdNativeJ.sh k)
    (((-3, -4, -2) : Tile.Construction.Passes.Out.BtermLiftJ.Pt), .role (.c 0))
  obtain ⟨rest, hr⟩ : ∃ rest, Tile.Construction.Return.CdNativeJ.routeM k = first :: rest := by
    unfold Tile.Construction.Return.CdNativeJ.routeM
    rw [Tile.Construction.Return.CdNativeJ.headPiece_cons]
    exact ⟨_, rfl⟩
  have hc := Tile.Construction.Return.CdNativeJ.routeOK_ref k
  rw [hr] at hc
  exact fun a ha => routeOK_tiles_mem Tile.Construction.Return.CdNativeJ.refSys
    (canonicalIndex Tile.Construction.Return.CdNativeJ.refSys.tileSet) (canonicalIndex_checkB _) _
        first rest
    (Tile.Construction.Return.CdNativeJ.tileOf_mem (.role (.c 0))) hc a (by rwa [← hr])

/-- The CD reference certificate supplies its forward shared faces, including the gate. -/
theorem cd_reference_chain (k : Nat) : List.IsChain Shared
    (Tile.Construction.Return.CdNativeJ.routeM k) :=
  shared_of_routeOK Tile.Construction.Return.CdNativeJ.refSys
      (canonicalIndex Tile.Construction.Return.CdNativeJ.refSys.tileSet)
    (canonicalIndex_checkB _) _ _ (Tile.Construction.Return.CdNativeJ.routeOK_ref k)

/-- The actual BOARD map preserves the complete CD chain, including its patched gate. -/
theorem cd_placed_chain (c : ReceiverContext code) :
    List.IsChain Shared ((Tile.Construction.Return.CdNativeJ.routeM c.cdWidth).map fun a =>
      (c.cdPlace hcode hseed a.1, Tile.Construction.Native.BoardS.nativeCd c.side a.2)) := by
  refine shared_chain_map (c.cdPlace hcode hseed) (Tile.Construction.Return.RetNativeJ.rotD 2
      c.side)
    (Tile.Construction.Native.BoardS.nativeCd c.side)
        (Tile.Construction.Return.CdInstalledRepair.cdLabel c.side)
    (cd_place_step c) (Tile.Construction.Return.CdInstalledRepair.rotD_opposite c.side)
    _ (cd_reference_chain c.cdWidth) ?_
  intro a ha e l hl
  have hm := cd_reference_mem c.cdWidth a ha
  change a.2 ∈ (Finset.univ : Finset Tile.Construction.Return.CdNativeJ.RT).image
      Tile.Construction.Return.CdNativeJ.tileOf at hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  rw [← hr] at hl ⊢
  exact (Tile.Construction.Native.CD.native_hit_board c.side r e l).mpr hl

/-- Splice two chains sharing exactly their boundary entry. -/
theorem chain_splice {α : Type*} {R : α → α → Prop} (l : List α) (x : α) (r : List α)
    (hl : List.IsChain R (l ++ [x])) (hr : List.IsChain R (x :: r)) :
    List.IsChain R (l ++ x :: r) := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hl ⊢
      exact ⟨hl.1, hr⟩
    | cons b l =>
      simp only [List.cons_append, List.isChain_cons_cons] at hl ⊢
      exact ⟨hl.1, ih hl.2⟩

def retExit (c : ReceiverContext code) : PhysicalMove 3 String :=
  ((c.retFrame hcode hseed).ρ
      (Tile.Construction.Return.Generated.cellPos Tile.Construction.Return.Generated.cprimeIn.cell),
    Tile.Construction.Return.RetResidue.fS 2 c.side
      (Tile.Construction.Return.Generated.inventoryTileAt
          Tile.Construction.Return.Generated.cprimeIn.row))

def cdFirst (c : ReceiverContext code) : PhysicalMove 3 String :=
  Tile.Construction.Return.CdNativeJ.mapM (c.cdPlace hcode hseed)
      (Tile.Construction.Native.BoardS.nativeCd c.side)
    (Tile.Construction.Return.CdNativeJ.toMove (Tile.Construction.Return.CdNativeJ.sh c.cdWidth)
      (((-3, -4, -2) : Tile.Construction.Passes.Out.BtermLiftJ.Pt), .role (.c 0)))

theorem ret_moves_exit_eq (c : ReceiverContext code) :
    c.retMoves hcode hseed ++ [retExit (hcode := hcode) (hseed := hseed) c] =
      (Tile.Construction.Return.RetNativeJ.retRoute c.retWidth c.height).map fun a =>
        ((c.retFrame hcode hseed).ρ a.1, Tile.Construction.Return.RetResidue.fS 2 c.side a.2) := by
  simp only [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR,
      Tile.Construction.Return.RetNativeJ.retRoute,
    List.map_append, List.map_cons, List.map_nil]
  rfl

/-- RET leaves C′ unplaced, and CD owns that exact same full-tile boundary entry. -/
theorem ret_exit_eq_cd_first (c : ReceiverContext code) :
    retExit (hcode := hcode) (hseed := hseed) c =
      cdFirst (hcode := hcode) (hseed := hseed) c := by
  apply Prod.ext
  · change (c.retFrame hcode hseed).ρ
        (Tile.Construction.Return.Generated.cellPos
            Tile.Construction.Return.Generated.cprimeIn.cell) =
      (c.retFrame hcode hseed).ρ (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
          c.cdWidth)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (((-3, -4, -2) :
            Tile.Construction.Passes.Out.BtermLiftJ.Pt) + Tile.Construction.Return.CdNativeJ.sh
            c.cdWidth)))
    rw [Tile.Construction.Return.CdNativeJ.cdOff_first]
  · dsimp only [retExit, cdFirst, Tile.Construction.Return.CdNativeJ.mapM,
      Tile.Construction.Return.CdNativeJ.toMove]
    rw [show Tile.Construction.Return.CdNativeJ.tileOf (.role (.c 0)) =
        Tile.Construction.Labels.CDprime.sourceFaces (.c 0) from rfl,
      Tile.Construction.Native.CD.nativeCd_eq_repaired,
      Tile.Construction.Return.CdInstalledRepair.fCS'_role
          Tile.Construction.Native.CD.start_shape92,
      Tile.Construction.Return.CdInstalledRepair.fS_cprime_eq_fN
          Tile.Construction.Native.CD.start_shape92,
      Tile.Construction.Return.CdInstalledRepair.fN_cprime]

theorem cd_moves_eq (c : ReceiverContext code) :
    c.cdMoves hcode hseed = (Tile.Construction.Return.CdNativeJ.routeM c.cdWidth).map fun a =>
      (c.cdPlace hcode hseed a.1, Tile.Construction.Native.BoardS.nativeCd c.side a.2) := by
  rw [ReceiverContext.cdMoves, Tile.Construction.Return.CdNativeJ.cdFullJ]
  simp only [Tile.Construction.Return.CdNativeJ.cdSchedJ, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, Function.comp_def]
  rw [Tile.Construction.Return.CdNativeJ.routeM_eq, List.map_append]
  simp only [Tile.Construction.Return.CdNativeJ.routeJ, Tile.Construction.Return.CdNativeJ.gateJ,
      List.map_map]
  rfl

theorem cd_moves_cons (c : ReceiverContext code) :
    ∃ rest, c.cdMoves hcode hseed = cdFirst (hcode := hcode) (hseed := hseed) c :: rest := by
  rw [cd_moves_eq]
  unfold Tile.Construction.Return.CdNativeJ.routeM
  rw [Tile.Construction.Return.CdNativeJ.headPiece_cons]
  exact ⟨_, rfl⟩

def cdGate (c : ReceiverContext code) : PhysicalMove 3 String :=
  (c.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 0),
    Tile.Construction.Frames.FrozenBgateSides.key c.side 2)

theorem cd_moves_last (c : ReceiverContext code) :
    ∃ rest, c.cdMoves hcode hseed =
      rest ++ [cdGate (hcode := hcode) (hseed := hseed) c] := by
  rw [cd_moves_eq, Tile.Construction.Return.CdNativeJ.routeM_eq, List.map_append]
  refine ⟨_, congrArg (List.append _) ?_⟩
  simp only [List.map_cons, List.map_nil]
  congr 1

/-- The installed side gate launches the context's even SELECT header LU. -/
theorem gate_lu (c : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed c lu) :
    Shared (cdGate (hcode := hcode) (hseed := hseed) c) (lu.position, lu.tile) := by
  refine ⟨Tile.Construction.Race.Race55Source.zm, ?_,
      Tile.Construction.Return.CdInstalledRepair.gateLaunch c.side, ?_, ?_⟩
  · change Position.translate Tile.Construction.Race.Race55Source.zm.step lu.position =
      c.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 0)
    rw [Tile.Construction.Progress.PreEntryDeep.lu_position c lu hlu]
    have ht := cd_place_step (hcode := hcode) (hseed := hseed)
      c (Tile.Checker.TreeStock.pos (-1) 1 1) Tile.Construction.Race.Race55Source.zm
    have hz : Tile.Construction.Return.RetNativeJ.rotD 2 c.side
        Tile.Construction.Race.Race55Source.zm = Tile.Construction.Race.Race55Source.zm := by
      generalize c.side = s
      fin_cases s <;> rfl
    rw [hz] at ht
    have hlocal : Position.translate Tile.Construction.Race.Race55Source.zm.step
        (Tile.Checker.TreeStock.pos (-1) 1 1) =
        Tile.Checker.TreeStock.pos (-1) 1 0 := by
      funext a
      fin_cases a <;> decide
    rw [hlocal] at ht
    exact ht.symm
  · change lu.tile Tile.Construction.Race.Race55Source.zm =
      some (Tile.Construction.Return.CdInstalledRepair.gateLaunch c.side)
    rw [Tile.Construction.Select.EntryRoot.entry_tile lu hlu.2.2.1 hlu.2.2.2.2.1 hlu.2.2.2.2.2,
      hlu.2.1]
    change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        c.selectSide)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell c.selectSide
          (false, l))
        ((Tile.Construction.Family.Select.evenData c.selectSide).luTile 3))
            Tile.Construction.Race.Race55Source.zm =
      some (Tile.Construction.Return.CdInstalledRepair.gateLaunch c.side)
    have hz : ∀ d : Fin 4, (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d).val)).symm Tile.Construction.Race.Race55Source.zm =
            Tile.Construction.Race.Race55Source.zm := by
      intro d
      fin_cases d <;> rfl
    have hraw : ∀ d : Fin 4, (Tile.Construction.Family.Select.evenData d).luTile 3
        Tile.Construction.Race.Race55Source.zm =
        some (5, [3]) := by
      intro d
      fin_cases d <;> rfl
    rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply, hraw]
    simp only [Option.map_some]
    rw [Tile.Construction.Select.StoreSpelling.launch3_exact]
    unfold ReceiverContext.selectSide
    generalize c.side = s
    fin_cases s <;> decide +kernel
  · change Tile.Construction.Frames.FrozenBgateSides.key c.side 2
      Tile.Construction.Race.Race55Source.zp =
      some (Tile.Construction.Return.CdInstalledRepair.gateLaunch c.side)
    have hg := Tile.Construction.Return.CdInstalledRepair.gate_face c.side
        Tile.Construction.Race.Race55Source.zp
    have hz : Tile.Construction.Return.RetNativeJ.rotD 2 c.side
        Tile.Construction.Race.Race55Source.zp = Tile.Construction.Race.Race55Source.zp := by
      generalize c.side = s
      fin_cases s <;> rfl
    rw [hz] at hg
    exact hg

/-- The aggregate seam map changes only the six deleted keys. -/
theorem seam_fixed_of_keep (t : PhysicalTile 3 String)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t = t := by
  have hn : ∀ (j : Fin 4), j ≠ 2 → ∀ p, t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j hj p ht
    exact hkeep ((Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mpr ⟨j, p, hj, ht⟩)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 3 t (hn 3 (by decide) true)
      (hn 3 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 1 t (hn 1 (by decide) true)
        (hn 1 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 0 t (hn 0 (by decide) true)
        (hn 0 (by decide) false)]

/-- A retained non-F source-family tile survives both installed repairs. -/
theorem family_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {t : PhysicalTile 3 String} (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have h := Tile.Construction.Intake.Stock.seam_mem_star hf ht
  rw [seam_fixed_of_keep t hkeep] at h
  exact h

/-- Repaired RET source tiles remain in their non-F RET or RET_SIDE family. -/
theorem repaired_mem_star (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t))) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  classical
  by_cases hs : s = 0
  · subst s
    apply family_mem_star (f := .ret 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 t ∈ (Tile.Construction.Return.Side.retFamily
        2).stock
    rw [Tile.Construction.Return.Side.frameStockCert.ret]
    apply Finset.mem_image_of_mem
    rw [Tile.Construction.Return.SourceDecomposition.base_stock]
    exact Finset.mem_union_right _ ht
  · have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    let k : Fin 3 := ⟨s.val - 1, by omega⟩
    have hk : Tile.Construction.Return.Side.sideOfId k = s := by
      apply Fin.ext
      change (s.val - 1) + 1 = s.val
      omega
    apply family_mem_star (f := .retSide k 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s
        t) ∈
      (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId k) 2).stock
    rw [hk]
    apply (Tile.Construction.Return.Side.sideFamily_mem_iff s 2 _).mpr
    exact ⟨t, ht, by simp only [Tile.Construction.Return.RetNativeJ.sideImg, if_neg hs]⟩

/-- A source receiver of a RET template face survives in the fixed S* stock. -/
theorem ret_receiver_mem_star (s : Fin 4) (i : Fin 305) {r : Nat}
    (hr : r ∈ Tile.Construction.Return.RetNativeJ.retRows) {e : Direction 3}
    {g : Tile.Construction.Return.Generated.Label}
    (hu : Tile.Construction.Return.Generated.inventoryTileAt r e = some g)
    (ht : Tile.Construction.Return.Generated.inventoryTileAt i.val e.opposite = some g) :
    Tile.Construction.Return.RetResidue.fS 2 s (Tile.Construction.Return.Generated.inventoryTileAt
        i.val) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hface : Tile.Construction.Return.RetResidue.fS 2 s
      (Tile.Construction.Return.Generated.inventoryTileAt i.val)
      (Tile.Construction.Return.RetNativeJ.rotD 2 s e.opposite) =
          some (Tile.Construction.Return.RetLabels.spellL s g) := by
    rw [Tile.Construction.Return.RetRows.fS_face s i.isLt, ht]
    rfl
  rw [Tile.Construction.Return.RetLabels.spellL_eq] at hface
  have hkeep := Tile.Construction.Return.RetRows.not_delete6_of_frame2 _ _ _ hface
  rcases Tile.Construction.Return.RetRows.row_class i with hst | h199 | hw | hc | hd | h72 | ho
  · obtain ⟨en, hen, hrow⟩ := List.mem_map.mp hst
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hen
    have hk' : k < 92 := by rw [Tile.Construction.Return.RetRows.startT_length] at hk; exact hk
    have hsr : Tile.Construction.Return.RetRows.startRow ⟨k, hk'⟩ = i.val := by
      rw [Tile.Construction.Return.RetRows.startRow_eq]
      simp only [hek]
      exact hrow
    rw [← hsr, Tile.Construction.Return.RetRows.fS_start]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · rw [h199, Tile.Construction.Return.RetRows.fS_ain0]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · by_cases h199 : i.val = 199
    · rw [h199, Tile.Construction.Return.RetRows.fS_ain0]
      exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
    · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
        Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
        by simp [hw]
      rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
          (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
        at hkeep ⊢
      exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
      Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
      by simp [hc]
    have h199 : i.val ≠ 199 := Tile.Construction.Return.RetInstalled.realCD_ne_ain0 i (by simp [hc])
    rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
        (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
      Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
      by simp [hd]
    have h199 : i.val ≠ 199 := Tile.Construction.Return.RetInstalled.realCD_ne_ain0 i (by simp [hd])
    rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
        (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · rw [h72, Tile.Construction.Return.RetRows.fS_claim]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · exfalso
    obtain ⟨h1, -, h289⟩ := Tile.Construction.Return.RetRows.ret_faces r hr e
    rcases Tile.Construction.Return.RetRows.others_faces i ho e.opposite with h0 | h0 | h0
    · rw [h0] at ht; cases ht
    · rw [h0] at ht
      exact h1 (hu.trans ht.symm)
    · rw [h0] at ht
      exact h289 (hu.trans ht.symm)

/-- Every nonfirst RET reference entry is an installed receiver of the preceding template. -/
theorem ret_successor_mem_star (s : Fin 4) (n m k : Nat)
    (hk : k + 1 < (Tile.Construction.Return.RetNativeJ.retRoute n m).length) :
    Tile.Construction.Return.RetResidue.fS 2 s ((Tile.Construction.Return.RetNativeJ.retRoute n
        m)[k + 1]'hk).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  obtain ⟨e, -, g, hchild, hparent⟩ :=
    List.isChain_iff_getElem.mp (ret_reference_chain n m) k hk
  have hkp : k < (Tile.Construction.Return.WinnerReturnForced.mv
      (Tile.Construction.Return.WinnerReturnForced.walk n m)).length := by
    simp only [Tile.Construction.Return.RetNativeJ.retRoute, List.length_append,
        List.length_singleton] at hk
    omega
  have hparent_mem : (Tile.Construction.Return.RetNativeJ.retRoute n m)[k]'(by omega) ∈
      Tile.Construction.Return.WinnerReturnForced.mv
          (Tile.Construction.Return.WinnerReturnForced.walk n m) := by
    have he : (Tile.Construction.Return.RetNativeJ.retRoute n m)[k]'(by omega) =
        (Tile.Construction.Return.WinnerReturnForced.mv
            (Tile.Construction.Return.WinnerReturnForced.walk n m))[k]'hkp :=
      List.getElem_append_left hkp
    rw [he]
    exact List.getElem_mem hkp
  obtain ⟨en, hen, he⟩ := List.mem_map.mp hparent_mem
  rw [← he] at hparent
  obtain ⟨i, hi, ht⟩ :=
    (Tile.Construction.Return.Generated.tileSet_inventory_iff
      ((Tile.Construction.Return.RetNativeJ.retRoute n m)[k + 1]'hk).2).mp
        (ret_reference_mem n m _ (List.getElem_mem hk))
  rw [← ht] at hchild ⊢
  exact ret_receiver_mem_star s ⟨i, hi⟩ (Tile.Construction.Return.RetNativeJ.walk_row n m en hen)
    hparent (by simpa only [Direction.opposite_opposite] using hchild)

/-- All RET reference-route tiles, including its unplaced C′ successor, survive in S*. -/
theorem ret_reference_stock (s : Fin 4) (n m : Nat) :
    ∀ a ∈ Tile.Construction.Return.RetNativeJ.retRoute n m,
      Tile.Construction.Return.RetResidue.fS 2 s a.2 ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  cases k with
  | zero =>
    simp only [Tile.Construction.Return.RetNativeJ.retRoute,
        Tile.Construction.Return.WinnerReturnForced.mv,
        Tile.Construction.Return.WinnerReturnForced.walk_cons',
      List.map_cons, List.cons_append, List.getElem_cons_zero]
    change Tile.Construction.Return.RetResidue.fS 2 s
      (Tile.Construction.Return.Generated.inventoryTileAt
          Tile.Construction.Return.WinnerReturnForced.startHead.row) ∈ _
    rw [Tile.Construction.Return.RetResidue.startSeamS]
    exact Tile.Construction.Intake.Stock.race_mem_star s (.start 0) (fun _ h => by cases h)
  | succ k => exact ret_successor_mem_star s n m k hk

theorem ret_moves_stock (c : ReceiverContext code) :
    ∀ a ∈ c.retMoves hcode hseed, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hbr : b ∈ Tile.Construction.Return.RetNativeJ.retRoute c.retWidth c.height :=
    List.mem_append_left _ hb
  dsimp only [Tile.Construction.Passes.Choice.mapMoveR]
  exact ret_reference_stock c.side c.retWidth c.height b hbr

/-- The actual BOARD CD renderer retains its native role, KONN and gate tiles. -/
theorem cd_rt_stock (s : Fin 4) (a : Tile.Construction.Return.CdNativeJ.RT) :
    Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Return.CdNativeJ.tileOf a) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hkeep := Tile.Construction.Return.CdInstalledRepair.native_rt_not_delete6
      Tile.Construction.Native.CD.start_shape92 s a
  rw [Tile.Construction.Native.CD.nativeCd_eq_repaired]
  cases a with
  | role r =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
      (Tile.Construction.Labels.CDprime.sourceFaces r) ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        (Tile.Construction.Labels.CDprime.sourceFaces r)) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_role
        Tile.Construction.Native.CD.start_shape92,
      ← Tile.Construction.Return.CdInstalledRepair.fN_role] at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.CdInstalledRepair.repaired_role_mem r)
        hkeep
  | konn =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        Tile.Construction.Return.CdNativeJ.konnTile ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
          Tile.Construction.Return.CdNativeJ.konnTile) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_konn] at hkeep ⊢
    exact repaired_mem_star s _ Tile.Construction.Return.CdInstalledRepair.repaired_konn_mem hkeep
  | gate =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        Tile.Construction.Return.CdNativeJ.gateTile ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
          Tile.Construction.Return.CdNativeJ.gateTile) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_gate] at hkeep ⊢
    apply family_mem_star (f := .bgateSide s 2) trivial _ hkeep
    change Tile.Construction.Frames.FrozenBgateSides.key s 2 ∈
        (Tile.Construction.Frames.FrozenBgateSides.family s 2).stock
    rw [Tile.Construction.Frames.FrozenBgateSides.stock_family]
    exact Finset.mem_singleton_self _

theorem cd_moves_stock (c : ReceiverContext code) :
    ∀ a ∈ c.cdMoves hcode hseed, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [cd_moves_eq] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hm := cd_reference_mem c.cdWidth b hb
  change b.2 ∈ (Finset.univ : Finset Tile.Construction.Return.CdNativeJ.RT).image
      Tile.Construction.Return.CdNativeJ.tileOf at hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  rw [← hr]
  exact cd_rt_stock c.side r

/-- Normalize the existing role list to its actual physical source schedules. -/
theorem script_eq (c : ReceiverContext code) (lu : SelectStationRole) :
    preEntryScript hcode hseed c lu = (c.centre hcode hseed, c.claimTile) ::
      (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
  unfold preEntryScript preEntryRoles
  simp only [List.map_cons, List.map_append]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    (fun i => ReceiverRole.ret i) ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    (fun i => ReceiverRole.cd i) ReceiverRole.move (fun _ => rfl)]
  rfl

/-- Claim, RET, CD and LU are one forward shared-label chain. -/
theorem script_chain (c : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed c lu) :
    List.IsChain Shared (preEntryScript hcode hseed c lu) := by
  have hret : List.IsChain Shared
      (c.retMoves hcode hseed ++ [cdFirst (hcode := hcode) (hseed := hseed) c]) := by
    rw [← ret_exit_eq_cd_first, ret_moves_exit_eq]
    exact ret_placed_chain c
  have hcd : List.IsChain Shared (c.cdMoves hcode hseed) := by
    rw [cd_moves_eq]
    exact cd_placed_chain c
  have hcdlu : List.IsChain Shared (c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
    obtain ⟨body, hb⟩ := cd_moves_last c
    rw [hb] at hcd ⊢
    simpa only [List.append_assoc, List.singleton_append] using
      chain_splice body (cdGate (hcode := hcode) (hseed := hseed) c)
        [(lu.position, lu.tile)] hcd
        (List.isChain_cons_cons.mpr ⟨gate_lu c lu hlu, List.isChain_singleton _⟩)
  have hbody : List.IsChain Shared
      (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
    obtain ⟨rest, hr⟩ := cd_moves_cons c
    have hc : List.IsChain Shared
        (cdFirst (hcode := hcode) (hseed := hseed) c :: (rest ++ [(lu.position, lu.tile)])) := by
      simpa only [hr, List.cons_append] using hcdlu
    simpa only [hr, List.append_assoc, List.cons_append] using
      chain_splice (c.retMoves hcode hseed)
        (cdFirst (hcode := hcode) (hseed := hseed) c)
        (rest ++ [(lu.position, lu.tile)]) hret hc
  rw [script_eq]
  obtain ⟨rest, hr⟩ := ret_moves_cons c
  rw [hr] at hbody ⊢
  simp only [List.cons_append] at hbody ⊢
  exact List.isChain_cons_cons.mpr ⟨claim_ret_first c, hbody⟩

theorem script_stock (c : ReceiverContext code) (lu : SelectStationRole) :
    ∀ a ∈ preEntryScript hcode hseed c lu,
      a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [script_eq] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Tile.Construction.Intake.Stock.claim_mem_star c
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact ret_moves_stock c a ha
      · exact cd_moves_stock c a ha
    · rw [List.mem_singleton.mp ha]
      exact Tile.Construction.Progress.CaseEntrySf.station_mem_stock lu

/-- Every nonfirst entry uses the preceding shared-label entry as its positive parent. -/
theorem scriptParent_of_shared (script : List (PhysicalMove 3 String))
    (hc : List.IsChain Shared script) (i : Fin script.length) (hi : 0 < i.val) :
    Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed) script i := by
  have hp : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi
  have hlt : i.val - 1 < i.val := Nat.sub_lt hi Nat.zero_lt_one
  have hslt : i.val - 1 + 1 < script.length := by rw [hp]; exact i.isLt
  obtain ⟨e, he, hb⟩ := shared_link (hcode := hcode) (hseed := hseed)
    (List.isChain_iff_getElem.mp hc (i.val - 1) hslt)
  refine ⟨e, ⟨i.val - 1, lt_trans hlt i.isLt⟩, hlt, ?_, ?_⟩
  · simpa only [List.get_eq_getElem, hp] using he.symm
  · rw [Tile.Construction.Platform.Construction.simulator_temperature]
    simpa only [List.get_eq_getElem, hp] using Nat.succ_le_iff.mpr hb

/-- An authenticated claim already has the encoded final-binder input. -/
theorem claim_plan : Setting3 code hcode hseed fun _ _ _ _ _ c =>
    Nonempty (Tile.Construction.Progress.CaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed)
        c) := by
  intro st placements run raw ancestry materials child c hclaim hnosel hund
  obtain ⟨head, -, ⟨col, idx, hreg, hcol, hidx⟩, -⟩ :=
    Tile.Construction.Progress.ReceiverIdentity.receiver_head_root ancestry hclaim
  obtain ⟨p, s, hEnc, ⟨jf, hf⟩, -⟩ := Tile.Construction.Head.Binder.actualHeadHasBinder
    (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed)
    ancestry head c col idx hreg hcol hidx
  exact Tile.Construction.Progress.CaseEntrySf.SfPlan.nonempty_of_input_f c p s hEnc jf hf

/-- The first role of the produced binder path is the native SELECT entry. -/
theorem entry_of_plan (c : ReceiverContext code)
    (P : Tile.Construction.Progress.CaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∃ lu : SelectStationRole, IsEntryRole hcode hseed c lu := by
  have hc : 0 < P.take.column.val := by
    rw [P.take_column]
    unfold Tile.Construction.Select.Sites.siteBit
    omega
  obtain ⟨lu, rest, hrs, hcol, hslot⟩ :=
    Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_first P.take hc
  have hrole := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_scriptRole P lu
    (by rw [hrs]; exact List.mem_cons_self)
  exact ⟨lu, hrole.1, hrole.2.1, hrole.2.2.1, hrole.2.2.2, hcol, hslot⟩

/-- The existing M4 pre-entry residual is produced from each actual authenticated claim. -/
theorem preEntryScript : PreEntryScript code hcode hseed := by
  intro st placements run raw ancestry materials child c hclaim hnosel hund
  have hp := claim_plan st placements run raw ancestry materials child c hclaim hnosel hund
  obtain ⟨lu, hlu⟩ := entry_of_plan c (Classical.choice hp)
  exact ⟨lu, hlu, script_stock c lu, fun i hi =>
    scriptParent_of_shared _ (script_chain c lu hlu) i hi⟩

/-- The claimed receiver case now needs only the unchanged temperature-one premise. -/
theorem caseClaimNoEntry (h1 : code.temperature = 1) :
    Tile.Construction.Progress.FiniteEnvelope.CaseClaimNoEntry code hcode hseed :=
  Tile.Construction.Progress.CaseClaimNoEntry.caseClaimNoEntry_of h1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
      (Tile.Construction.Transport.SenderPrime.rootsCanonical
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    Tile.Construction.Select.Cube.selectCube preEntryScript
        Tile.Construction.Return.RetCdFunctional.retCdFunctional
    Tile.Construction.Intake.OwnIntakeCd.ownIntakeClear
        Tile.Construction.Progress.LosingIntake.losingIntakeClear
    Tile.Construction.Progress.PreEntryDeep.preEntryDeep

#print axioms preEntryScript
#print axioms caseClaimNoEntry


end
end Tile.Construction.Intake.PreEntryScript
