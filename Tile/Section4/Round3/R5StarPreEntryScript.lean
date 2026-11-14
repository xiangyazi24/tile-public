/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseEntrySf
import Tile.Section4.Round3.R5StarIntakeStock
import Tile.Section4.Round3.R5StarIntakeSites
import Tile.Section4.Round3.R5StarCaseAssembly
import Tile.Section4.Round3.R5StarOutgoingEnvelope
import Tile.Section4.Round3.RetInstalled
import Tile.Section4.Round3.CD
import Tile.Gadgets.CertifiedRouteFromRouteOK
import Tile.Section4.U4.SelectGateKinds

/-! # The prescribed claim, RET, CD and SELECT-entry script

Forward reference-route bonds are transported through the installed RET and CD face maps.
The claim supplies the first RET bond; the CD side gate supplies the final even SELECT LU.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarPreEntryScript
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarCaseClaimNoEntry
open Tile.Gadgets.CertifiedRouteFromRouteOK
noncomputable section

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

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
    R5StarIntakeChain.Link hcode hseed a b := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨e, hp, (GluePhysics.bond_pos_iff _ _ _).mpr ?_⟩
  exact ⟨l, hl, hr, R5StarIntakeChain.strength_pos l⟩

/-- Every reference RET-route tile is one of its installed source rows. -/
theorem ret_reference_mem (n m : Nat) :
    ∀ a ∈ R5RetNativeJ.retRoute n m,
      a.2 ∈ PassDriverReturnGenerated.tileSet := by
  let first := PassDriverReturnGenerated.decodeEntry
    (PassDriverReturn.atE (PassDriverReturn.aAnchor m n) PassDriverReturn.startHead)
  obtain ⟨rest, hr⟩ : ∃ rest, R5RetNativeJ.retRoute n m = first :: rest := by
    unfold R5RetNativeJ.retRoute PassDriverReturn.mv
    rw [PassDriverReturn.walk_cons']
    exact ⟨_, rfl⟩
  have hc := R5RetNativeJ.retRoute_ok n m
  rw [hr] at hc
  have hf : first.2 ∈ R5RetNativeJ.refRet.tileSet := by
    change PassDriverReturnGenerated.inventoryTileAt PassDriverReturn.startHead.row ∈
      PassDriverReturnGenerated.tileSet
    exact PassDriverReturnGenerated.inventoryTileAt_mem _ (by decide)
  have hm := routeOK_tiles_mem R5RetNativeJ.refRet PassDriverReturnGenerated.portIndex
    (by rw [R5RetNativeJ.refRet_tileSet]; exact PassDriverReturnGenerated.portIndex_check)
    _ first rest hf hc
  rw [hr]
  exact hm

/-- The receiver RET reference certificate supplies all forward shared faces. -/
theorem ret_reference_chain (n m : Nat) :
    List.IsChain Shared (R5RetNativeJ.retRoute n m) :=
  shared_of_routeOK R5RetNativeJ.refRet PassDriverReturnGenerated.portIndex
    (by rw [R5RetNativeJ.refRet_tileSet]; exact PassDriverReturnGenerated.portIndex_check)
    _ _ (R5RetNativeJ.retRoute_ok n m)

/-- The actual repaired RET spelling preserves its complete forward chain, including C′. -/
theorem ret_placed_chain (c : ReceiverContext code) :
    List.IsChain Shared ((R5RetNativeJ.retRoute c.retWidth c.height).map fun a =>
      ((c.retFrame hcode hseed).ρ a.1, R5RetResidue.fS 2 c.side a.2)) := by
  refine shared_chain_map (c.retFrame hcode hseed).ρ (R5RetNativeJ.rotD 2 c.side)
    (R5RetResidue.fS 2 c.side) (RetLabels.spellL c.side)
    (c.retFrame hcode hseed).step (R5CdInstalledRepair.rotD_opposite c.side)
    _ (ret_reference_chain c.retWidth c.height) ?_
  intro a ha e l hl
  obtain ⟨i, hi, ht⟩ :=
    (PassDriverReturnGenerated.tileSet_inventory_iff a.2).mp
      (ret_reference_mem c.retWidth c.height a ha)
  rw [← ht, RetRows.fS_face c.side hi]
  rw [← ht] at hl
  rw [hl]
  rfl

/-- The installed RET schedule begins immediately above its own claim. -/
theorem ret_moves_cons (c : ReceiverContext code) :
    ∃ rest, c.retMoves hcode hseed =
      (Position.translate Race55Source.zp.step (c.centre hcode hseed),
        R5NativeRetLaunch.startTile 2 c.side) :: rest := by
  rw [ReceiverContext.retMoves, R5RetNativeJ.schedR, PassDriverReturn.walk_cons']
  simp only [PassDriverReturn.mv, List.map_cons]
  refine ⟨_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  change ((R5RetNativeJ.retFrame (c.centre hcode hseed) 2 c.side c.retWidth c.height).ρ
      (PassDriverReturnGenerated.cellPos
        (PassDriverReturn.atE (PassDriverReturn.aAnchor c.height c.retWidth)
          PassDriverReturn.startHead).cell),
      R5RetResidue.fS 2 c.side
        (PassDriverReturnGenerated.inventoryTileAt PassDriverReturn.startHead.row)) = _
  rw [R5RetNativeJ.retFrame_start, R5RetResidue.startSeamS]

/-- The claim and the first installed RET tile share the vertical climb label. -/
theorem claim_ret_first (c : ReceiverContext code) :
    Shared (c.centre hcode hseed, c.claimTile)
      (Position.translate Race55Source.zp.step (c.centre hcode hseed),
        R5NativeRetLaunch.startTile 2 c.side) := by
  refine ⟨Race55Source.zm, ?_,
    FrozenFrames.label 2 (Race55Source.spell (c.side, .climb)),
    R5NativeRetLaunch.start_down 2 c.side, ?_⟩
  · exact nbr_nbr_opposite (c.centre hcode hseed) Race55Source.zp
  · exact R5CommonRaceSourceDecoder.framedClaim_launch 2 c.side

/-- The receiver's CD placement carries neighbours by RET's same direction map. -/
theorem cd_place_step (c : ReceiverContext code) (p : Position 3) (e : Direction 3) :
    c.cdPlace hcode hseed (Position.translate e.step p) =
      Position.translate (R5RetNativeJ.rotD 2 c.side e).step (c.cdPlace hcode hseed p) := by
  unfold ReceiverContext.cdPlace
  have ht : Position.translate (R5CdNativeJ.cdOff c.cdWidth) (Position.translate e.step p) =
      Position.translate e.step (Position.translate (R5CdNativeJ.cdOff c.cdWidth) p) := by
    simp only [Position.translate]
    abel
  rw [ht]
  exact (c.retFrame hcode hseed).step _ e

/-- Every CD route tile is a member of the small reference stock. -/
theorem cd_reference_mem (k : Nat) :
    ∀ a ∈ R5CdNativeJ.routeM k, a.2 ∈ R5CdNativeJ.refSys.tileSet := by
  let first := R5CdNativeJ.toMove (R5CdNativeJ.sh k)
    (((-3, -4, -2) : R5OutBtermLiftJ.Pt), .role (.c 0))
  obtain ⟨rest, hr⟩ : ∃ rest, R5CdNativeJ.routeM k = first :: rest := by
    unfold R5CdNativeJ.routeM
    rw [R5CdNativeJ.headPiece_cons]
    exact ⟨_, rfl⟩
  have hc := R5CdNativeJ.routeOK_ref k
  rw [hr] at hc
  exact fun a ha => routeOK_tiles_mem R5CdNativeJ.refSys
    (canonicalIndex R5CdNativeJ.refSys.tileSet) (canonicalIndex_checkB _) _ first rest
    (R5CdNativeJ.tileOf_mem (.role (.c 0))) hc a (by rwa [← hr])

/-- The CD reference certificate supplies its forward shared faces, including the gate. -/
theorem cd_reference_chain (k : Nat) : List.IsChain Shared (R5CdNativeJ.routeM k) :=
  shared_of_routeOK R5CdNativeJ.refSys (canonicalIndex R5CdNativeJ.refSys.tileSet)
    (canonicalIndex_checkB _) _ _ (R5CdNativeJ.routeOK_ref k)

/-- The actual BOARD map preserves the complete CD chain, including its patched gate. -/
theorem cd_placed_chain (c : ReceiverContext code) :
    List.IsChain Shared ((R5CdNativeJ.routeM c.cdWidth).map fun a =>
      (c.cdPlace hcode hseed a.1, R5NativeBoardS.nativeCd c.side a.2)) := by
  refine shared_chain_map (c.cdPlace hcode hseed) (R5RetNativeJ.rotD 2 c.side)
    (R5NativeBoardS.nativeCd c.side) (R5CdInstalledRepair.cdLabel c.side)
    (cd_place_step c) (R5CdInstalledRepair.rotD_opposite c.side)
    _ (cd_reference_chain c.cdWidth) ?_
  intro a ha e l hl
  have hm := cd_reference_mem c.cdWidth a ha
  change a.2 ∈ (Finset.univ : Finset R5CdNativeJ.RT).image R5CdNativeJ.tileOf at hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  rw [← hr] at hl ⊢
  exact (CD.native_hit_board c.side r e l).mpr hl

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
      (PassDriverReturnGenerated.cellPos PassDriverReturnGenerated.cprimeIn.cell),
    R5RetResidue.fS 2 c.side
      (PassDriverReturnGenerated.inventoryTileAt PassDriverReturnGenerated.cprimeIn.row))

def cdFirst (c : ReceiverContext code) : PhysicalMove 3 String :=
  R5CdNativeJ.mapM (c.cdPlace hcode hseed) (R5NativeBoardS.nativeCd c.side)
    (R5CdNativeJ.toMove (R5CdNativeJ.sh c.cdWidth)
      (((-3, -4, -2) : R5OutBtermLiftJ.Pt), .role (.c 0)))

theorem ret_moves_exit_eq (c : ReceiverContext code) :
    c.retMoves hcode hseed ++ [retExit (hcode := hcode) (hseed := hseed) c] =
      (R5RetNativeJ.retRoute c.retWidth c.height).map fun a =>
        ((c.retFrame hcode hseed).ρ a.1, R5RetResidue.fS 2 c.side a.2) := by
  simp only [ReceiverContext.retMoves, R5RetNativeJ.schedR, R5RetNativeJ.retRoute,
    List.map_append, List.map_cons, List.map_nil]
  rfl

/-- RET leaves C′ unplaced, and CD owns that exact same full-tile boundary entry. -/
theorem ret_exit_eq_cd_first (c : ReceiverContext code) :
    retExit (hcode := hcode) (hseed := hseed) c =
      cdFirst (hcode := hcode) (hseed := hseed) c := by
  apply Prod.ext
  · change (c.retFrame hcode hseed).ρ
        (PassDriverReturnGenerated.cellPos PassDriverReturnGenerated.cprimeIn.cell) =
      (c.retFrame hcode hseed).ρ (Position.translate (R5CdNativeJ.cdOff c.cdWidth)
        (R5OutBtermLiftJ.P (((-3, -4, -2) : R5OutBtermLiftJ.Pt) + R5CdNativeJ.sh c.cdWidth)))
    rw [R5CdNativeJ.cdOff_first]
  · dsimp only [retExit, cdFirst, R5CdNativeJ.mapM, R5CdNativeJ.toMove]
    rw [show R5CdNativeJ.tileOf (.role (.c 0)) = CDprimeStructural.sourceFaces (.c 0) from rfl,
      CD.nativeCd_eq_repaired,
      R5CdInstalledRepair.fCS'_role CD.start_shape92,
      R5CdInstalledRepair.fS_cprime_eq_fN CD.start_shape92,
      R5CdInstalledRepair.fN_cprime]

theorem cd_moves_eq (c : ReceiverContext code) :
    c.cdMoves hcode hseed = (R5CdNativeJ.routeM c.cdWidth).map fun a =>
      (c.cdPlace hcode hseed a.1, R5NativeBoardS.nativeCd c.side a.2) := by
  rw [ReceiverContext.cdMoves, R5CdNativeJ.cdFullJ]
  simp only [R5CdNativeJ.cdSchedJ, List.map_append, List.map_map, List.map_cons,
    List.map_nil, Function.comp_def]
  rw [R5CdNativeJ.routeM_eq, List.map_append]
  simp only [R5CdNativeJ.routeJ, R5CdNativeJ.gateJ, List.map_map]
  rfl

theorem cd_moves_cons (c : ReceiverContext code) :
    ∃ rest, c.cdMoves hcode hseed = cdFirst (hcode := hcode) (hseed := hseed) c :: rest := by
  rw [cd_moves_eq]
  unfold R5CdNativeJ.routeM
  rw [R5CdNativeJ.headPiece_cons]
  exact ⟨_, rfl⟩

def cdGate (c : ReceiverContext code) : PhysicalMove 3 String :=
  (c.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 0),
    FrozenBgateSideFrames.key c.side 2)

theorem cd_moves_last (c : ReceiverContext code) :
    ∃ rest, c.cdMoves hcode hseed =
      rest ++ [cdGate (hcode := hcode) (hseed := hseed) c] := by
  rw [cd_moves_eq, R5CdNativeJ.routeM_eq, List.map_append]
  refine ⟨_, congrArg (List.append _) ?_⟩
  simp only [List.map_cons, List.map_nil]
  congr 1

/-- The installed side gate launches the context's even SELECT header LU. -/
theorem gate_lu (c : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed c lu) :
    Shared (cdGate (hcode := hcode) (hseed := hseed) c) (lu.position, lu.tile) := by
  refine ⟨Race55Source.zm, ?_, R5CdInstalledRepair.gateLaunch c.side, ?_, ?_⟩
  · change Position.translate Race55Source.zm.step lu.position =
      c.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 0)
    rw [R5StarPreEntryDeep.lu_position c lu hlu]
    have ht := cd_place_step (hcode := hcode) (hseed := hseed)
      c (Tile.Checker.TreeStock.pos (-1) 1 1) Race55Source.zm
    have hz : R5RetNativeJ.rotD 2 c.side Race55Source.zm = Race55Source.zm := by
      generalize c.side = s
      fin_cases s <;> rfl
    rw [hz] at ht
    have hlocal : Position.translate Race55Source.zm.step (Tile.Checker.TreeStock.pos (-1) 1 1) =
        Tile.Checker.TreeStock.pos (-1) 1 0 := by
      funext a
      fin_cases a <;> decide
    rw [hlocal] at ht
    exact ht.symm
  · change lu.tile Race55Source.zm = some (R5CdInstalledRepair.gateLaunch c.side)
    rw [R5StarSelectEntryRoot.entry_tile lu hlu.2.2.1 hlu.2.2.2.2.1 hlu.2.2.2.2.2,
      hlu.2.1]
    change FrozenFrames.tile (CBPElbow.cbpFrameIndex c.selectSide)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell c.selectSide (false, l))
        ((FamilySelect.evenData c.selectSide).luTile 3)) Race55Source.zm =
      some (R5CdInstalledRepair.gateLaunch c.side)
    have hz : ∀ d : Fin 4, (FrameAction.dirPerm
        (QT.rhoPow (CBPElbow.cbpFrameIndex d).val)).symm Race55Source.zm = Race55Source.zm := by
      intro d
      fin_cases d <;> rfl
    have hraw : ∀ d : Fin 4, (FamilySelect.evenData d).luTile 3 Race55Source.zm =
        some (5, [3]) := by
      intro d
      fin_cases d <;> rfl
    rw [FrozenFrames.tile_apply, hz, GlueLift.liftTile_apply, hraw]
    simp only [Option.map_some]
    rw [SelectStoreSpelling.launch3_exact]
    unfold ReceiverContext.selectSide
    generalize c.side = s
    fin_cases s <;> decide +kernel
  · change FrozenBgateSideFrames.key c.side 2 Race55Source.zp =
      some (R5CdInstalledRepair.gateLaunch c.side)
    have hg := R5CdInstalledRepair.gate_face c.side Race55Source.zp
    have hz : R5RetNativeJ.rotD 2 c.side Race55Source.zp = Race55Source.zp := by
      generalize c.side = s
      fin_cases s <;> rfl
    rw [hz] at hg
    exact hg

/-- The aggregate seam map changes only the six deleted keys. -/
theorem seam_fixed_of_keep (t : PhysicalTile 3 String)
    (hkeep : ¬ P5ForkReplacementDesign.Delete6 t) : P5SeamRepair.seamRepairAll t = t := by
  have hn : ∀ (j : Fin 4), j ≠ 2 → ∀ p, t ≠ P5ForkReplacementDesign.oldFork j p := by
    intro j hj p ht
    exact hkeep ((P5SeamRepair.delete6_iff t).mpr ⟨j, p, hj, ht⟩)
  unfold P5SeamRepair.seamRepairAll
  rw [P5SeamRepair.seamRepair_of_ne 3 t (hn 3 (by decide) true) (hn 3 (by decide) false),
    P5SeamRepair.seamRepair_of_ne 1 t (hn 1 (by decide) true) (hn 1 (by decide) false),
    P5SeamRepair.seamRepair_of_ne 0 t (hn 0 (by decide) true) (hn 0 (by decide) false)]

/-- A retained non-F source-family tile survives both installed repairs. -/
theorem family_mem_star {f : R5Inventory.Fam} (hf : DelayDepositOldBoundary.NonF f)
    {t : PhysicalTile 3 String} (ht : t ∈ (R5Inventory.r5Inventory.family f).stock)
    (hkeep : ¬ P5ForkReplacementDesign.Delete6 t) :
    t ∈ DelayDepositRepairStock.starInventory.stock := by
  have h := R5StarIntakeStock.seam_mem_star hf ht
  rw [seam_fixed_of_keep t hkeep] at h
  exact h

/-- Repaired RET source tiles remain in their non-F RET or RET_SIDE family. -/
theorem repaired_mem_star (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ ReturnStructural.repair194.stock)
    (hkeep : ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile 2 (R5RetNativeJ.sideImg s t))) :
    FrozenFrames.tile 2 (R5RetNativeJ.sideImg s t) ∈
      DelayDepositRepairStock.starInventory.stock := by
  classical
  by_cases hs : s = 0
  · subst s
    apply family_mem_star (f := .ret 2) trivial _ hkeep
    change FrozenFrames.tile 2 t ∈ (ReturnSideStructural.retFamily 2).stock
    rw [ReturnSideStructural.frameStockCert.ret]
    apply Finset.mem_image_of_mem
    rw [ReturnStructural.base_stock]
    exact Finset.mem_union_right _ ht
  · have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    let k : Fin 3 := ⟨s.val - 1, by omega⟩
    have hk : ReturnSideStructural.sideOfId k = s := by
      apply Fin.ext
      change (s.val - 1) + 1 = s.val
      omega
    apply family_mem_star (f := .retSide k 2) trivial _ hkeep
    change FrozenFrames.tile 2 (R5RetNativeJ.sideImg s t) ∈
      (ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId k) 2).stock
    rw [hk]
    apply (ReturnSideStructural.sideFamily_mem_iff s 2 _).mpr
    exact ⟨t, ht, by simp only [R5RetNativeJ.sideImg, if_neg hs]⟩

/-- A source receiver of a RET template face survives in the fixed S* stock. -/
theorem ret_receiver_mem_star (s : Fin 4) (i : Fin 305) {r : Nat}
    (hr : r ∈ R5RetNativeJ.retRows) {e : Direction 3}
    {g : PassDriverReturnGenerated.Label}
    (hu : PassDriverReturnGenerated.inventoryTileAt r e = some g)
    (ht : PassDriverReturnGenerated.inventoryTileAt i.val e.opposite = some g) :
    R5RetResidue.fS 2 s (PassDriverReturnGenerated.inventoryTileAt i.val) ∈
      DelayDepositRepairStock.starInventory.stock := by
  have hface : R5RetResidue.fS 2 s (PassDriverReturnGenerated.inventoryTileAt i.val)
      (R5RetNativeJ.rotD 2 s e.opposite) = some (RetLabels.spellL s g) := by
    rw [RetRows.fS_face s i.isLt, ht]
    rfl
  rw [RetLabels.spellL_eq] at hface
  have hkeep := RetRows.not_delete6_of_frame2 _ _ _ hface
  rcases RetRows.row_class i with hst | h199 | hw | hc | hd | h72 | ho
  · obtain ⟨en, hen, hrow⟩ := List.mem_map.mp hst
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hen
    have hk' : k < 92 := by rw [RetRows.startT_length] at hk; exact hk
    have hsr : RetRows.startRow ⟨k, hk'⟩ = i.val := by
      rw [RetRows.startRow_eq]
      simp only [hek]
      exact hrow
    rw [← hsr, RetRows.fS_start]
    exact R5StarIntakeStock.race_mem_star s _ (fun _ h => by cases h)
  · rw [h199, RetRows.fS_ain0]
    exact R5StarIntakeStock.race_mem_star s _ (fun _ h => by cases h)
  · by_cases h199 : i.val = 199
    · rw [h199, RetRows.fS_ain0]
      exact R5StarIntakeStock.race_mem_star s _ (fun _ h => by cases h)
    · have hrep : i ∈ RetRows.w11 ++ RetRows.realC ++ RetRows.realD :=
        by simp [hw]
      rw [RetRows.fS_nonstart s i.isLt (RetRows.repair_not_start i hrep) h199]
        at hkeep ⊢
      exact repaired_mem_star s _ (RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ RetRows.w11 ++ RetRows.realC ++ RetRows.realD :=
      by simp [hc]
    have h199 : i.val ≠ 199 := RetInstalled.realCD_ne_ain0 i (by simp [hc])
    rw [RetRows.fS_nonstart s i.isLt (RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ RetRows.w11 ++ RetRows.realC ++ RetRows.realD :=
      by simp [hd]
    have h199 : i.val ≠ 199 := RetInstalled.realCD_ne_ain0 i (by simp [hd])
    rw [RetRows.fS_nonstart s i.isLt (RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (RetRows.repair_mem i hrep h199) hkeep
  · rw [h72, RetRows.fS_claim]
    exact R5StarIntakeStock.race_mem_star s _ (fun _ h => by cases h)
  · exfalso
    obtain ⟨h1, -, h289⟩ := RetRows.ret_faces r hr e
    rcases RetRows.others_faces i ho e.opposite with h0 | h0 | h0
    · rw [h0] at ht; cases ht
    · rw [h0] at ht
      exact h1 (hu.trans ht.symm)
    · rw [h0] at ht
      exact h289 (hu.trans ht.symm)

/-- Every nonfirst RET reference entry is an installed receiver of the preceding template. -/
theorem ret_successor_mem_star (s : Fin 4) (n m k : Nat)
    (hk : k + 1 < (R5RetNativeJ.retRoute n m).length) :
    R5RetResidue.fS 2 s ((R5RetNativeJ.retRoute n m)[k + 1]'hk).2 ∈
      DelayDepositRepairStock.starInventory.stock := by
  obtain ⟨e, -, g, hchild, hparent⟩ :=
    List.isChain_iff_getElem.mp (ret_reference_chain n m) k hk
  have hkp : k < (PassDriverReturn.mv (PassDriverReturn.walk n m)).length := by
    simp only [R5RetNativeJ.retRoute, List.length_append, List.length_singleton] at hk
    omega
  have hparent_mem : (R5RetNativeJ.retRoute n m)[k]'(by omega) ∈
      PassDriverReturn.mv (PassDriverReturn.walk n m) := by
    have he : (R5RetNativeJ.retRoute n m)[k]'(by omega) =
        (PassDriverReturn.mv (PassDriverReturn.walk n m))[k]'hkp :=
      List.getElem_append_left hkp
    rw [he]
    exact List.getElem_mem hkp
  obtain ⟨en, hen, he⟩ := List.mem_map.mp hparent_mem
  rw [← he] at hparent
  obtain ⟨i, hi, ht⟩ :=
    (PassDriverReturnGenerated.tileSet_inventory_iff
      ((R5RetNativeJ.retRoute n m)[k + 1]'hk).2).mp
        (ret_reference_mem n m _ (List.getElem_mem hk))
  rw [← ht] at hchild ⊢
  exact ret_receiver_mem_star s ⟨i, hi⟩ (R5RetNativeJ.walk_row n m en hen)
    hparent (by simpa only [Direction.opposite_opposite] using hchild)

/-- All RET reference-route tiles, including its unplaced C′ successor, survive in S*. -/
theorem ret_reference_stock (s : Fin 4) (n m : Nat) :
    ∀ a ∈ R5RetNativeJ.retRoute n m,
      R5RetResidue.fS 2 s a.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  cases k with
  | zero =>
    simp only [R5RetNativeJ.retRoute, PassDriverReturn.mv, PassDriverReturn.walk_cons',
      List.map_cons, List.cons_append, List.getElem_cons_zero]
    change R5RetResidue.fS 2 s
      (PassDriverReturnGenerated.inventoryTileAt PassDriverReturn.startHead.row) ∈ _
    rw [R5RetResidue.startSeamS]
    exact R5StarIntakeStock.race_mem_star s (.start 0) (fun _ h => by cases h)
  | succ k => exact ret_successor_mem_star s n m k hk

theorem ret_moves_stock (c : ReceiverContext code) :
    ∀ a ∈ c.retMoves hcode hseed, a.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro a ha
  rw [ReceiverContext.retMoves, R5RetNativeJ.schedR] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hbr : b ∈ R5RetNativeJ.retRoute c.retWidth c.height :=
    List.mem_append_left _ hb
  dsimp only [PassDriverChoice.mapMoveR]
  exact ret_reference_stock c.side c.retWidth c.height b hbr

/-- The actual BOARD CD renderer retains its native role, KONN and gate tiles. -/
theorem cd_rt_stock (s : Fin 4) (a : R5CdNativeJ.RT) :
    R5NativeBoardS.nativeCd s (R5CdNativeJ.tileOf a) ∈
      DelayDepositRepairStock.starInventory.stock := by
  have hkeep := R5CdInstalledRepair.native_rt_not_delete6 CD.start_shape92 s a
  rw [CD.nativeCd_eq_repaired]
  cases a with
  | role r =>
    change R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s)
      (CDprimeStructural.sourceFaces r) ∈ _
    change ¬ P5ForkReplacementDesign.Delete6
      (R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s)
        (CDprimeStructural.sourceFaces r)) at hkeep
    rw [R5CdInstalledRepair.fCS'_role CD.start_shape92,
      ← R5CdInstalledRepair.fN_role] at hkeep ⊢
    exact repaired_mem_star s _ (R5CdInstalledRepair.repaired_role_mem r) hkeep
  | konn =>
    change R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) R5CdNativeJ.konnTile ∈ _
    change ¬ P5ForkReplacementDesign.Delete6
      (R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) R5CdNativeJ.konnTile) at hkeep
    rw [R5CdInstalledRepair.fCS'_konn] at hkeep ⊢
    exact repaired_mem_star s _ R5CdInstalledRepair.repaired_konn_mem hkeep
  | gate =>
    change R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) R5CdNativeJ.gateTile ∈ _
    change ¬ P5ForkReplacementDesign.Delete6
      (R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) R5CdNativeJ.gateTile) at hkeep
    rw [R5CdInstalledRepair.fCS'_gate] at hkeep ⊢
    apply family_mem_star (f := .bgateSide s 2) trivial _ hkeep
    change FrozenBgateSideFrames.key s 2 ∈ (FrozenBgateSideFrames.family s 2).stock
    rw [FrozenBgateSideFrames.stock_family]
    exact Finset.mem_singleton_self _

theorem cd_moves_stock (c : ReceiverContext code) :
    ∀ a ∈ c.cdMoves hcode hseed, a.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro a ha
  rw [cd_moves_eq] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hm := cd_reference_mem c.cdWidth b hb
  change b.2 ∈ (Finset.univ : Finset R5CdNativeJ.RT).image R5CdNativeJ.tileOf at hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  rw [← hr]
  exact cd_rt_stock c.side r

/-- Normalize the existing role list to its actual physical source schedules. -/
theorem script_eq (c : ReceiverContext code) (lu : SelectStationRole) :
    preEntryScript hcode hseed c lu = (c.centre hcode hseed, c.claimTile) ::
      (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
  unfold preEntryScript preEntryRoles
  simp only [List.map_cons, List.map_append]
  rw [R5StarIntakeSites.map_get_comp (c.retMoves hcode hseed)
    (fun i => ReceiverRole.ret i) ReceiverRole.move (fun _ => rfl),
    R5StarIntakeSites.map_get_comp (c.cdMoves hcode hseed)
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
      a.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro a ha
  rw [script_eq] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact R5StarIntakeStock.claim_mem_star c
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact ret_moves_stock c a ha
      · exact cd_moves_stock c a ha
    · rw [List.mem_singleton.mp ha]
      exact R5StarCaseEntrySf.station_mem_stock lu

/-- Every nonfirst entry uses the preceding shared-label entry as its positive parent. -/
theorem scriptParent_of_shared (script : List (PhysicalMove 3 String))
    (hc : List.IsChain Shared script) (i : Fin script.length) (hi : 0 < i.val) :
    R5StarFirstMissing.ScriptParent (simulator code hcode hseed) script i := by
  have hp : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi
  have hlt : i.val - 1 < i.val := Nat.sub_lt hi Nat.zero_lt_one
  have hslt : i.val - 1 + 1 < script.length := by rw [hp]; exact i.isLt
  obtain ⟨e, he, hb⟩ := shared_link (hcode := hcode) (hseed := hseed)
    (List.isChain_iff_getElem.mp hc (i.val - 1) hslt)
  refine ⟨e, ⟨i.val - 1, lt_trans hlt i.isLt⟩, hlt, ?_, ?_⟩
  · simpa only [List.get_eq_getElem, hp] using he.symm
  · rw [R5StarConstruction.simulator_temperature]
    simpa only [List.get_eq_getElem, hp] using Nat.succ_le_iff.mpr hb

/-- An authenticated claim already has the encoded final-binder input. -/
theorem claim_plan : Setting3 code hcode hseed fun _ _ _ _ _ c =>
    Nonempty (R5StarCaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed) c) := by
  intro st placements run raw ancestry materials child c hclaim hnosel hund
  obtain ⟨head, -, ⟨col, idx, hreg, hcol, hidx⟩, -⟩ :=
    R5StarReceiverIdentity.receiver_head_root ancestry hclaim
  obtain ⟨p, s, hEnc, ⟨jf, hf⟩, -⟩ := R5StarHeadBinder.actualHeadHasBinder
    (R5StarReceiverGeometry.receiverGeometry code hcode hseed)
    ancestry head c col idx hreg hcol hidx
  exact R5StarCaseEntrySf.SfPlan.nonempty_of_input_f c p s hEnc jf hf

/-- The first role of the produced binder path is the native SELECT entry. -/
theorem entry_of_plan (c : ReceiverContext code)
    (P : R5StarCaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∃ lu : SelectStationRole, IsEntryRole hcode hseed c lu := by
  have hc : 0 < P.take.column.val := by
    rw [P.take_column]
    unfold R5SelectSites.siteBit
    omega
  obtain ⟨lu, rest, hrs, hcol, hslot⟩ :=
    R5StarCaseEntrySf.rolesThroughTake_first P.take hc
  have hrole := R5StarCaseEntrySf.rolesThroughTake_scriptRole P lu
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
    R5StarFiniteEnvelope.CaseClaimNoEntry code hcode hseed :=
  R5StarCaseClaimNoEntry.caseClaimNoEntry_of h1
    (R5StarOutgoingEnvelope.registrationEnvelope_of_roots
      (R5StarSenderPrime.rootsCanonical (R5StarCleanRoot.chainFacts code hcode hseed)))
    R5StarSelectCube.selectCube preEntryScript R5StarRetCdFunctional.retCdFunctional
    R5StarOwnIntakeCd.ownIntakeClear R5StarLosingIntake.losingIntakeClear
    R5StarPreEntryDeep.preEntryDeep

#print axioms preEntryScript
#print axioms caseClaimNoEntry


end
end Tile.Section4.Round3.R5StarPreEntryScript
