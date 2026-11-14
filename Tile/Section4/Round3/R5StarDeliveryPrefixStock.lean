/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveryMoves
import Tile.Section4.Round3.R5StarArmPasses
import Tile.Section4.Round3.R5StarDelayCube
import Tile.Section4.Round3.R5InstalledTdn
import Tile.Section4.Round3.R5StarCbpStock
import Tile.Section4.Round3.G10PaintLiftStock
import Tile.Section4.Round3.R5StarFProbeTdm
import Tile.Section4.Round3.R5StarFupPieceOwned
import Tile.Section4.Round3.R5DelayNativeLaw

/-! # Installed stock of the prescribed delivery prefix

The prefix retains one source selection, bay and prospective FAN-fork reference.
It includes the SELECT suffix, dispatch trunk and complete outgoing arm.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryPrefixStock
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource (NativeFrame WordVersion EntryRef cbpData)
open R5StarOutgoingSource.Dispatch (Root CbpExit keyId)
open R5StarDeliveryLinks (Move)
open R5StarDeliveryMoves
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- `fork` names the prospective FAN fork; no future registration is assumed. -/
def pre (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3)
    (fork : EntryRef) : List Move :=
  delivery sel bay ++ R5StarArmPasses.armMoves sel.root bay fork

theorem placed_stock (f : NativeFrame) (ms : List R5StarOutgoingSource.StringMove)
    (hs : ∀ m ∈ ms, m.2 ∈ DelayDepositRepairStock.starInventory.stock) :
    ∀ m ∈ placed f ms, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hs a ha

theorem stationRaw_stock (side : Fin 4) (odd : Bool) (L c : Nat)
    (r : PassDriverSelect.Row) (hr : r ∈ (cbpData side odd).rows) :
    ∀ m ∈ stationRaw side odd L c r, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  rw [R5StarCbpStock.render_eq]
  exact R5StarCbpStock.render_mem_star side odd _
    ((cbpData side odd).tile_mem_stock r hr slot hslot)

open P5SeamF0GuideFree in
theorem route_spell_guideFree (side : Fin 4) (odd : Bool)
    (key : FamilySelectKeyedRouteStructural.Key) (p : FamilySelectKeyedRouteStructural.Port) :
    P5SeamF0GuideFree.GuideFree (FamilySelectKeyedRouteStructural.spell side odd key p) := by
  apply GStem.guideFree
  cases p
  case launch =>
    simp only [FamilySelectKeyedRouteStructural.spell, FamilySelectKeyedRouteStructural.launchSpell]
    cases key
    case bterm =>
      cases odd <;> exact GStem.litB (by
        simp only [FamilySelectKeyedRouteStructural.parityName]; decide)
    all_goals
      simp only [R5SeedRootedNative.str_toString, ← String.append_assoc]
      p5gf_stem_tac
  all_goals
    simp only [FamilySelectKeyedRouteStructural.spell, R5SeedRootedNative.str_toString]
    p5gf_stem_tac

def routeTile (side : Fin 4) (odd : Bool) (key : FamilySelectKeyedRouteStructural.Key)
    (r : FamilySelectKeyedRouteStructural.Role) : PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (GlueLift.liftTile (FamilySelectKeyedRouteStructural.spell side odd key)
      (FamilySelectKeyedRouteStructural.sourceFaces r))

theorem routeTile_mem_star (side : Fin 4) (odd : Bool)
    (key : FamilySelectKeyedRouteStructural.Key) (r : FamilySelectKeyedRouteStructural.Role) :
    routeTile side odd key r ∈ DelayDepositRepairStock.starInventory.stock := by
  have hfam : routeTile side odd key r ∈ (R5Inventory.r5Inventory.family (.cbp side)).stock := by
    change routeTile side odd key r ∈ (FamilySelect.physicalFamily side).stock
    apply FrozenFrames.mem_stock_image
    rw [FamilySelect.stringFamily, Family.stock_union]
    apply Finset.mem_union.mpr
    right
    exact Family.gen_mem_stock (FamilySelectKeyedRouteStructural.stringFamily side) ⟨odd,key,r⟩
  have hn : ∀ (j : Fin 4) (p : Bool), routeTile side odd key r ≠
      P5ForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [P5SeamF0GuideFree.oldFork_guide] at hf
    simp only [routeTile, FrozenFrames.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    exact route_spell_guideFree side odd key l _ _ p hlabel
  rw [← SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact R5StarIntakeStock.seam_mem_star (f := .cbp side) trivial hfam

theorem return_stock {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) :
    ∀ m ∈ exit.returnMoves, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr⟩ := R5OutBtermLiftJ.bodyM_role _ a ha
  dsimp only
  rw [hr]
  exact routeTile_mem_star side odd exit.key r

theorem key_mem (side : Fin 4) (odd : Bool) (key : FamilySelectKeyedRouteStructural.Key) :
    keyId key ∈ (cbpData side odd).liveKeys := by
  fin_cases side <;> cases odd <;> cases key <;> decide

theorem extra_stock {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) :
    ∀ m ∈ exit.extraMoves, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  simp only [CbpExit.extraMoves, List.mem_singleton] at hm
  subst m
  dsimp only
  rw [R5StarCbpStock.render_eq]
  exact R5StarCbpStock.render_mem_star side odd _
    (R5StarCbpStock.cbp_head_mem side odd _ (exit.live ▸ key_mem side odd exit.key))

theorem takeRest_stock (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∀ m ∈ takeRest sel, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  exact stationRaw_stock _ _ _ _ _ sel.role.trace.row_mem m (List.mem_of_mem_drop hm)

theorem laterStations_stock (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∀ m ∈ laterStations sel, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
  exact placed_stock _ _ (stationRaw_stock _ _ _ _ _
    (R5StarSelectTail.colTrace sel.exit c.val c.isLt).row_mem) m hm

theorem selectContinuation_stock (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact takeRest_stock sel m hm
      · exact laterStations_stock sel m hm
    · exact placed_stock _ _ (extra_stock sel.exit) m hm
  · exact placed_stock _ _ (return_stock sel.exit) m hm

theorem phaseMoves_stock (root : Root) (phase : Fin (root.content.n+1)) :
    ∀ m ∈ phaseMoves root phase, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
      exact placed_stock _ _ (stationRaw_stock _ _ _ _ _
        (R5StarTrunkTraces.phaseTrace root phase c).row_mem) m hm
    · exact placed_stock _ _ (extra_stock (R5StarTrunkTraces.phaseExit root phase)) m hm
  · exact placed_stock _ _ (return_stock (R5StarTrunkTraces.phaseExit root phase)) m hm

open R5SeedRootedNative (replace_hit replace_keep)

theorem fan_labelName_gstem (side : Fin 4) (g : FanStructuralCore.Label) :
    P5SeamF0GuideFree.GStem (FanString.labelName side g) := by
  unfold FanString.labelName FanString.sideSpell
  rcases R5SeedRootedNative.fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : FanStructuralSpelling.spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩

theorem fanTile_mem_star (side : Fin 4) (t : PhysicalTile 3 FanStructuralCore.Label)
    (ht : t ∈ FanString.ownFamily.stock) :
    R5StarOutgoingSource.Dispatch.fanTile side t ∈ DelayDepositRepairStock.starInventory.stock := by
  have hfam : R5StarOutgoingSource.Dispatch.fanTile side t ∈
      (R5Inventory.r5Inventory.family (.fan side)).stock := by
    change R5StarOutgoingSource.Dispatch.fanTile side t ∈ (FanString.family side).stock
    apply FrozenFrames.mem_stock_image
    rw [FanString.stock_sourceFamily]
    exact Finset.mem_image_of_mem _ ht
  have hn : ∀ (j : Fin 4) (p : Bool), R5StarOutgoingSource.Dispatch.fanTile side t ≠
      P5ForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [P5SeamF0GuideFree.oldFork_guide] at hf
    simp only [R5StarOutgoingSource.Dispatch.fanTile, FrozenFrames.tile_apply,
      GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    exact (fan_labelName_gstem side l).guideFree _ _ p hlabel
  rw [← SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact R5StarIntakeStock.seam_mem_star (f := .fan side) trivial hfam

theorem fan_station_stock (root : Root) (c : Fin root.fanWord.bits.length) :
    ∀ m ∈ pieceMoves (.fanStation root c), m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [FanString.ownFamily, Family.stock_union]
  exact Finset.mem_union_left _ ((FanStructuralStation.mem_stationFamily_stock_iff _).mpr
    ⟨root.fanParity,root.fanStateAt c.val,root.fanWord.bits[c.val],a.1,ha⟩)

theorem fan_reset_stock (root : Root) (hlive : root.fanFinalState = .done) :
    ∀ m ∈ pieceMoves (.fanReset root hlive), m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [FanString.ownFamily, Family.stock_union]
  apply Finset.mem_union_right
  apply FanStructuralRouteCoverage.routePiece_mem root.fanParity root.fanWord.bits.length a
  exact List.mem_append_left _ ha

theorem fan_head_stock (root : Root) (hlive : root.fanFinalState = .done) :
    ∀ m ∈ pieceMoves (.fanHead root hlive), m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [FanString.ownFamily, Family.stock_union]
  exact Finset.mem_union_right _ (FanStructuralRouteCoverage.role_mem root.fanParity (.head i))

theorem fan_gate_stock (root : Root) (hlive : root.fanFinalState = .done) (bay : Fin 3) :
    ∀ m ∈ pieceMoves (.fanGate root hlive bay), m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  have he : m = (Tile.Checker.TreeStock.pos (-1) 18 (FanStructuralCore.bayZ bay),
      R5StarOutgoingSource.Dispatch.fanTile root.side (FanStructuralCore.gateTile root.fanParity bay)) := by
    simpa only [R5StarOutgoingSource.Dispatch.SourcePiece.moves, List.mem_singleton] using hm
  subst m
  apply fanTile_mem_star
  rw [FanString.ownFamily, Family.stock_union]
  exact Finset.mem_union_right _ (FanStructuralRouteCoverage.role_mem root.fanParity (.gate bay))

theorem fanMoves_stock (root : Root) (bay : Fin 3) :
    ∀ m ∈ fanMoves root bay, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact fan_station_stock root c m hm
      · exact fan_reset_stock root _ m hm
    · exact fan_head_stock root _ m (List.mem_of_mem_take hm)
  · exact fan_gate_stock root _ bay m hm

theorem outPieces_stock (w : WordVersion) (side : Fin 4) (odd : Bool) (turn : Fin 4) :
    ∀ p ∈ R5StarArmPasses.outPieces w side odd,
      ∀ m ∈ p.moves turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  classical
  unfold R5StarArmPasses.outPieces
  split
  · rename_i h
    intro p hp m hm
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact stationRaw_stock side odd _ _ _
        (R5StarArmPasses.outTrace (Classical.choice h) c).row_mem m hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [R5StarOutgoingSource.SourcePiece.moves, List.mem_singleton] at hm
        subst m
        dsimp only
        rw [R5StarCbpStock.render_eq]
        apply R5StarCbpStock.render_mem_star
        apply R5StarCbpStock.cbp_head_mem
        rw [(Classical.choice h).live]
        exact key_mem side odd .bterm
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
        obtain ⟨r,hr⟩ := R5OutBtermLiftJ.bodyM_role _ a ha
        dsimp only
        rw [hr]
        exact routeTile_mem_star side odd .bterm r
  · intro p hp
    exact False.elim (List.not_mem_nil hp)

private theorem native_mem_star_of_queryfree (F : Family String) (t : PhysicalTile 3 String)
    (hnative : t ∈ R5Platform.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : DelayDepositP5Boundary.Query) (j : Fin 4) (e : Direction 3),
      F.fibre e (some (DelayDepositP5Boundary.framedQuery q j)) = ∅) :
    t ∈ DelayDepositRepairStock.starInventory.stock := by
  apply DelayDepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := DelayDepositSignature.E_has_dlyx t he
  have hm := Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem trv_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) :
    R5StarOutgoingSource.plainTile turn t ∈ DelayDepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (DelayDepositTravelBoundary.trvComponent turn)
  · exact R5InstalledTdn.frame_trv_mem turn t ht
  · obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
    exact Family.gen_mem_stock (DelayDepositTravelBoundary.trvComponent turn) i
  · exact fun q j e => DelayDepositTravelQueries.trv_query_empty turn j q e

theorem lft_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock) :
    R5StarOutgoingSource.plainTile turn t ∈ DelayDepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (DelayDepositLiftBoundary.lftComponent turn)
  · exact R5InstalledTdn.frame_lft_mem turn t ht
  · obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
    exact Family.gen_mem_stock (DelayDepositLiftBoundary.lftComponent turn) i
  · exact fun q j e => DelayDepositLiftBoundary.lft_query_empty turn j q e

theorem tdn_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) :
    R5StarOutgoingSource.plainTile turn t ∈ DelayDepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (DelayDepositTdnBoundary.tdnComponent turn)
  · exact R5NativeKeyParams.frameTile_mem_platform turn t ht
  · obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
    exact Family.gen_mem_stock (DelayDepositTdnBoundary.tdnComponent turn) i
  · exact (DelayDepositTdnBoundary.tdn_foreign turn).1

theorem travelStation_stock (w : WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (R5StarOutgoingSource.SourcePiece.travelStation w p mode c).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply trv_mem_star
  rw [TravelTrvR5Family.trv_stock]
  exact Finset.mem_union_left _ ((TravelTrvR5Station.mem_stationFamily_stock_iff _).mpr
    ⟨p,_,_,b.1,hb⟩)

theorem tdnStation_stock (w : WordVersion) (pass : Fin 12) (p : Bool)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (R5StarOutgoingSource.SourcePiece.tdnStation w pass p c).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact tdn_mem_star turn _ (R5InstalledTdn.tdn_srcStation_mem pass p _ b hb)

theorem tdnRoute_stock (w : WordVersion) (pass : Fin 12) (p : Bool) (turn : Fin 4)
    (hw : 0 < w.bits.length) :
    ∀ m ∈ (R5StarOutgoingSource.SourcePiece.tdnRoute w pass p).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (R5TdnRouteJ.routeBody
      (GlueLift.liftTile (R5TdnRouteJ.spellT pass p)) w.bits.length).map Prod.snd :=
    List.mem_map_of_mem ha
  rw [R5TdnRouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdn_mem_star
  rw [show GlueLift.liftTile (R5TdnRouteJ.spellT pass p) (R5TdnRouteJ.roleTileL r) =
    TdnStructuralRoute.shearedRoleTile pass p r from R5TdnRouteJ.roleTileL_spell pass p r]
  exact R5InstalledTdn.tdn_role_mem pass p r

private theorem zip_role {α β : Type} (xs : List α) {n : Nat} (f : Fin n → β)
    (hn : n ≤ xs.length) (i : Fin n) :
    ∃ a ∈ xs.zip (List.ofFn f), a.2 = f i := by
  have hi : i.val < (xs.zip (List.ofFn f)).length := by simp only [List.length_zip, List.length_ofFn]; omega
  refine ⟨(xs.zip (List.ofFn f))[i.val],List.getElem_mem hi,?_⟩
  simp only [List.getElem_zip,List.getElem_ofFn]

/-- Two source segments already contain every structural keyed-return role. -/
theorem bodyM_one_covers (r : FamilySelectKeyedRouteStructural.Role) :
    ∃ m ∈ R5OutBtermLiftJ.bodyM 1, m.2 = FamilySelectKeyedRouteStructural.sourceFaces r := by
  have pack (xs : List (R5OutBtermLiftJ.Pt × R5OutBtermLiftJ.RT)) (off : R5OutBtermLiftJ.Pt)
      (hi : ∀ a ∈ xs, R5OutBtermLiftJ.toMove off a ∈ R5OutBtermLiftJ.bodyM 1)
      (hr : ∃ a ∈ xs, a.2 = R5OutBtermLiftJ.RT.role r) :
      ∃ m ∈ R5OutBtermLiftJ.bodyM 1, m.2 = FamilySelectKeyedRouteStructural.sourceFaces r := by
    obtain ⟨a,ha,he⟩ := hr
    exact ⟨_,hi a ha,by change R5OutBtermLiftJ.tileOf a.2 = _; rw [he]; rfl⟩
  have tail_in : ∀ a ∈ R5OutBtermLiftJ.tailPiece,
      R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 2) a ∈ R5OutBtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_left _ (List.mem_map_of_mem ha)
  have seg_first_in : ∀ a ∈ R5OutBtermLiftJ.segPiece .first,
      R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 2) a ∈ R5OutBtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  have seg_middle_in : ∀ a ∈ R5OutBtermLiftJ.segPiece .middle,
      R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 1) a ∈ R5OutBtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem ha))))
  have head_in : ∀ a ∈ R5OutBtermLiftJ.headPiece,
      R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 0) a ∈ R5OutBtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem ha)))
  cases r with
  | tailRest i =>
    apply pack _ _ tail_in
    obtain ⟨a,ha,he⟩ := zip_role
      ((R5OutBtermLiftJ.walk (0,2,0) (List.ofFn FamilySelectKeyedRouteStructural.tailStep)).drop 1)
      (fun i : Fin 12 => R5OutBtermLiftJ.RT.role (.tailRest i)) (by decide) i
    exact ⟨a,List.mem_append_left _ ha,he⟩
  | tailFork =>
    exact pack _ _ tail_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | lower ph i =>
    have hcover : ∃ a ∈ R5OutBtermLiftJ.lowerPiece ph, a.2 = R5OutBtermLiftJ.RT.role (.lower ph i) :=
      zip_role (R5OutBtermLiftJ.walk (0,8,4) (List.ofFn (FamilySelectKeyedRouteStructural.lowerStep ph)))
        (fun i : Fin 47 => R5OutBtermLiftJ.RT.role (.lower ph i)) (by cases ph <;> decide) i
    obtain ⟨a,ha,he⟩ := hcover
    cases ph with
    | first => exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),he⟩
    | middle => exact pack _ _ seg_middle_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),he⟩
  | west i =>
    obtain ⟨a,ha,he⟩ := zip_role
      (R5OutBtermLiftJ.walk (-2,8,5) (List.replicate 29 FamilySelectKeyedRouteStructural.xm))
      (fun i : Fin 30 => R5OutBtermLiftJ.RT.role (.west i)) (by decide) i
    exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_right _ ha),he⟩
  | middleFork =>
    exact pack _ _ seg_first_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | head i =>
    apply pack _ _ head_in
    exact zip_role (R5OutBtermLiftJ.walk (0,8,6) (List.ofFn FamilySelectKeyedRouteStructural.headStep))
      (fun i : Fin 51 => R5OutBtermLiftJ.RT.role (.head i)) (by decide) i

theorem trv_role_mem (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key)
    (r : FamilySelectKeyedRouteStructural.Role) :
    R5Lift1J.relabel (R5TravelJ.portSpell p key) (FamilySelectKeyedRouteStructural.sourceFaces r) ∈
      TravelTrvR5Route.routeFamily.stock := by
  obtain ⟨a,ha,he⟩ := bodyM_one_covers r
  let b := R5Lift1J.relabelMove (R5TravelJ.spellRL p key) (R5Lift1J.relabelMove R5TravelJ.portRL a)
  have hb : b ∈ TravelTrvR5Route.routePiece p key 1 := by
    rw [R5TravelJ.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  apply Family.mem_stock.mpr
  refine ⟨⟨(p,key,1),i⟩,?_⟩
  have htile := congrArg Prod.snd hi
  change _ = b.2 at htile
  change ((TravelTrvR5Route.routePiece p key 1).get i).2 = _
  rw [htile]
  simp only [b,R5Lift1J.relabelMove,R5Lift1J.relabel_relabel,R5TravelJ.portSpell,he]

theorem trv_tail_mem (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) :
    R5Lift1J.relabel (R5TravelJ.spellRL p key) R5TravelJ.tail0RL ∈
      TravelTrvR5Route.routeFamily.stock := by
  have hh : R5Lift1J.relabelMove (R5TravelJ.spellRL p key)
      (R5OutBtermLiftJ.P (R5OutBtermLiftJ.headCell 0),R5TravelJ.tail0RL) ∈
      TravelTrvR5Route.routePiece p key 0 := by
    rw [R5TravelJ.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem List.mem_cons_self
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
  apply Family.mem_stock.mpr
  refine ⟨⟨(p,key,0),i⟩,?_⟩
  change ((TravelTrvR5Route.routePiece p key 0).get i).2 = _
  exact congrArg Prod.snd hi

theorem travelRoute_stock (w : WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey (R5StarOutgoingSource.Engine.finalState (.travel mode) w.bits) = some (.live key))
    (turn : Fin 4) :
    ∀ m ∈ (R5StarOutgoingSource.SourcePiece.travelRoute w p mode key live).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply trv_mem_star
  rw [TravelTrvR5Family.trv_stock]
  apply Finset.mem_union_right
  rcases List.mem_cons.mp hb with hb | hb
  · subst b
    exact trv_tail_mem p key
  · obtain ⟨c,hc,heq⟩ := List.mem_map.mp hb
    subst b
    obtain ⟨r,hr⟩ := R5OutBtermLiftJ.bodyM_role _ c hc
    change R5Lift1J.relabel (R5TravelJ.spellRL p key) (R5Lift1J.relabel R5TravelJ.portRL c.2) ∈ _
    rw [R5Lift1J.relabel_relabel,hr]
    exact trv_role_mem p key r

open DelayStructuralControl (Mode Parity DKey keyOf)
open DelayStructuralCore (Label)
open R5StarOutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

private def NoExc (T : PhysicalTile 3 Label) : Prop :=
  ∀ e (ν : Mode) (q : Parity) ph bit first final n,
    T e ≠ some (.route ν q (.deposit ph bit first final) (.excursionEdge n))

/-- Exact installed U* implication for any typed source member
whose physical faces exclude E's characteristic signature. -/
private theorem old_delay_mem_star (j : Fin 4)
    (T : PhysicalTile 3 Label)
    (hstock : T ∈ DelayStructuralInventory.delayFamily.stock)
    (hno : NoExc T) :
    delayTile j T ∈ DelayDepositRepairStock.starInventory.stock := by
  apply DelayDepositRepairStock.old_mem_star
  · change R5DelayNativeLaw.dlyN j T ∈ R5Platform.platform.tileSet
    exact R5DelayNativeLaw.dlyN_mem_platform j T hstock
  · change DelayDepositFBoundary.dlyRenderedTile j T ∉ DelayDepositRepairStock.E
    exact DelayDepositFBoundary.dlyRendered_not_E j T hno

private theorem station_no_exc (T : PhysicalTile 3 Label)
    (hT : T ∈ DelayStructuralStation.stationFamily.stock) : NoExc T := by
  intro e ν q ph bit first final n
  exact DelayStructuralWestExclusion.stationFamily_noRoute
    e ν q (.deposit ph bit first final) (.excursionEdge n) T hT

/-- Entire genuine station list; the arbitrary control state is safe,
because this list is never the DELAY keyed deposit-prefix route. -/
theorem delayStation_mem_star (run : DelayRun)
    (col : Fin run.word.bits.length) (j : Fin 4)
    {m : R5StarOutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayStation run col).moves j) :
    m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  change m ∈
    (DelayStructuralStation.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits col.val)
      (run.word.bits[col.val]'col.isLt)).map
      (fun a => (Position.translate (columnOrigin run.word.bits.length col.val) a.1,
        delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ DelayStructuralStation.stationFamily.stock :=
    (DelayStructuralStation.mem_stationFamily_stock_iff a.2).mpr
      ⟨run.mode, run.parity,
        Engine.stateAt (.delay run.initial) run.word.bits col.val,
        run.word.bits[col.val]'col.isLt, a.1, ha⟩
  have hfull : a.2 ∈ DelayStructuralInventory.delayFamily.stock :=
    (DelayStructuralInventory.mem_delayFamily_stock_iff a.2).mpr (Or.inl hs)
  exact old_delay_mem_star j a.2 hfull (station_no_exc a.2 hs)

private def SafeLabel (g : Label) : Prop :=
  ∀ (ν : Mode) (q : Parity) ph bit first final n,
    g ≠ .route ν q (.deposit ph bit first final) (.excursionEdge n)

private theorem serial_no_exc
    (xs : List DelayStructuralRouteGeometry.Pt)
    (producer : DelayStructuralRouteGeometry.Pt)
    (incoming : Label) (edge : Nat → Label)
    (last : Option (Direction 3 × Label))
    (i : Fin xs.length)
    (hi : SafeLabel incoming)
    (he : ∀ q, SafeLabel (edge q))
    (hl : ∀ d g, last = some (d,g) → SafeLabel g) :
    NoExc (DelayStructuralRoutePrefix.serialTile xs producer incoming edge last i) := by
  intro e ν q ph bit first final n
  exact DelayStructuralSerialReceivers.serialTile_ne_label
    xs producer incoming edge last i
    (.route ν q (.deposit ph bit first final) (.excursionEdge n))
    (hi ν q ph bit first final n)
    (fun l => he l ν q ph bit first final n)
    (fun d g hf => hl d g hf ν q ph bit first final n) e

private theorem lower_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int)
    (i : Fin (DelayStructuralRouteGeometry.lowerPoints x 0 first).length) :
    NoExc (DelayStructuralRouteContinuation.lowerTile μ p k first x 0 i) := by
  change NoExc (DelayStructuralRoutePrefix.serialTile
    (DelayStructuralRouteGeometry.lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun r => .route μ p k (.lowerEdge first r))
    (some (Tile.Checker.TreeStock.xm,
      .west ⟨μ,p,k,.entrance⟩)) i)
  apply serial_no_exc
  · intro ν q ph bit b f n; simp
  · intro r ν q ph bit b f n; simp
  · intro d g hf ν q ph bit b f n
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp

private theorem head_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (x : Int)
    (i : Fin (DelayStructuralRouteGeometry.headPoints x 0).length) :
    NoExc (DelayStructuralRouteContinuation.headTile μ p k
      (DelayStructuralRouteContinuation.nextLaunch μ p k) x 0 i) := by
  change NoExc (DelayStructuralRoutePrefix.serialTile
    (DelayStructuralRouteGeometry.headPoints x 0) (x,8,5)
    (.route μ p k .upperStart)
    (fun r => .route μ p k (.headEdge r))
    (some (Tile.Checker.TreeStock.zp,
      DelayStructuralRouteContinuation.nextLaunch μ p k)) i)
  apply serial_no_exc
  · intro ν q ph bit b f n; simp
  · intro r ν q ph bit b f n; simp
  · intro d g hf ν q ph bit b f n
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp [DelayStructuralRouteContinuation.nextLaunch]

private theorem prefix_idle_no_exc (μ : Mode) (p : Parity) (ph : Nat)
    (x : Int)
    (i : Fin (DelayStructuralRouteGeometry.prefixPoints x 0 (.idle ph)).length) :
    NoExc (DelayStructuralRoutePrefix.prefixTile μ p (.idle ph) x 0 i) := by
  change NoExc (DelayStructuralRoutePrefix.serialTile
    (DelayStructuralRouteGeometry.prefixPoints x 0 (.idle ph)) (x,1,0)
    (.resetStart μ p (.live (.idle ph)))
    (DelayStructuralRoutePrefix.prefixEdge μ p (.idle ph))
    (DelayStructuralRoutePrefix.prefixFinal μ p (.idle ph)) i)
  apply serial_no_exc
  · intro ν q phase bit b f n; simp
  · intro r ν q phase bit b f n
    simp [DelayStructuralRoutePrefix.prefixEdge]
  · intro d g hf ν q phase bit b f n
    simp only [DelayStructuralRoutePrefix.prefixFinal,
      Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp

private theorem fork_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (DelayStructuralRouteContinuation.tailForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [DelayStructuralRouteContinuation.tailForkTile] at h
  split_ifs at h <;> cases h

private theorem middle_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (DelayStructuralRouteContinuation.middleForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [DelayStructuralRouteContinuation.middleForkTile] at h
  split_ifs at h <;> cases h

private theorem west_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) :
    NoExc (DelayStructuralRouteContinuation.westTile μ p k i) := by
  intro e ν q ph bit b f n h
  change (DelayStructuralWest.westTile μ p k i e).map Label.west =
    some (.route ν q (.deposit ph bit b f) (.excursionEdge n)) at h
  cases hw : DelayStructuralWest.westTile μ p k i e with
  | none => simp [hw] at h
  | some w => simp [hw] at h

private theorem segment_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) {a : Position 3 × PhysicalTile 3 Label}
    (ha : a ∈ DelayStructuralRouteContinuation.segmentPiece μ p k first x 0) : NoExc a.2 := by
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact lower_no_exc μ p k first x i
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact west_no_exc μ p k i
  · have he := List.mem_singleton.mp ha
    subst a
    exact middle_no_exc μ p k

private theorem continuing_after_prefix_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) {a : Position 3 × PhysicalTile 3 Label}
    (ha : a ∈ (DelayStructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
      (DelayStructuralRouteGeometry.prefixPoints (32*(L : Int)-1) 0 k).length) : NoExc a.2 := by
  rw [R5StarDelayCube.drop_continuing] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · have he := List.mem_singleton.mp ha
      subst a
      exact fork_no_exc μ p k
    · obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
      exact segment_no_exc μ p k _ _ ha
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact head_no_exc μ p k _ i

/-- All emitted idle-route tiles survive. The actual key equality from
the constructor supplies every semantic premise. -/
theorem delayIdle_mem_star (run : DelayRun) (ph : Nat)
    (hkey : run.key = .idle ph) (j : Fin 4)
    {m : R5StarOutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayIdle run ph hkey).moves j) :
    m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  change m ∈
    (DelayStructuralRouteContinuation.continuingPiece
      run.mode run.parity (.idle ph) 0 0 run.word.bits.length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hk : keyOf run.finalState = .idle ph := hkey
  have hlive : (keyOf run.finalState).live = true := by rw [hk]; rfl
  have hcont : DelayStructuralWest.continuing (keyOf run.finalState) = true := by
    rw [hk]; rfl
  have ha' : a ∈ DelayStructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length := by
    simpa only [hk] using ha
  have hr : a.2 ∈ DelayStructuralRouteRoles.routeFamily.stock :=
    DelayStructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hcont
      0 run.word.bits.length a ha'
  have hfull : a.2 ∈ DelayStructuralInventory.delayFamily.stock :=
    (DelayStructuralInventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  have hno : NoExc a.2 := by
    rcases R5StarDelayCube.mem_continuing run.mode run.parity (.idle ph)
      run.word.bits.length ha with hpref | hrest
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpref
      exact prefix_idle_no_exc run.mode run.parity ph
        (0 - 1 + 32 * (run.word.bits.length : Int)) i
    · apply continuing_after_prefix_no_exc run.mode run.parity
        (.idle ph) run.word.bits.length
      rw [R5StarDelayCube.drop_continuing]
      exact hrest
  exact old_delay_mem_star j a.2 hfull hno

/-- A continuing deposit uses NO old excursion prefix: that prefix
has been consumed by delayNew's newTile list. -/
theorem delayTail_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (hcont : DelayStructuralWest.continuing run.key = true)
    (j : Fin 4) {m : R5StarOutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayTail run dep hcont).moves j) :
    m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  change m ∈
    ((DelayStructuralRouteContinuation.continuingPiece
      run.mode run.parity run.key 0 0 run.word.bits.length).drop
        (DelayStructuralRouteGeometry.prefixPoints
          (32 * (run.word.bits.length : Int) - 1) 0 run.key).length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hlive : (keyOf run.finalState).live = true := by
    change run.key.live = true
    obtain ⟨ph, bit, first, final, hk⟩ := dep
    rw [hk]; rfl
  have hc : DelayStructuralWest.continuing (keyOf run.finalState) = true := hcont
  have hraw : a ∈ DelayStructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length :=
    List.mem_of_mem_drop ha
  have hr : a.2 ∈ DelayStructuralRouteRoles.routeFamily.stock :=
    DelayStructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hc
      0 run.word.bits.length a hraw
  have hfull : a.2 ∈ DelayStructuralInventory.delayFamily.stock :=
    (DelayStructuralInventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  exact old_delay_mem_star j a.2 hfull
    (continuing_after_prefix_no_exc
      run.mode run.parity run.key run.word.bits.length ha)

theorem delayNew_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.delayNew run dep).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact DelayDepositRepairStock.new_mem_star _ turn i

theorem travelPieces_stock (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (turn : Fin 4) : ∀ piece ∈ R5StarArmPasses.travelPieces w p mode,
      ∀ m ∈ piece.moves turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  classical
  intro piece hp m hm
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact travelStation_stock w p mode c turn m hm
  · split at hp
    · rename_i h
      have he := List.mem_singleton.mp hp
      subst piece
      exact travelRoute_stock w p mode _ h.choose_spec turn m hm
    · exact False.elim (List.not_mem_nil hp)

theorem delayEnd_stock (run : DelayRun) (turn : Fin 4) :
    ∀ piece ∈ R5StarArmPasses.delayEnd run,
      ∀ m ∈ piece.moves turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro piece hp m hm
  unfold R5StarArmPasses.delayEnd at hp
  split at hp
  · rename_i ph hk
    have he := List.mem_singleton.mp hp
    subst piece
    exact delayIdle_mem_star run ph hk turn hm
  · rename_i ph bit first final hk
    rcases List.mem_cons.mp hp with he | hp
    · subst piece
      exact delayNew_mem_star run _ turn m hm
    · split at hp
      · rename_i hc
        have he := List.mem_singleton.mp hp
        subst piece
        exact delayTail_mem_star run _ hc turn hm
      · exact False.elim (List.not_mem_nil hp)
  · exact False.elim (List.not_mem_nil hp)

theorem delayPieces_stock (run : DelayRun) (turn : Fin 4) :
    ∀ piece ∈ R5StarArmPasses.delayPieces run,
      ∀ m ∈ piece.moves turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro piece hp m hm
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact delayStation_mem_star run c turn hm
  · exact delayEnd_stock run turn piece hp m hm

theorem tdnPieces_stock (w : WordVersion) (pass : Fin 12) (p : Bool) (turn : Fin 4)
    (hw : 0 < w.bits.length) :
    ∀ piece ∈ R5StarArmPasses.passPieces ⟨w,.tdn pass p⟩,
      ∀ m ∈ piece.moves turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro piece hp m hm
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact tdnStation_stock w pass p c turn m hm
  · have he := List.mem_singleton.mp hp
    subst piece
    exact tdnRoute_stock w pass p turn hw m hm

theorem fupTile_mem_star (side : Fin 4)
    (t : PassDriverFUPPieceGenerated.PhysicalTile) (ht : t ∈ FupRestrict.fupFamily.stock) :
    R5StarOutgoingSource.Dispatch.fupTile side t ∈ DelayDepositRepairStock.starInventory.stock := by
  have hfam : R5StarOutgoingSource.Dispatch.fupTile side t ∈
      (R5Inventory.r5Inventory.family (.fup side)).stock := by
    change R5StarOutgoingSource.Dispatch.fupTile side t ∈ (FupString.family side).stock
    apply FrozenFrames.mem_stock_image
    rw [FupString.sourceFamily,Family.stock_map]
    exact Finset.mem_image_of_mem _ ht
  have hn : ∀ (j : Fin 4) (p : Bool), R5StarOutgoingSource.Dispatch.fupTile side t ≠
      P5ForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [P5SeamF0GuideFree.oldFork_guide] at hf
    simp only [R5StarOutgoingSource.Dispatch.fupTile, FrozenFrames.tile_apply,
      GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rest,hrest⟩ := R5SeedRootedNative.fup_labelName_prefix side l
    have hg : P5SeamF0GuideFree.GStem (FupString.labelName side l) := by
      rw [hrest]
      exact (P5SeamF0GuideFree.GStem.litB (by decide)).append rest
    exact hg.guideFree _ _ p hlabel
  rw [← SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact R5StarIntakeStock.seam_mem_star (f := .fup side) trivial hfam

theorem outStation_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (c : Fin w.bits.length) (tr : R5StarOutgoingSource.OutColumn side odd w.bits c)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.outStation w side odd c tr).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock :=
  stationRaw_stock side odd w.bits.length c.val tr.row tr.row_mem

theorem outExtra_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : R5StarOutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.outExtra w side odd ex).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  have he := List.mem_singleton.mp hm
  subst m
  dsimp only
  rw [R5StarCbpStock.render_eq]
  apply R5StarCbpStock.render_mem_star
  apply R5StarCbpStock.cbp_head_mem
  rw [ex.live]
  exact key_mem side odd .bterm

theorem bterm_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : R5StarOutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.bterm w side odd ex).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr⟩ := R5OutBtermLiftJ.bodyM_role _ a ha
  dsimp only
  rw [hr]
  exact routeTile_mem_star side odd .bterm r


private theorem at_bits_nonempty
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : R5StarOutgoingSource.RunContext} {frame : NativeFrame}
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ctx frame) :
    ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := R5PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The actual whole-pass shear is covered by the installed LIFT family. -/
theorem lift1_stock (w : WordVersion) (p : Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey (Engine.finalState .lift1 w.bits) = some key)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.lift1 w p key live).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Family.mem_stock.mpr
    (G10PaintLiftStock.lift1_pass_mem p key w.bits hw a ha))

/-- COPY retains its actual word and final launch; only its tile types use
reference-pass generator witnesses. -/
theorem copy_stock (w : WordVersion) (p : Parity) (pass : Fin 2) (mode : Bool)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.copy w p pass mode).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Family.mem_stock.mpr
    (G10PaintLiftStock.copy_pass_mem p pass mode w.bits hw a ha))


/-- Source-order insertion of the two station bridges preserves membership
in the structural TDM component. -/
theorem tdmStation_src_mem (pass : TdmStructuralCore.Pass) (mode p b : Bool)
    (m : TdmStructuralNorth.Move) (hm : m ∈ R5StarOutgoingSource.tdmStation pass mode p b) :
    m.2 ∈ TdmStructuralPassFamily.componentFamily.stock := by
  have base_mem (v : TdmStructuralNorth.Move)
      (hv : v ∈ TdmStructuralNorth.nativeStation pass mode p b) :
      (TdmStructuralStationShear.outerBaseMove pass mode p b v).2 ∈
        TdmStructuralPassFamily.componentFamily.stock := by
    apply TdmStructuralPassFamily.station_mem_component
    rw [TdmStructuralStationShear.shearedStationFamily,Family.stock_union]
    apply Finset.mem_union_left
    have hmove : TdmStructuralStationShear.outerBaseMove pass mode p b v ∈
        TdmStructuralStationShear.outerBaseMoves pass mode p b := List.mem_map_of_mem hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmove
    exact Family.mem_stock.mpr ⟨⟨((pass,mode,p),b),i⟩,congrArg Prod.snd hi⟩
  have bridge_mem (c : TdmStructuralStationShear.Crossing) (k : Fin 7) :
      TdmStructuralStationShear.bridgeTile pass mode p b c k ∈
        TdmStructuralPassFamily.componentFamily.stock := by
    apply TdmStructuralPassFamily.station_mem_component
    rw [TdmStructuralStationShear.shearedStationFamily,Family.stock_union]
    apply Finset.mem_union_right
    exact Family.mem_stock.mpr ⟨(((pass,mode,p),b),c,k),rfl⟩
  unfold R5StarOutgoingSource.tdmStation at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
      dsimp only at hm
      split_ifs at hm with hN hR
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
          exact bridge_mem .north k
        · have he := List.mem_singleton.mp hm
          subst m
          exact base_mem v hv
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
          exact bridge_mem .returning k
        · have he := List.mem_singleton.mp hm
          subst m
          exact base_mem v hv
      · have he := List.mem_singleton.mp hm
        subst m
        exact base_mem v hv
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      apply TdmStructuralPassFamily.guide_mem_component
      exact Family.mem_stock.mpr ⟨((pass,mode,p),i),rfl⟩
  · have he := List.mem_singleton.mp hm
    subst m
    apply TdmStructuralPassFamily.fork_mem_component
    exact Family.mem_stock.mpr ⟨(pass,mode,p),rfl⟩


theorem tdm_role_mem (pass : TdmStructuralCore.Pass) (mode p : Bool)
    (r : TdmStructuralRouteShear.ShearedRole) :
    TdmStructuralRouteShear.shearedRoleTile pass mode p r ∈
      TdmStructuralPassFamily.componentFamily.stock := by
  apply TdmStructuralPassFamily.route_mem_component
  exact Family.mem_stock.mpr ⟨((pass,mode,p),r),rfl⟩


private theorem race_guide_is_probe (p : Bool) :
    P5SeamF0GuideFree.guideLabel p =
      Q6StructuralProbeReader.labelSpell (.guide p (.done true) .fork) := by
  cases p <;> decide

/-- The existing source grammar excludes the exact deleted RACE guide,
including different physical frames. -/
private theorem tdm_component_guide_free {t : PhysicalTile 3 String}
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    ∀ e l, t e = some l → P5SeamF0GuideFree.GuideFree l := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  intro e l hl s j p
  have hs := R5StarFProbe.tdm_source_exclusion i e l hl
  have hc : Q6ESourceLabels.Closed (P5SeamF0GuideFree.guideLabel p) :=
    P5SeamF0GuideFree.guideLabel_last p
  have hh : OwnedCore.HeadIn P5TFCombinedTransport.heads
      (P5SeamF0GuideFree.guideLabel p) := by
    rw [race_guide_is_probe]
    exact P5TFCombinedTransport.probe_head (.guide p (.done true) .fork)
  exact hs.framed_ne s j _ hc hh

/-- Both inventory repairs preserve the actual framed TDM component. -/
theorem tdm_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    R5StarOutgoingSource.plainTile turn t ∈ DelayDepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (DelayDepositTdmBoundary.tdmComponent turn)
  · apply R5InstalledTdn.frame_of_plain_tagged_mem
    · rw [FamilyF0Structural.tagged_stock]
      apply Finset.mem_union_left
      apply (FamilyF0FourStructural.mem_stock_iff _).mpr
      exact Or.inr (Or.inr (Or.inr
        ((FamilyF0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t,ht,rfl⟩)))
    · exact P5SeamF0GuideFree.frameTile_not_delete6 turn t
        (tdm_component_guide_free ht)
  · obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
    exact Family.gen_mem_stock (DelayDepositTdmBoundary.tdmComponent turn) i
  · exact (DelayDepositTdmBoundary.tdm_foreign turn).1

theorem tdmStation_stock (w : WordVersion) (pass : TdmStructuralCore.Pass)
    (mode p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.tdmStation w pass mode p c).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact tdm_mem_star turn _ (tdmStation_src_mem pass mode p _ b hb)

open R5Lift1RouteJ R5TdnRouteJ R5Lift1J in
private theorem tdm_roleTileU_spell (j : TdmStructuralCore.Pass) (mode p : Bool) (r : TdmStructuralRouteFamily.Role) :
    relabel (R5StarOutgoingSource.tdmRouteSpell j mode p) (roleTileU r) = TdmStructuralRouteFamily.roleTile j mode p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

open R5Lift1RouteJ R5TdnRouteJ R5Lift1J in
/-- The local route roles use the actual TDM spelling, including the final launch. -/
private theorem tdm_roleTileL_spell (j : TdmStructuralCore.Pass) (mode p : Bool) (r : TdmStructuralRouteShear.ShearedRole) :
    relabel (R5StarOutgoingSource.tdmRouteSpell j mode p) (roleTileL r) = TdmStructuralRouteShear.shearedRoleTile j mode p r := by
  cases r with
  | base r =>
    have hb := tdm_roleTileU_spell j mode p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile, TdmStructuralRouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile, TdmStructuralRouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile, TdmStructuralRouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, TdmStructuralRouteShear.shearedRoleTile,
      TdmStructuralRouteShear.bridgeTile, FamilyF0TdmStructural.shearBridgeTile,
      TdmStructuralNorth.tile2] <;>
    split_ifs <;> simp only [relabel, tile2R, TdmStructuralNorth.tile2,
      FamilyF0TdmStructural.shearBridgeTile] <;> split_ifs <;> rfl


theorem tdmRoute_stock (w : WordVersion) (pass : TdmStructuralCore.Pass)
    (mode p : Bool) (turn : Fin 4) (hw : 0 < w.bits.length) :
    ∀ m ∈ (SourcePiece.tdmRoute w pass mode p).moves turn,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (R5TdnRouteJ.routeBody
      (GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell pass mode p))
      w.bits.length).map Prod.snd := List.mem_map_of_mem ha
  rw [R5TdnRouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdm_mem_star
  rw [show GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell pass mode p)
      (R5TdnRouteJ.roleTileL r) =
      TdmStructuralRouteShear.shearedRoleTile pass mode p r from
      tdm_roleTileL_spell pass mode p r]
  exact tdm_role_mem pass mode p r


/-- Every actual arm source piece is installed. `At` supplies the positive
word length needed by whole-pass and keyed-route coverage. -/
theorem sourcePiece_stock_of_at {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (P : SourcePiece) (frame : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i P.context frame) :
    ∀ m ∈ P.moves frame.turn, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  cases P with
  | outStation w side odd c tr => exact outStation_stock w side odd c tr frame.turn
  | outExtra w side odd ex => exact outExtra_stock w side odd ex frame.turn
  | bterm w side odd ex => exact bterm_stock w side odd ex frame.turn
  | lift1 w p key live => exact lift1_stock w p key live frame.turn (at_bits_nonempty hA)
  | copy w p pass mode => exact copy_stock w p pass mode frame.turn (at_bits_nonempty hA)
  | travelStation w p mode c => exact travelStation_stock w p mode c frame.turn
  | travelRoute w p mode key live => exact travelRoute_stock w p mode key live frame.turn
  | delayStation run c =>
      intro m hm
      exact delayStation_mem_star run c frame.turn hm
  | delayIdle run phase hk =>
      intro m hm
      exact delayIdle_mem_star run phase hk frame.turn hm
  | delayNew run dep => exact delayNew_mem_star run dep frame.turn
  | delayTail run dep cont =>
      intro m hm
      exact delayTail_mem_star run dep cont frame.turn hm
  | tdmStation w pass mode p c => exact tdmStation_stock w pass mode p c frame.turn
  | tdmRoute w pass mode p =>
      exact tdmRoute_stock w pass mode p frame.turn
        (List.length_pos_of_ne_nil (at_bits_nonempty hA))
  | tdnStation w pass p c => exact tdnStation_stock w pass p c frame.turn
  | tdnRoute w pass p =>
      exact tdnRoute_stock w pass p frame.turn
        (List.length_pos_of_ne_nil (at_bits_nonempty hA))

/-- Stock for the complete handoff arm of the same actual selected root,
with the prescribed prospective fork reference. -/
theorem armMoves_stock (sel : R5StarSourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    ∀ m ∈ R5StarArmPasses.armMoves sel.root bay fork,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  obtain ⟨s,hs,hall⟩ := R5StarArmPasses.arm_at sel.anchored sel.canonical bay fork
  intro m hm
  obtain ⟨piece,hpiece,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨idx,i,hA⟩ := hall piece hpiece
  exact placed_stock piece.2 _ (sourcePiece_stock_of_at piece.1 piece.2 hA) m hm


private theorem fupRaw_stock (side : Fin 4) (offset : Position 3)
    (tbl : List PassDriverFUPPieceGenerated.Entry)
    (hs : ∀ e ∈ tbl, PassDriverFUPPieceGenerated.inventoryTileAt e.row ∈
      FupRestrict.fupFamily.stock) :
    ∀ m ∈ R5StarOutgoingSource.Dispatch.fupMoves side offset tbl,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  exact fupTile_mem_star side _ (hs e he)

theorem fup_station_stock (root : Root) (pass : Fin 9)
    (c : Fin (root.fupWord pass).bits.length) :
    ∀ m ∈ pieceMoves (.fupStation root pass c),
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (R5StarFupPieceOwned.station_owned pass
    (root.fupParity pass) (root.fupWord pass).bits[c.val])

theorem fup_prefix_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ pieceMoves (.fupPrefix root pass),
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (R5StarFupPieceOwned.prefix_owned pass (root.fupParity pass))

theorem fup_segment_stock (root : Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) :
    ∀ m ∈ pieceMoves (.fupSegment root pass segment),
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (R5StarFupPieceOwned.segment_owned pass
    (root.fupParity pass) (decide (segment.val = 0)))

theorem fup_head_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ pieceMoves (.fupHead root pass),
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (R5StarFupPieceOwned.head_owned pass (root.fupParity pass))

theorem fupMoves_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ R5StarDeliveryMoves.fupMoves root pass,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact fup_station_stock root pass c m hm
      · exact fup_prefix_stock root pass m hm
    · obtain ⟨segment,hsegment,hm⟩ := List.mem_flatMap.mp hm
      exact fup_segment_stock root pass segment m hm
  · exact fup_head_stock root pass m hm

/-- Every entry of the actual root's complete dispatch trunk is installed. -/
theorem trunkMoves_stock (root : Root) (bay : Fin 3) :
    ∀ m ∈ trunkMoves root bay, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase,hphase,hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_stock root phase m hm
    · obtain ⟨pass,hpass,hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_stock root pass m hm
  · exact fanMoves_stock root bay m hm

theorem delivery_stock (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact selectContinuation_stock sel m hm
  · exact trunkMoves_stock sel.root bay m hm

/-- Installed stock of every entry of the prescribed prefix: the same
selection's SELECT suffix, its complete dispatch trunk, and its complete
outgoing arm at the chosen bay and prospective fork reference. -/
theorem pre_stock (sel : R5StarSourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    ∀ m ∈ pre sel bay fork, m.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact delivery_stock sel bay m hm
  · exact armMoves_stock sel bay fork m hm

#print axioms routeTile_mem_star
#print axioms return_stock
#print axioms extra_stock
#print axioms selectContinuation_stock
#print axioms phaseMoves_stock
#print axioms fanMoves_stock
#print axioms outPieces_stock
#print axioms travelPieces_stock
#print axioms delayPieces_stock
#print axioms tdnPieces_stock
#print axioms fupTile_mem_star
#print axioms outStation_stock
#print axioms outExtra_stock
#print axioms bterm_stock
#print axioms lift1_stock
#print axioms copy_stock
#print axioms tdmStation_src_mem
#print axioms tdm_role_mem
#print axioms tdm_mem_star
#print axioms tdmStation_stock
#print axioms tdmRoute_stock
#print axioms sourcePiece_stock_of_at
#print axioms armMoves_stock
#print axioms fupMoves_stock
#print axioms trunkMoves_stock
#print axioms delivery_stock
#check @pre_stock
#print axioms pre_stock
end
end Tile.Section4.Round3.R5StarDeliveryPrefixStock
