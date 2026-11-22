/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryMoves
import Tile.Construction.Arm.Passes
import Tile.Construction.Passes.Delay.Cube
import Tile.Construction.Family.InstalledTdn
import Tile.Construction.Passes.Cbp.Stock
import Tile.Construction.Passes.Lift.PaintLiftStock
import Tile.Construction.Family.FProbeTdm
import Tile.Construction.Passes.Fup.PieceOwned
import Tile.Construction.Passes.Delay.NativeLaw

/-! # Installed stock of the prescribed delivery prefix

The prefix retains one source selection, bay and prospective FAN-fork reference.
It includes the SELECT suffix, dispatch trunk and complete outgoing arm.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryPrefixStock
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)
open Tile.Construction.Intake.DeliveryLinks (Move)
open Tile.Construction.Intake.DeliveryMoves
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- `fork` names the prospective FAN fork; no future registration is assumed. -/
def pre (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    (fork : EntryRef) : List Move :=
  delivery sel bay ++ Tile.Construction.Arm.Passes.armMoves sel.root bay fork

theorem placed_stock (f : NativeFrame)
    (ms : List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (hs : ∀ m ∈ ms, m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) :
    ∀ m ∈ placed f ms, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hs a ha

theorem stationRaw_stock (side : Fin 4) (odd : Bool) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) (hr : r ∈ (cbpData side odd).rows) :
    ∀ m ∈ stationRaw side odd L c r, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Cbp.Stock.render_eq]
  exact Tile.Construction.Passes.Cbp.Stock.render_mem_star side odd _
    ((cbpData side odd).tile_mem_stock r hr slot hslot)

open Tile.Construction.Family.ApexSeamF0GuideFree in
theorem route_spell_guideFree (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    Tile.Construction.Family.ApexSeamF0GuideFree.GuideFree
        (Tile.Construction.Family.SelectKeyedRoute.spell side odd key p) := by
  apply GStem.guideFree
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case bterm =>
      cases odd <;> exact GStem.litB (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.parityName]; decide)
    all_goals
      simp only [Tile.Construction.Seed.RootedNative.str_toString, ← String.append_assoc]
      p5gf_stem_tac
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Seed.RootedNative.str_toString]
    p5gf_stem_tac

def routeTile (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (r : Tile.Construction.Family.SelectKeyedRoute.Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key)
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces r))

theorem routeTile_mem_star (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    routeTile side odd key r ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : routeTile side odd key r ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
      (.cbp side)).stock := by
    change routeTile side odd key r ∈ (Tile.Construction.Family.Select.physicalFamily side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union.mpr
    right
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Family.SelectKeyedRoute.stringFamily side) ⟨odd,key,r⟩
  have hn : ∀ (j : Fin 4) (p : Bool), routeTile side odd key r ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
    simp only [routeTile, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
        Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    exact route_spell_guideFree side odd key l _ _ p hlabel
  rw [← Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .cbp side) trivial hfam

theorem return_stock {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) :
    ∀ m ∈ exit.returnMoves, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role _ a ha
  dsimp only
  rw [hr]
  exact routeTile_mem_star side odd exit.key r

/-- Every reset key has one of the four live key ids. -/
theorem keyId_mem (key : Tile.Construction.Family.SelectKeyedRoute.Key) : keyId key ∈
    [0, 1, 2, 3] := by
  cases key <;> decide

theorem key_mem (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    keyId key ∈ (cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys side odd]
  exact keyId_mem key

theorem extra_stock {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) :
    ∀ m ∈ exit.extraMoves, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  simp only [CbpExit.extraMoves, List.mem_singleton] at hm
  subst m
  dsimp only
  rw [Tile.Construction.Passes.Cbp.Stock.render_eq]
  exact Tile.Construction.Passes.Cbp.Stock.render_mem_star side odd _
    (Tile.Construction.Passes.Cbp.Stock.cbp_head_mem side odd _
        (exit.live ▸ key_mem side odd exit.key))

theorem takeRest_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∀ m ∈ takeRest sel, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  exact stationRaw_stock _ _ _ _ _ sel.role.trace.row_mem m (List.mem_of_mem_drop hm)

theorem laterStations_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x
    u) :
    ∀ m ∈ laterStations sel, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
  exact placed_stock _ _ (stationRaw_stock _ _ _ _ _
    (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row_mem) m hm

theorem selectContinuation_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection
    cert x u) :
    ∀ m ∈ selectContinuation sel, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact takeRest_stock sel m hm
      · exact laterStations_stock sel m hm
    · exact placed_stock _ _ (extra_stock sel.exit) m hm
  · exact placed_stock _ _ (return_stock sel.exit) m hm

theorem phaseMoves_stock (root : Root) (phase : Fin (root.content.n+1)) :
    ∀ m ∈ phaseMoves root phase, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
      exact placed_stock _ _ (stationRaw_stock _ _ _ _ _
        (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row_mem) m hm
    · exact placed_stock _ _ (extra_stock (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase)) m hm
  · exact placed_stock _ _ (return_stock (Tile.Construction.Transport.TrunkTraces.phaseExit root
      phase)) m hm

open Tile.Construction.Seed.RootedNative (replace_hit replace_keep)

theorem fan_labelName_gstem (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    Tile.Construction.Family.ApexSeamF0GuideFree.GStem
        (Tile.Construction.Passes.Fan.String.labelName side g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases Tile.Construction.Seed.RootedNative.fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : Tile.Construction.Passes.Fan.Spelling.spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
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

theorem fanTile_mem_star (side : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile side t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan side)).stock := by
    change Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile side t ∈
        (Tile.Construction.Passes.Fan.String.family side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Passes.Fan.String.stock_sourceFamily]
    exact Finset.mem_image_of_mem _ ht
  have hn : ∀ (j : Fin 4) (p : Bool), Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile
      side t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile,
        Tile.Construction.Frames.Frozen.tile_apply,
      GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    exact (fan_labelName_gstem side l).guideFree _ _ p hlabel
  rw [← Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .fan side) trivial hfam

theorem fan_station_stock (root : Root) (c : Fin root.fanWord.bits.length) :
    ∀ m ∈ pieceMoves (.fanStation root c), m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _ ((Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      _).mpr
    ⟨root.fanParity,root.fanStateAt c.val,root.fanWord.bits[c.val],a.1,ha⟩)

theorem fan_reset_stock (root : Root) (hlive : root.fanFinalState = .done) :
    ∀ m ∈ pieceMoves (.fanReset root hlive), m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  apply Tile.Construction.Passes.Fan.StructuralRouteCoverage.routePiece_mem root.fanParity
      root.fanWord.bits.length a
  exact List.mem_append_left _ ha

theorem fan_head_stock (root : Root) (hlive : root.fanFinalState = .done) :
    ∀ m ∈ pieceMoves (.fanHead root hlive), m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  apply fanTile_mem_star
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem
      root.fanParity (.head i))

theorem fan_gate_stock (root : Root) (hlive : root.fanFinalState = .done) (bay : Fin 3) :
    ∀ m ∈ pieceMoves (.fanGate root hlive bay), m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  intro m hm
  have he : m = (Tile.Checker.TreeStock.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay),
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile root.side
          (Tile.Construction.Passes.Fan.Core.gateTile root.fanParity bay)) := by
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves,
        List.mem_singleton] using hm
  subst m
  apply fanTile_mem_star
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem
      root.fanParity (.gate bay))

theorem fanMoves_stock (root : Root) (bay : Fin 3) :
    ∀ m ∈ fanMoves root bay, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact fan_station_stock root c m hm
      · exact fan_reset_stock root _ m hm
    · exact fan_head_stock root _ m (List.mem_of_mem_take hm)
  · exact fan_gate_stock root _ bay m hm

private theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem trv_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent turn)
  · exact Tile.Construction.Family.InstalledTdn.frame_trv_mem turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent turn) i
  · exact fun q j e => Tile.Construction.Passes.Delay.DepositTravelQueries.trv_query_empty turn j q
      e

theorem lft_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree
      (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent turn)
  · exact Tile.Construction.Family.InstalledTdn.frame_lft_mem turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent turn) i
  · exact fun q j e => Tile.Construction.Passes.Delay.DepositLiftBoundary.lft_query_empty turn j q e

theorem tdn_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent
      turn)
  · exact Tile.Construction.Native.KeyParams.frameTile_mem_platform turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent turn) i
  · exact (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign turn).1

theorem travelStation_stock (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelStation w p mode c).moves
        turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply trv_mem_star
  rw [Tile.Construction.Travel.TrvFamily.trv_stock]
  exact Finset.mem_union_left _ ((Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      _).mpr
    ⟨p,_,_,b.1,hb⟩)

theorem tdnStation_stock (w : WordVersion) (pass : Fin 12) (p : Bool)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdnStation w pass p c).moves
        turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact tdn_mem_star turn _ (Tile.Construction.Family.InstalledTdn.tdn_srcStation_mem pass p _ b hb)

theorem tdnRoute_stock (w : WordVersion) (pass : Fin 12) (p : Bool) (turn : Fin 4)
    (hw : 0 < w.bits.length) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdnRoute w pass p).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p)) w.bits.length).map
          Prod.snd :=
    List.mem_map_of_mem ha
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdn_mem_star
  rw [show GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL r) =
    Tile.Construction.Passes.Tdn.Route.shearedRoleTile pass p r from
        Tile.Construction.Passes.Tdn.RouteJ.roleTileL_spell pass p r]
  exact Tile.Construction.Family.InstalledTdn.tdn_role_mem pass p r

private theorem zip_role {α β : Type} (xs : List α) {n : Nat} (f : Fin n → β)
    (hn : n ≤ xs.length) (i : Fin n) :
    ∃ a ∈ xs.zip (List.ofFn f), a.2 = f i := by
  have hi : i.val < (xs.zip (List.ofFn f)).length := by
      simp only [List.length_zip, List.length_ofFn]; omega
  refine ⟨(xs.zip (List.ofFn f))[i.val],List.getElem_mem hi,?_⟩
  simp only [List.getElem_zip,List.getElem_ofFn]

/-- Two source segments already contain every structural keyed-return role. -/
theorem bodyM_one_covers (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    ∃ m ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1, m.2 =
        Tile.Construction.Family.SelectKeyedRoute.sourceFaces r := by
  have pack (xs : List (Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
      Tile.Construction.Passes.Out.BtermLiftJ.RT)) (off :
      Tile.Construction.Passes.Out.BtermLiftJ.Pt)
      (hi : ∀ a ∈ xs, Tile.Construction.Passes.Out.BtermLiftJ.toMove off a ∈
          Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1)
      (hr : ∃ a ∈ xs, a.2 = Tile.Construction.Passes.Out.BtermLiftJ.RT.role r) :
      ∃ m ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1, m.2 =
          Tile.Construction.Family.SelectKeyedRoute.sourceFaces r := by
    obtain ⟨a,ha,he⟩ := hr
    exact ⟨_,hi a ha,by change Tile.Construction.Passes.Out.BtermLiftJ.tileOf a.2 = _; rw [he]; rfl⟩
  have tail_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.tailPiece,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 2)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_left _ (List.mem_map_of_mem ha)
  have seg_first_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 2)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  have seg_middle_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .middle,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 1)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem ha))))
  have head_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.headPiece,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem ha)))
  cases r with
  | tailRest i =>
    apply pack _ _ tail_in
    obtain ⟨a,ha,he⟩ := zip_role
      ((Tile.Construction.Passes.Out.BtermLiftJ.walk (0,2,0)
          (List.ofFn Tile.Construction.Family.SelectKeyedRoute.tailStep)).drop 1)
      (fun i : Fin 12 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.tailRest i)) (by decide)
          i
    exact ⟨a,List.mem_append_left _ ha,he⟩
  | tailFork =>
    exact pack _ _ tail_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | lower ph i =>
    have hcover : ∃ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece ph, a.2 =
        Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.lower ph i) :=
      zip_role (Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,4)
          (List.ofFn (Tile.Construction.Family.SelectKeyedRoute.lowerStep ph)))
        (fun i : Fin 47 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.lower ph i))
            (by cases ph <;> decide) i
    obtain ⟨a,ha,he⟩ := hcover
    cases ph with
    | first => exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),he⟩
    | middle => exact pack _ _ seg_middle_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),
        he⟩
  | west i =>
    obtain ⟨a,ha,he⟩ := zip_role
      (Tile.Construction.Passes.Out.BtermLiftJ.walk (-2,8,5)
          (List.replicate 29 Tile.Construction.Family.SelectKeyedRoute.xm))
      (fun i : Fin 30 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.west i)) (by decide) i
    exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_right _ ha),he⟩
  | middleFork =>
    exact pack _ _ seg_first_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | head i =>
    apply pack _ _ head_in
    exact zip_role (Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,6)
        (List.ofFn Tile.Construction.Family.SelectKeyedRoute.headStep))
      (fun i : Fin 51 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head i)) (by decide) i

theorem trv_role_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.portSpell p key)
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces r) ∈
      Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  obtain ⟨a,ha,he⟩ := bodyM_one_covers r
  let b := Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Travel.J.spellRL p key) (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      Tile.Construction.Travel.J.portRL a)
  have hb : b ∈ Tile.Construction.Travel.TrvRoute.routePiece p key 1 := by
    rw [Tile.Construction.Travel.J.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p,key,1),i⟩,?_⟩
  have htile := congrArg Prod.snd hi
  change _ = b.2 at htile
  change ((Tile.Construction.Travel.TrvRoute.routePiece p key 1).get i).2 = _
  rw [htile]
  simp only [b,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,Tile.Construction.Travel.J.portSpell,he]

theorem trv_tail_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p key)
        Tile.Construction.Travel.J.tail0RL ∈
      Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  have hh : Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Travel.J.spellRL p key)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          0),Tile.Construction.Travel.J.tail0RL) ∈
      Tile.Construction.Travel.TrvRoute.routePiece p key 0 := by
    rw [Tile.Construction.Travel.J.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem List.mem_cons_self
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p,key,0),i⟩,?_⟩
  change ((Tile.Construction.Travel.TrvRoute.routePiece p key 0).get i).2 = _
  exact congrArg Prod.snd hi

theorem travelRoute_stock (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelRoute w p mode key
        live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply trv_mem_star
  rw [Tile.Construction.Travel.TrvFamily.trv_stock]
  apply Finset.mem_union_right
  rcases List.mem_cons.mp hb with hb | hb
  · subst b
    exact trv_tail_mem p key
  · obtain ⟨c,hc,heq⟩ := List.mem_map.mp hb
    subst b
    obtain ⟨r,hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role _ c hc
    change Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p key)
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Travel.J.portRL c.2) ∈ _
    rw [Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,hr]
    exact trv_role_mem p key r

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)
open Tile.Construction.Passes.Delay.Core (Label)
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile
    columnOrigin)

private def NoExc (T : PhysicalTile 3 Label) : Prop :=
  ∀ e (ν : Mode) (q : Parity) ph bit first final n,
    T e ≠ some (.route ν q (.deposit ph bit first final) (.excursionEdge n))

/-- Exact installed U* implication for any typed source member
whose physical faces exclude E's characteristic signature. -/
private theorem old_delay_mem_star (j : Fin 4)
    (T : PhysicalTile 3 Label)
    (hstock : T ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (hno : NoExc T) :
    delayTile j T ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star
  · change Tile.Construction.Passes.Delay.NativeLaw.dlyN j T ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet
    exact Tile.Construction.Passes.Delay.NativeLaw.dlyN_mem_platform j T hstock
  · change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j T ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E
    exact Tile.Construction.Passes.Delay.DepositFBoundary.dlyRendered_not_E j T hno

private theorem station_no_exc (T : PhysicalTile 3 Label)
    (hT : T ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock) : NoExc T := by
  intro e ν q ph bit first final n
  exact Tile.Construction.Passes.Delay.StructuralWestExclusion.stationFamily_noRoute
    e ν q (.deposit ph bit first final) (.excursionEdge n) T hT

/-- Entire genuine station list; the arbitrary control state is safe,
because this list is never the DELAY keyed deposit-prefix route. -/
theorem delayStation_mem_star (run : DelayRun)
    (col : Fin run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayStation run col).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits col.val)
      (run.word.bits[col.val]'col.isLt)).map
      (fun a => (Position.translate (columnOrigin run.word.bits.length col.val) a.1,
        delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock :=
    (Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff a.2).mpr
      ⟨run.mode, run.parity,
        Engine.stateAt (.delay run.initial) run.word.bits col.val,
        run.word.bits[col.val]'col.isLt, a.1, ha⟩
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inl hs)
  exact old_delay_mem_star j a.2 hfull (station_no_exc a.2 hs)

private def SafeLabel (g : Label) : Prop :=
  ∀ (ν : Mode) (q : Parity) ph bit first final n,
    g ≠ .route ν q (.deposit ph bit first final) (.excursionEdge n)

private theorem serial_no_exc
    (xs : List Tile.Construction.Passes.Delay.StructuralRouteGeometry.Pt)
    (producer : Tile.Construction.Passes.Delay.StructuralRouteGeometry.Pt)
    (incoming : Label) (edge : Nat → Label)
    (last : Option (Direction 3 × Label))
    (i : Fin xs.length)
    (hi : SafeLabel incoming)
    (he : ∀ q, SafeLabel (edge q))
    (hl : ∀ d g, last = some (d,g) → SafeLabel g) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile xs producer incoming edge
        last i) := by
  intro e ν q ph bit first final n
  exact Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    xs producer incoming edge last i
    (.route ν q (.deposit ph bit first final) (.excursionEdge n))
    (hi ν q ph bit first final n)
    (fun l => he l ν q ph bit first final n)
    (fun d g hf => hl d g hf ν q ph bit first final n) e

private theorem lower_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x 0
        first).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first
        x 0 i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x 0 first) (x,8,5)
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
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x 0).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) x 0 i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x 0) (x,8,5)
    (.route μ p k .upperStart)
    (fun r => .route μ p k (.headEdge r))
    (some (Tile.Checker.TreeStock.zp,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k)) i)
  apply serial_no_exc
  · intro ν q ph bit b f n; simp
  · intro r ν q ph bit b f n; simp
  · intro d g hf ν q ph bit b f n
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp [Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch]

private theorem prefix_idle_no_exc (μ : Mode) (p : Parity) (ph : Nat)
    (x : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x 0
        (.idle ph)).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p (.idle ph) x 0
        i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x 0 (.idle ph)) (x,1,0)
    (.resetStart μ p (.live (.idle ph)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p (.idle ph))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p (.idle ph)) i)
  apply serial_no_exc
  · intro ν q phase bit b f n; simp
  · intro r ν q phase bit b f n
    simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
  · intro d g hf ν q phase bit b f n
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
      Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp

private theorem fork_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile] at h
  split_ifs at h <;> cases h

private theorem middle_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile] at h
  split_ifs at h <;> cases h

private theorem west_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p k i) := by
  intro e ν q ph bit b f n h
  change (Tile.Construction.Passes.Delay.West.westTile μ p k i e).map Label.west =
    some (.route ν q (.deposit ph bit b f) (.excursionEdge n)) at h
  cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
  | none => simp [hw] at h
  | some w => simp [hw] at h

private theorem segment_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) {a : Position 3 × PhysicalTile 3 Label}
    (ha : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k first
        x 0) : NoExc a.2 := by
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
    (ha : a ∈ (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L : Int)-1) 0
          k).length) : NoExc a.2 := by
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at ha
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
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayIdle run ph hkey).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (.idle ph) 0 0 run.word.bits.length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hk : keyOf run.finalState = .idle ph := hkey
  have hlive : (keyOf run.finalState).live = true := by rw [hk]; rfl
  have hcont : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true := by
    rw [hk]; rfl
  have ha' : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length := by
    simpa only [hk] using ha
  have hr : a.2 ∈ Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily.stock :=
    Tile.Construction.Passes.Delay.StructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hcont
      0 run.word.bits.length a ha'
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  have hno : NoExc a.2 := by
    rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity (.idle ph)
      run.word.bits.length ha with hpref | hrest
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpref
      exact prefix_idle_no_exc run.mode run.parity ph
        (0 - 1 + 32 * (run.word.bits.length : Int)) i
    · apply continuing_after_prefix_no_exc run.mode run.parity
        (.idle ph) run.word.bits.length
      rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
      exact hrest
  exact old_delay_mem_star j a.2 hfull hno

/-- A continuing deposit uses NO old excursion prefix: that prefix
has been consumed by delayNew's newTile list. -/
theorem delayTail_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (j : Fin 4) {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayTail run dep hcont).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity run.key 0 0 run.word.bits.length).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
          (32 * (run.word.bits.length : Int) - 1) 0 run.key).length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hlive : (keyOf run.finalState).live = true := by
    change run.key.live = true
    obtain ⟨ph, bit, first, final, hk⟩ := dep
    rw [hk]; rfl
  have hc : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true := hcont
  have hraw : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length :=
    List.mem_of_mem_drop ha
  have hr : a.2 ∈ Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily.stock :=
    Tile.Construction.Passes.Delay.StructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hc
      0 run.word.bits.length a hraw
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  exact old_delay_mem_star j a.2 hfull
    (continuing_after_prefix_no_exc
      run.mode run.parity run.key run.word.bits.length ha)

theorem delayNew_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.delayNew run dep).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact Tile.Construction.Passes.Delay.DepositRepairStock.new_mem_star _ turn i

theorem fupTile_mem_star (side : Fin 4)
    (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile)
        (ht : t ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup side)).stock := by
    change Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
        (Tile.Construction.Passes.Fup.String.family side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Passes.Fup.String.sourceFamily,Tile.Construction.Family.Family.stock_map]
    exact Finset.mem_image_of_mem _ ht
  have hn : ∀ (j : Fin 4) (p : Bool), Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
      side t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile,
        Tile.Construction.Frames.Frozen.tile_apply,
      GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rest,hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side l
    have hg : Tile.Construction.Family.ApexSeamF0GuideFree.GStem
        (Tile.Construction.Passes.Fup.String.labelName side l) := by
      rw [hrest]
      exact (Tile.Construction.Family.ApexSeamF0GuideFree.GStem.litB (by decide)).append rest
    exact hg.guideFree _ _ p hlabel
  rw [← Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .fup side) trivial hfam

theorem outStation_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (c : Fin w.bits.length) (tr : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side odd
        w.bits c)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.outStation w side odd c tr).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  stationRaw_stock side odd w.bits.length c.val tr.row tr.row_mem

theorem outExtra_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.outExtra w side odd ex).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  have he := List.mem_singleton.mp hm
  subst m
  dsimp only
  rw [Tile.Construction.Passes.Cbp.Stock.render_eq]
  apply Tile.Construction.Passes.Cbp.Stock.render_mem_star
  apply Tile.Construction.Passes.Cbp.Stock.cbp_head_mem
  rw [ex.live]
  exact key_mem side odd .bterm

theorem bterm_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.bterm w side odd ex).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role _ a ha
  dsimp only
  rw [hr]
  exact routeTile_mem_star side odd .bterm r


private theorem at_bits_nonempty
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
    ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The actual whole-pass shear is covered by the installed LIFT family. -/
theorem lift1_stock (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits) = some key)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.lift1 w p key live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Tile.Construction.Family.Family.mem_stock.mpr
    (Tile.Construction.Passes.Lift.PaintLiftStock.lift1_pass_mem p key w.bits hw a ha))

/-- COPY retains its actual word and final launch; only its tile types use
reference-pass generator witnesses. -/
theorem copy_stock (w : WordVersion) (p : Parity) (pass : Fin 2) (mode : Bool)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.copy w p pass mode).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Tile.Construction.Family.Family.mem_stock.mpr
    (Tile.Construction.Passes.Lift.PaintLiftStock.copy_pass_mem p pass mode w.bits hw a ha))


/-- Source-order insertion of the two station bridges preserves membership
in the structural TDM component. -/
theorem tdmStation_src_mem (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move) (hm : m ∈
        Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p b) :
    m.2 ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  have base_mem (v : Tile.Construction.Passes.Tdm.North.Move)
      (hv : v ∈ Tile.Construction.Passes.Tdm.North.nativeStation pass mode p b) :
      (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b v).2 ∈
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
    apply Tile.Construction.Passes.Tdm.PassFamily.station_mem_component
    rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    have hmove : Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b v ∈
        Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves pass mode p b :=
            List.mem_map_of_mem hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmove
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨⟨((pass,mode,p),b),i⟩,congrArg Prod.snd hi⟩
  have bridge_mem (c : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile pass mode p b c k ∈
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
    apply Tile.Construction.Passes.Tdm.PassFamily.station_mem_component
    rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((pass,mode,p),b),c,k),rfl⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation at hm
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
      apply Tile.Construction.Passes.Tdm.PassFamily.guide_mem_component
      exact Tile.Construction.Family.Family.mem_stock.mpr ⟨((pass,mode,p),i),rfl⟩
  · have he := List.mem_singleton.mp hm
    subst m
    apply Tile.Construction.Passes.Tdm.PassFamily.fork_mem_component
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(pass,mode,p),rfl⟩


theorem tdm_role_mem (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile pass mode p r ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  apply Tile.Construction.Passes.Tdm.PassFamily.route_mem_component
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨((pass,mode,p),r),rfl⟩


private theorem race_guide_is_probe (p : Bool) :
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p =
      Tile.Construction.Prefix.ProbeReader.labelSpell (.guide p (.done true) .fork) := by
  cases p <;> decide

/-- The existing source grammar excludes the exact deleted RACE guide,
including different physical frames. -/
private theorem tdm_component_guide_free {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∀ e l, t e = some l → Tile.Construction.Family.ApexSeamF0GuideFree.GuideFree l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro e l hl s j p
  have hs := Tile.Construction.Family.FProbe.tdm_source_exclusion i e l hl
  have hc : Tile.Construction.Prefix.EvenSourceLabels.Closed
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) :=
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel_last p
  have hh : Tile.Construction.Family.OwnedCore.HeadIn
      Tile.Construction.Family.ProbeTailFCombinedTransport.heads
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) := by
    rw [race_guide_is_probe]
    exact Tile.Construction.Family.ProbeTailFCombinedTransport.probe_head
        (.guide p (.done true) .fork)
  exact hs.framed_ne s j _ hc hh

/-- Both inventory repairs preserve the actual framed TDM component. -/
theorem tdm_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent
      turn)
  · apply Tile.Construction.Family.InstalledTdn.frame_of_plain_tagged_mem
    · rw [Tile.Construction.Family.F0.tagged_stock]
      apply Finset.mem_union_left
      apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
      exact Or.inr (Or.inr (Or.inr
        ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t,ht,rfl⟩)))
    · exact Tile.Construction.Family.ApexSeamF0GuideFree.frameTile_not_delete6 turn t
        (tdm_component_guide_free ht)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent turn) i
  · exact (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign turn).1

theorem tdmStation_stock (w : WordVersion) (pass : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.tdmStation w pass mode p c).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact tdm_mem_star turn _ (tdmStation_src_mem pass mode p _ b hb)

open Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ
    Tile.Construction.Passes.Lift.Lift1J in
private theorem tdm_roleTileU_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    relabel (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) (roleTileU r) =
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mode p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

open Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ
    Tile.Construction.Passes.Lift.Lift1J in
/-- The local route roles use the actual TDM spelling, including the final launch. -/
private theorem tdm_roleTileL_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    relabel (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) (roleTileL r) =
        Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mode p r := by
  cases r with
  | base r =>
    have hb := tdm_roleTileU_spell j mode p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
      Tile.Construction.Passes.Tdm.RouteShear.bridgeTile,
          Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] <;>
    split_ifs <;> simp only [relabel, tile2R, Tile.Construction.Passes.Tdm.North.tile2,
      Tile.Construction.Family.F0Tdm.shearBridgeTile] <;> split_ifs <;> rfl


theorem tdmRoute_stock (w : WordVersion) (pass : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool) (turn : Fin 4) (hw : 0 < w.bits.length) :
    ∀ m ∈ (SourcePiece.tdmRoute w pass mode p).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell pass mode p))
      w.bits.length).map Prod.snd := List.mem_map_of_mem ha
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdm_mem_star
  rw [show GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell pass mode p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL r) =
      Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile pass mode p r from
      tdm_roleTileL_spell pass mode p r]
  exact tdm_role_mem pass mode p r


/-- Every actual arm source piece is installed. `At` supplies the positive
word length needed by whole-pass and keyed-route coverage. -/
theorem sourcePiece_stock_of_at {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (P : SourcePiece) (frame : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context frame) :
    ∀ m ∈ P.moves frame.turn, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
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
theorem armMoves_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    ∀ m ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  obtain ⟨s,hs,hall⟩ := Tile.Construction.Arm.Passes.arm_at sel.anchored sel.canonical bay fork
  intro m hm
  obtain ⟨piece,hpiece,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨idx,i,hA⟩ := hall piece hpiece
  exact placed_stock piece.2 _ (sourcePiece_stock_of_at piece.1 piece.2 hA) m hm


private theorem fupRaw_stock (side : Fin 4) (offset : Position 3)
    (tbl : List Tile.Construction.Passes.Fup.PieceGenerated.Entry)
    (hs : ∀ e ∈ tbl, Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt e.row ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    ∀ m ∈ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves side offset tbl,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  exact fupTile_mem_star side _ (hs e he)

theorem fup_station_stock (root : Root) (pass : Fin 9)
    (c : Fin (root.fupWord pass).bits.length) :
    ∀ m ∈ pieceMoves (.fupStation root pass c),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (Tile.Construction.Passes.Fup.PieceOwned.station_owned pass
    (root.fupParity pass) (root.fupWord pass).bits[c.val])

theorem fup_prefix_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ pieceMoves (.fupPrefix root pass),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (Tile.Construction.Passes.Fup.PieceOwned.prefix_owned pass
      (root.fupParity pass))

theorem fup_segment_stock (root : Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) :
    ∀ m ∈ pieceMoves (.fupSegment root pass segment),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (Tile.Construction.Passes.Fup.PieceOwned.segment_owned pass
    (root.fupParity pass) (decide (segment.val = 0)))

theorem fup_head_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ pieceMoves (.fupHead root pass),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (Tile.Construction.Passes.Fup.PieceOwned.head_owned pass
      (root.fupParity pass))

theorem fupMoves_stock (root : Root) (pass : Fin 9) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fupMoves root pass,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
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
    ∀ m ∈ trunkMoves root bay, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase,hphase,hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_stock root phase m hm
    · obtain ⟨pass,hpass,hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_stock root pass m hm
  · exact fanMoves_stock root bay m hm

theorem delivery_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact selectContinuation_stock sel m hm
  · exact trunkMoves_stock sel.root bay m hm

/-- Installed stock of every entry of the prescribed prefix: the same
selection's SELECT suffix, its complete dispatch trunk, and its complete
outgoing arm at the chosen bay and prospective fork reference. -/
theorem pre_stock (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    ∀ m ∈ pre sel bay fork, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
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
end Tile.Construction.Intake.DeliveryPrefixStock
