/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDelayStationRegistration
import Tile.Section4.Round3.R5StarDelayTailRegistration
import Tile.Section4.Round3.R5StarDelayIdleRegistration
import Tile.Section4.Round3.R5StarTrvStationRegistration
import Tile.Section4.Round3.R5StarTdmStationRegistration
import Tile.Section4.Round3.R5StarOrientationTdm
import Tile.Section4.Round3.R5StarOrientationSelectInput
import Tile.Section4.Round3.R5StarOrientationResidueGate
import Tile.Section4.Round3.R5StarOrientationDelayRetained
import Tile.Section4.Round3.R5StarOrientationSplicePort
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.Round3.R5StarArmParents
import Tile.Section4.U4.DelayStructuralHeadGeometry
import Tile.Section4.U4.DelayStructuralPassRouteRun
import Tile.Section4.U4.DelayStructuralReturnBridge
import Tile.Section4.U4.DelayStructuralExitReceivers
import Tile.Section4.Round3.R5DelayNativeLaw
import Tile.Section4.U4.DelayStructuralSegmentRoute

/-!
Source pin: xiangyazi24/tile@b9ee7e6bb1e2ff7643827f4322d5941d0f6856c1.

The original source indices and checked route geometry determine inputs.
Whole-star receiver theorems determine physical children. Deleted deposit
prefixes are excluded by the original E deletion. No future registration,
contact classifier, or spelling hypothesis is assumed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationDelay
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl DelayStructuralCore
open DelayStructuralRouteGeometry DelayStructuralRoutePrefix
open DelayStructuralRouteContinuation DelayStructuralRouteRoles
open DelayStructuralPrefixReceivers DelayStructuralSegmentGeometry DelayStructuralHeadGeometry
open PassDriverDelayStage.J (refDly refDly_tileSet refDly_pos)
open DelayDepositFBoundary (dlyRenderedTile dlyRenderedTile_face)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N




/-! ## Literal opposite directions

The six signed axis directions are definitions, so their opposites are `rfl` equalities; stating
them as lemmas lets `simp` normalize faces without unfolding whole tiles. -/

theorem xm_opp : xm.opposite = xp := rfl
theorem xp_opp : xp.opposite = xm := rfl
theorem ym_opp : ym.opposite = yp := rfl
theorem yp_opp : yp.opposite = ym := rfl
theorem zm_opp : zm.opposite = zp := rfl
theorem zp_opp : zp.opposite = zm := rfl

theorem zp_ne_xm : zp ≠ xm := by decide
theorem zp_ne_xp : zp ≠ xp := by decide
theorem zm_ne_xp : zm ≠ xp := by decide
theorem zp_ne_zm : zp ≠ zm := by decide

abbrev NativeSrc :=
  DelayStructuralStation.StationIndex ⊕ DelayStructuralRouteRoles.RouteIndex

def nativeTile : NativeSrc → PhysicalTile 3 Label
  | .inl i => DelayStructuralStation.stationTile i
  | .inr i => roleTile i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

theorem native_mem (s : NativeSrc) :
    nativeTile s ∈ DelayStructuralInventory.delayFamily.stock := by
  apply (DelayStructuralInventory.mem_delayFamily_stock_iff _).mpr
  cases s with
  | inl i => exact Or.inl (Family.gen_mem_stock DelayStructuralStation.stationFamily i)
  | inr i => exact Or.inr (Family.gen_mem_stock DelayStructuralRouteRoles.routeFamily i)

theorem native_complete (t : PhysicalTile 3 Label)
    (ht : t ∈ DelayStructuralInventory.delayFamily.stock) :
    ∃ s : NativeSrc, nativeTile s = t := by
  rcases (DelayStructuralInventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨i, hi⟩ := Family.mem_stock.mp hs
    exact ⟨.inl i, hi⟩
  · obtain ⟨i, hi⟩ := Family.mem_stock.mp hr
    exact ⟨.inr i, hi⟩

abbrev stationList (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  DelayStructuralStation.stationPiece μ p s b

def stationPrior (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) : Position 3 :=
  if h : i.val = 0 then pos (-1) 1 0
  else ((stationList μ p s b)[i.val - 1]'(by have := i.isLt; omega)).1

def stationInput (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) : Direction 3 :=
  PassDriverSelect.routeDirection ((stationList μ p s b)[i.val]'i.isLt).1
    (stationPrior μ p s b i)

theorem station_input_of_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) (d : Direction 3)
    (h : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d =
      stationPrior μ p s b i) : stationInput μ p s b i = d :=
  R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ h

theorem station_route (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK refDly (canonicalIndex refDly.tileSet)
      (DelayStructuralStationRoute.stationInitial μ p s b false)
      (stationList μ p s b) := by
  have h := DelayStructuralStationRoute.wholeStation_route
    refDly refDly_tileSet refDly_pos μ p s b false
  rw [DelayStructuralStationRoute.wholeStation_template] at h
  exact h

theorem route_step_at {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (i : Nat) :
    ∀ (A : Finset (Position 3)) (xs : List (PhysicalMove 3 L)),
      RouteOK S index A xs → ∀ hi : i + 1 < xs.length,
      ∃ d, LocalStepOK S index
        (DelayStructuralIndexedRoute.occupiedAfter A (xs.take i))
        ⟨xs[i]'(by omega), d, xs[i + 1]'hi⟩ := by
  induction i with
  | zero =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              simpa only [List.take_zero, DelayStructuralIndexedRoute.occupiedAfter,
                List.foldl_nil, Nat.zero_add, List.getElem_cons_succ,
                List.getElem_cons_zero] using route.1
  | succ i ih =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              have hbound : i + 1 < (b :: rest).length := by
                simp only [List.length_cons] at bound ⊢
                omega
              obtain ⟨d, step⟩ := ih (insert a.1 A) (b :: rest) route.2 hbound
              refine ⟨d, ?_⟩
              simpa only [List.take_succ_cons, DelayStructuralIndexedRoute.occupiedAfter,
                List.foldl_cons, List.getElem_cons_succ] using step

theorem station_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length) :
    ∃ d, LocalStepOK refDly (canonicalIndex refDly.tileSet)
      (DelayStructuralIndexedRoute.occupiedAfter
        (DelayStructuralStationRoute.stationInitial μ p s b false)
        ((stationList μ p s b).take i))
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩ :=
  route_step_at refDly (canonicalIndex refDly.tileSet) i _ _
    (station_route μ p s b) hi

theorem station_input_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 0 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨0,h⟩ = zm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

theorem station_input_of_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length)
    (d : Direction 3) (A : Finset (Position 3))
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet) A
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩) :
    stationInput μ p s b ⟨i + 1,hi⟩ = d.opposite := by
  apply station_input_of_geometry
  have hn : i + 1 ≠ 0 := by omega
  simp only [stationPrior, hn, dite_false, Nat.add_sub_cancel]
  rw [← step.1, nbr_nbr_opposite]

theorem station_hin (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    (((stationList μ p s b)[i.val]'i.isLt).2
      (stationInput μ p s b i)).isSome = true := by
  by_cases hz : i.val = 0
  · have h0 : 0 < (stationList μ p s b).length := by have := i.isLt; omega
    have he : i = ⟨0,h0⟩ := Fin.ext hz
    subst i
    rw [station_input_zero]
    rfl
  · have hi : i.val - 1 + 1 < (stationList μ p s b).length := by
      have := i.isLt
      omega
    obtain ⟨d, step⟩ := station_step μ p s b (i.val - 1) hi
    have hidx : i.val - 1 + 1 = i.val := by omega
    have hin : stationInput μ p s b i = d.opposite := by
      have h := station_input_of_step μ p s b (i.val - 1) hi d _ step
      simpa only [hidx] using h
    rw [hin]
    have hm : ((stationList μ p s b)[i.val - 1 + 1]'hi).2 ∈
        incomingTiles refDly ((stationList μ p s b)[i.val - 1]'(by omega)).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refDly
        (canonicalIndex refDly.tileSet) (canonicalIndex_checkB refDly.tileSet)]
      rw [step.2.2.1]
      exact Finset.mem_singleton_self _
    have he := (R5RotatedRef.pos_bond_iff refDly.glue refDly_pos _ _).mp
      (mem_incomingTiles.mp hm).2
    have hsome : ((((stationList μ p s b)[i.val - 1 + 1]'hi).2)
        d.opposite).isSome = true := by
      rw [he.1]
      exact he.2
    simpa only [hidx] using hsome

theorem station_input_en (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 4 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨4,h⟩ = xm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

def routeInput (k : DKey) : Role k → Direction 3
  | .prefix i => prefixIncoming k i
  | .tailFork _ => xp
  | .lowerFirst _ i => lowerIncoming true i
  | .lowerMiddle _ i => lowerIncoming false i
  | .west _ _ => xp
  | .middleFork _ => xp
  | .head _ i => headIncoming i

/-- The incoming face of a source serial tile is present, without naming its label. -/
private theorem serialTile_incoming_isSome (xs : List DelayStructuralSerialClassifier.Pt)
    (producer : DelayStructuralSerialClassifier.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) :
    (serialTile xs producer incoming edge finalPort i
      (FanStructuralGuide.toward (point xs i) (prior xs producer i))).isSome = true := by
  rw [DelayStructuralSerialClassifier.serialTile_incoming_face]
  rfl

theorem route_hin (μ : Mode) (p : Parity) (k : DKey) (r : Role k) :
    (roleTile μ p k r (routeInput k r)).isSome = true := by
  cases r with
  | «prefix» i =>
      exact serialTile_incoming_isSome (prefixPoints 31 0 k) (31,1,0)
        (.resetStart μ p (.live k)) (prefixEdge μ p k) (prefixFinal μ p k) i
  | tailFork h =>
      simp only [roleTile, routeInput, tailForkTile]
      simp
  | lowerFirst h i =>
      exact serialTile_incoming_isSome (lowerPoints 31 0 true) (31,8,5)
        (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
        (some (xm, .west ⟨μ,p,k,.entrance⟩)) i
  | lowerMiddle h i =>
      exact serialTile_incoming_isSome (lowerPoints 31 0 false) (31,8,5)
        (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
        (some (xm, .west ⟨μ,p,k,.entrance⟩)) i
  | west h i =>
      simp only [roleTile, routeInput, DelayStructuralRouteContinuation.westTile,
        DelayStructuralWest.westTile]
      simp
  | middleFork h =>
      simp only [roleTile, routeInput, middleForkTile]
      simp
  | head h i =>
      exact serialTile_incoming_isSome (headPoints (-1) 0) (-1,8,5)
        (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
        (some (zp, nextLaunch μ p k)) i

def nativeInput : NativeSrc → Direction 3
  | .inl i => stationInput i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2 i.2
  | .inr i => routeInput (keyOf i.1.2.2.val) i.2

theorem native_hin (s : NativeSrc) :
    (nativeTile s (nativeInput s)).isSome = true := by
  cases s with
  | inl i => exact station_hin i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2 i.2
  | inr i => exact route_hin i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

theorem station_length_ge_eight (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    8 ≤ (stationList μ p s b).length := by
  simp only [stationList, DelayStructuralStation.stationPiece,
    DelayStructuralStation.nativeStationPiece, DelayStructuralReader.readerPiece,
    List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

def lu_index (μ : Mode) (p : Parity) (s : DState) :
    DelayStructuralStation.StationIndex :=
  ⟨(μ,p,s,false),⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 8)
    (station_length_ge_eight μ p s false)⟩⟩

theorem lu_index_tile (μ : Mode) (p : Parity) (s : DState) :
    nativeTile (.inl (lu_index μ p s)) =
      DelayStructuralReader.readerTile μ p s false .lu := rfl

theorem lu_index_input (μ : Mode) (p : Parity) (s : DState) :
    nativeInput (.inl (lu_index μ p s)) = zm :=
  station_input_zero μ p s false _

def en_index (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    DelayStructuralStation.StationIndex :=
  ⟨(μ,p,s,b),⟨4, Nat.lt_of_lt_of_le (by decide : 4 < 8)
    (station_length_ge_eight μ p s b)⟩⟩

theorem en_index_tile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    nativeTile (.inl (en_index μ p s b)) =
      DelayStructuralReader.readerTile μ p s b .en := rfl

theorem en_index_input (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    nativeInput (.inl (en_index μ p s b)) = xm :=
  station_input_en μ p s b _



theorem station_input_neighbor (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    nbr ((stationList μ p s b)[i.val]'i.isLt).1 (stationInput μ p s b i) =
      stationPrior μ p s b i := by
  by_cases hz : i.val = 0
  · have h0 : 0 < (stationList μ p s b).length := by have := i.isLt; omega
    have he : i = ⟨0,h0⟩ := Fin.ext hz
    subst i
    rw [station_input_zero]
    funext axis
    fin_cases axis <;> rfl
  · have hi : i.val - 1 + 1 < (stationList μ p s b).length := by
      have := i.isLt
      omega
    obtain ⟨d, step⟩ := station_step μ p s b (i.val - 1) hi
    have hidx : i.val - 1 + 1 = i.val := by omega
    have hp : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d.opposite =
        stationPrior μ p s b i := by
      simp only [stationPrior, hz, dite_false]
      have h := congrArg (fun q => nbr q d.opposite) step.1
      rw [nbr_nbr_opposite] at h
      simpa only [hidx] using h.symm
    rw [station_input_of_geometry μ p s b i d.opposite hp]
    exact hp

theorem station_prior_occupied (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    stationPrior μ p s b i ∈ DelayStructuralIndexedRoute.occupiedAfter
      (DelayStructuralStationRoute.stationInitial μ p s b false)
      ((stationList μ p s b).take i.val) := by
  apply (DelayStructuralIndexedRoute.mem_occupiedAfter _ _ _).mpr
  by_cases hz : i.val = 0
  · left
    simp [stationPrior, hz, DelayStructuralStationRoute.stationInitial,
      DelayStructuralPassDriver.driver]
  · right
    have hprev : i.val - 1 <
        ((stationList μ p s b).take i.val).length := by
      rw [List.length_take]
      have := i.isLt
      omega
    have hm : ((stationList μ p s b).take i.val)[i.val - 1]'hprev ∈
        (stationList μ p s b).take i.val := List.getElem_mem hprev
    have hm' : (stationList μ p s b)[i.val - 1]'(by have := i.isLt; omega) ∈
        (stationList μ p s b).take i.val := by
      simpa only [List.getElem_take] using hm
    apply List.mem_map.mpr
    refine ⟨_, hm', ?_⟩
    simp only [stationPrior, hz, dite_false]

theorem station_forward_distinct (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length) (d : Direction 3)
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet)
      (DelayStructuralIndexedRoute.occupiedAfter
        (DelayStructuralStationRoute.stationInitial μ p s b false)
        ((stationList μ p s b).take i))
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩) :
    stationInput μ p s b ⟨i,by omega⟩ ≠ d := by
  intro hd
  have hp := station_input_neighbor μ p s b ⟨i,by omega⟩
  rw [hd, step.1] at hp
  apply step.2.1
  rw [hp]
  exact station_prior_occupied μ p s b ⟨i,by omega⟩


theorem station_position_injective (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i j : Fin (stationList μ p s b).length)
    (heq : ((stationList μ p s b)[i.val]'i.isLt).1 =
      ((stationList μ p s b)[j.val]'j.isLt).1) : i = j := by
  apply Fin.ext
  have hn : ((stationList μ p s b).map Prod.fst).Nodup := by
    simpa only [DelayStructuralStationRoute.wholeStation_template,
      DelayStructuralPassDriver.driver, DelayStructuralPassDriver.localMoves]
      using DelayStructuralStationRoute.wholeStation_nodup μ p s b
  apply (hn.getElem_inj_iff
    (hi := by simpa only [List.length_map] using i.isLt)
    (hj := by simpa only [List.length_map] using j.isLt)).mp
  rw [List.getElem_map, List.getElem_map]
  exact heq

theorem station_input_at_lu (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos (-1) 1 1) :
    stationInput μ p s b i = zm := by
  have h0 : 0 < (stationList μ p s b).length := by
    have := station_length_ge_eight μ p s b
    omega
  have he : i = ⟨0,h0⟩ :=
    station_position_injective μ p s b i ⟨0,h0⟩ hp
  subst i
  exact station_input_zero μ p s b h0

theorem station_input_at_en (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 2 1 0) :
    stationInput μ p s b i = xm := by
  have h4 : 4 < (stationList μ p s b).length := by
    have := station_length_ge_eight μ p s b
    omega
  have he : i = ⟨4,h4⟩ :=
    station_position_injective μ p s b i ⟨4,h4⟩ hp
  subst i
  exact station_input_en μ p s b h4

theorem guide_last_decomposition (μ : Mode) (p : Parity) (s : DState) :
    (DelayStructuralGuide.guidePiece μ p s).dropLast ++
      [DelayStructuralGuideFork.lastGuideMove μ p s] =
      DelayStructuralGuide.guidePiece μ p s := by
  have hlen : (DelayStructuralGuide.guidePiece μ p s).length = 63 := by
    simp [DelayStructuralGuide.guidePiece]
  have hi : 62 < (DelayStructuralGuide.guidePiece μ p s).length := by omega
  have hd : (DelayStructuralGuide.guidePiece μ p s).drop 62 =
      [DelayStructuralGuideFork.lastGuideMove μ p s] := by
    rw [List.drop_eq_getElem_cons hi]
    have hp : FanStructuralGuide.thisPoint 62 = (30,1,0) := by decide
    simp [DelayStructuralGuide.guidePiece, DelayStructuralGuideFork.lastGuideMove, hp]
  have hs := List.take_append_drop 62 (DelayStructuralGuide.guidePiece μ p s)
  rw [hd] at hs
  rw [← hs]
  simp

/-- The last station index reads the fork from its predecessor, so its input is `xm`.
Stated over a plain `Nat` index so the list decomposition stays well typed. -/
theorem station_input_last_nat (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n : Nat) (hn : n < (stationList μ p s b).length)
    (hlast : n + 1 = (stationList μ p s b).length) :
    stationInput μ p s b ⟨n, hn⟩ = xm := by
  let pre := DelayStructuralStation.nativeStationPiece μ p s b ++
    (DelayStructuralGuide.guidePiece μ p (delta s b).2).dropLast
  have hs : stationList μ p s b = pre ++
      [DelayStructuralGuideFork.lastGuideMove μ p (delta s b).2,
       DelayStructuralGuideFork.forkMove μ p s b] := by
    change DelayStructuralStation.nativeStationPiece μ p s b ++
      DelayStructuralGuide.guidePiece μ p (delta s b).2 ++
      [DelayStructuralGuideFork.forkMove μ p s b] = _
    rw [← guide_last_decomposition μ p (delta s b).2]
    simp only [pre, List.append_assoc, List.cons_append, List.nil_append]
  have hlen : (stationList μ p s b).length = pre.length + 2 := by
    rw [hs]
    simp
  have hi : n = pre.length + 1 := by omega
  have hz : n ≠ 0 := by omega
  have hc : (stationList μ p s b)[n]'hn =
      DelayStructuralGuideFork.forkMove μ p s b := by
    have h : (stationList μ p s b)[n]? =
        some (DelayStructuralGuideFork.forkMove μ p s b) := by
      rw [hs, hi]
      simp
    exact (List.getElem?_eq_some_iff.mp h).choose_spec
  have hp : (stationList μ p s b)[n - 1]'(by omega) =
      DelayStructuralGuideFork.lastGuideMove μ p (delta s b).2 := by
    have h : (stationList μ p s b)[n - 1]? =
        some (DelayStructuralGuideFork.lastGuideMove μ p (delta s b).2) := by
      rw [hs, hi]
      simp
    exact (List.getElem?_eq_some_iff.mp h).choose_spec
  apply station_input_of_geometry
  simp only [stationPrior, hz, dite_false, hc, hp]
  funext axis
  fin_cases axis <;> rfl

theorem station_input_last (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hlast : i.val + 1 = (stationList μ p s b).length) :
    stationInput μ p s b i = xm :=
  station_input_last_nat μ p s b i.val i.isLt hlast

theorem station_last_move (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hlast : i.val + 1 = (stationList μ p s b).length) :
    (stationList μ p s b)[i.val]'i.isLt =
      (pos 31 1 0, DelayStructuralStation.forkTile μ p s b) := by
  have h := R5StarArmParents.delay_station_last μ p s b
  rw [List.getLast?_eq_getElem?] at h
  have hj : (stationList μ p s b).length - 1 = i.val := by omega
  change (stationList μ p s b)[(stationList μ p s b).length - 1]? = some _ at h
  rw [hj, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem station_last_of_pos (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 31 1 0) :
    i.val + 1 = (stationList μ p s b).length := by
  have hlen := station_length_ge_eight μ p s b
  let j : Fin (stationList μ p s b).length :=
    ⟨(stationList μ p s b).length - 1,by omega⟩
  have hj : j.val + 1 = (stationList μ p s b).length := by dsimp [j]; omega
  have he : i = j := station_position_injective μ p s b i j (by
    rw [station_last_move μ p s b j hj]
    exact hp)
  simpa only [he] using hj

theorem station_input_at_fork (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 31 1 0) :
    stationInput μ p s b i = xm :=
  station_input_last μ p s b i (station_last_of_pos μ p s b i hp)



namespace StationSupport

open DelayStructuralReader DelayStructuralStore DelayStructuralReturn DelayStructuralStation
open DelayStructuralGuide DelayStructuralPassRouteRun DelayStructuralStoreRun
open DelayDepositRepairStock (PortCover)

theorem cover_only (t : PhysicalTile 3 Label) (a b : Direction 3)
    (h : ∀ e, e ≠ a → e ≠ b → t e = none) : PortCover t := by
  refine ⟨a,b,?_⟩
  intro e he
  by_cases ha : e=a
  · exact Or.inl ha
  by_cases hb : e=b
  · exact Or.inr hb
  exact False.elim (he (h e ha hb))

theorem cover_if (a b : Direction 3) (g h : Label) :
    PortCover (fun e => if e=a then some g else if e=b then some h else none) := by
  apply cover_only _ a b
  intro e ha hb
  simp only [if_neg ha,if_neg hb]

theorem cover_tile2 (a : Direction 3) (g : Label)
    (b : Direction 3) (h : Label) : PortCover (tile2 a g b h) :=
  cover_if a b g h

theorem reader_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : DelayStructuralReader.Role) (hr : r ≠ .en) :
    PortCover (readerTile mu p s b r) := by
  cases r <;> first
    | exact False.elim (hr rfl)
    | exact cover_if _ _ _ _

theorem guide_cover (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    PortCover (guideTile mu p s i) :=
  cover_if _ _ _ _

theorem start_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ startMoves mu p s b) :
    PortCover m.2 := by
  cases p with
  | even =>
    simp [startMoves] at hm
    rcases hm with rfl | rfl | rfl
    all_goals exact cover_tile2 _ _ _ _
  | odd =>
    simp [startMoves] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals exact cover_tile2 _ _ _ _

theorem run_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    PortCover (runMove mu p s b i).2 := by
  apply cover_only _ ym yp
  intro e hy hn
  simp [runMove,changedStoreTile,northRunTile,tile2,hy,hn]

theorem terminal_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ terminalMoves mu p s b) :
    PortCover m.2 := by
  cases p with
  | even =>
    simp only [terminalMoves,show (Parity.even == Parity.odd)=false from rfl,
      Bool.false_eq_true,ite_false] at hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · apply cover_only _ ym xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
  | odd =>
    simp only [terminalMoves,show (Parity.odd == Parity.odd)=true from rfl,
      ite_true] at hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · apply cover_only _ ym zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]

theorem nativeStore_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece mu p s b) :
    PortCover m.2 := by
  rw [nativeStore_decomposition] at hm
  simp only [List.mem_append,List.mem_cons] at hm
  rcases hm with (hs | hr) | hb | ht
  · exact start_cover mu p s b m hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact run_cover mu p s b i
  · subst m
    exact cover_tile2 _ _ _ _
  · exact terminal_cover mu p s b m ht

theorem changedReturn_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PortCover (changedReturnTile mu p s b i) := by
  refine ⟨FanStructuralGuide.toward
      (returnPoint p (delta s b).1 i) (predecessor p (delta s b).1 i),
    FanStructuralGuide.toward
      (returnPoint p (delta s b).1 i) (successor p (delta s b).1 i),?_⟩
  intro e he
  by_cases hd : crossesDown p (delta s b).1 i = true ∧ e=ym
  · exact Or.inr (hd.2.trans
      (DelayStructuralReturnBridge.crossing_down_output_dir p (delta s b).1 i hd.1).symm)
  by_cases hi : crossesIn p (delta s b).1 i = true ∧ e=yp
  · exact Or.inl (hi.2.trans
      (DelayStructuralReturnBridge.crossing_in_input_dir p (delta s b).1 i hi.1).symm)
  by_cases hin : e = FanStructuralGuide.toward
      (returnPoint p (delta s b).1 i) (predecessor p (delta s b).1 i)
  · exact Or.inl hin
  by_cases hout : e = FanStructuralGuide.toward
      (returnPoint p (delta s b).1 i) (successor p (delta s b).1 i)
  · exact Or.inr hout
  exact False.elim (he (by
    simp only [changedReturnTile,if_neg hd,if_neg hi,returnTile,if_neg hin,if_neg hout]))

theorem nativeReturnPath_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPath mu p s b) :
    PortCover m.2 := by
  simp only [nativeReturnPath] at hm
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
  split_ifs at hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact changedReturn_cover mu p s b i
    · exact cover_tile2 _ _ _ _
  · simp only [List.mem_singleton] at hi
    subst m
    exact changedReturn_cover mu p s b i

theorem changedLo_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ (if p == .odd then oddLoTail mu p s b else evenLoTail mu p s b)) :
    PortCover (changedLoTile mu p s b m.1 m.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even == Parity.odd)=false from rfl,
      Bool.false_eq_true,ite_false,evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals
      apply cover_only _ xm xp
      intro e h1 h2
      by_cases hz : e=zp <;>
        simp [changedLoTile,tile2,pos,h1,h2,hz,zp_ne_xm,zp_ne_xp]
  | odd =>
    simp only [show (Parity.odd == Parity.odd)=true from rfl,
      ite_true,oddLoTail,List.mem_singleton] at hm
    subst m
    apply cover_only _ xm xp
    intro e h1 h2
    by_cases hz : e=zp <;>
      simp [changedLoTile,tile2,pos,h1,h2,hz,zp_ne_xm,zp_ne_xp]

theorem nativeReturn_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece mu p s b) :
    PortCover m.2 := by
  simp only [nativeReturnPiece,List.mem_append] at hm
  rcases hm with hp | hl
  · exact nativeReturnPath_cover mu p s b m hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact changedLo_cover mu p s b x hx

theorem station_cover_or_forks (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece mu p s b) :
    PortCover m.2 ∨
      (m.1 = readerPos b .en ∧ m.2 = readerTile mu p s b .en) ∨
      (m.1 = pos 31 1 0 ∧ m.2 = forkTile mu p s b) := by
  simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hm
  rcases hm with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    by_cases he : r = .en
    · subst r
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl (reader_cover mu p s b r he)
  · exact Or.inl (nativeStore_cover mu p s b m hs)
  · exact Or.inl (nativeReturn_cover mu p s b m ht)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact Or.inl (guide_cover mu p (delta s b).2 i)
  · have hf' := congrArg Prod.fst hf
    have hf'' := congrArg Prod.snd hf
    exact Or.inr (Or.inr ⟨hf',hf''⟩)

theorem cover_off_input (t : PhysicalTile 3 Label) (ht : PortCover t)
    (input output e : Direction 3) (hne : input ≠ output)
    (hin : t input ≠ none) (hout : t output ≠ none) (he : t e ≠ none)
    (notInput : e ≠ input) : e = output := by
  obtain ⟨a,b,h⟩ := ht
  rcases h input hin with hia | hib <;>
    rcases h output hout with hoa | hob <;>
    rcases h e he with hea | heb <;> simp_all

end StationSupport



namespace StationSupport
open DelayStructuralReader DelayStructuralStation

private theorem changed_lo_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label)
    (member : x∈(if p==.odd then DelayStructuralReturn.oddLoTail mu p s b
      else DelayStructuralReturn.evenLoTail mu p s b)) :
    DelayStructuralExitReceivers.NoExitWire
      (DelayStructuralStation.changedLoTile mu p s b x.1 x.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even==Parity.odd)=false from rfl,Bool.false_eq_true,ite_false,
      DelayStructuralReturn.evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      intro e g exit face
      rcases e with ⟨axis,sign⟩
      fin_cases axis <;> cases sign <;>
        simp [DelayStructuralStation.changedLoTile,DelayStructuralStore.tile2,
          xm,xp,ym,yp,zm,zp,pos] at face
      all_goals subst g; simp [DelayStructuralExitReceivers.isExitWire] at exit
  | odd =>
    simp only [show (Parity.odd==Parity.odd)=true from rfl,ite_true,
      DelayStructuralReturn.oddLoTail,List.mem_singleton] at member
    subst x
    intro e g exit face
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [DelayStructuralStation.changedLoTile,DelayStructuralStore.tile2,
        xm,xp,ym,yp,zm,zp,pos] at face
    all_goals subst g; simp [DelayStructuralExitReceivers.isExitWire] at exit

private theorem return_piece_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label) (member : x∈DelayStructuralStation.nativeReturnPiece mu p s b) :
    DelayStructuralExitReceivers.NoExitWire x.2 := by
  simp only [DelayStructuralStation.nativeReturnPiece,List.mem_append] at member
  rcases member with path | tail
  · exact DelayStructuralExitReceivers.noExitWire_nativeReturnPath mu p s b x path
  · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp tail
    exact changed_lo_no_exit mu p s b m hm

private theorem reader_exit_face (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (role : DelayStructuralReader.Role) (e : Direction 3) (g : Label)
    (exit : DelayStructuralExitReceivers.isExitWire g=true)
    (face : DelayStructuralReader.readerTile mu p s b role e=some g) :
    role=.lu ∧ e=zm := by
  cases role <;> simp only [DelayStructuralReader.readerTile] at face
  all_goals split_ifs at face <;> cases face <;> simp_all [DelayStructuralExitReceivers.isExitWire]

private theorem guide_no_exit (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    DelayStructuralExitReceivers.NoExitWire (DelayStructuralGuide.guideTile mu p s i) := by
  intro e g exit face
  simp only [DelayStructuralGuide.guideTile] at face
  split_ifs at face <;> cases face <;> simp_all [DelayStructuralExitReceivers.isExitWire]

theorem station_prefix_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (member : m∈DelayStructuralStation.nativeStationPiece mu p s b++
      DelayStructuralGuide.guidePiece mu p (delta s b).2)
    (e : Direction 3) (g : Label) (exit : DelayStructuralExitReceivers.isExitWire g=true)
    (face : m.2 e=some g) : m.1=pos (-1) 1 1 ∧ e=zm := by
  simp only [DelayStructuralStation.nativeStationPiece,List.mem_append] at member
  rcases member with ((reader | store) | ret) | guide
  · obtain ⟨role,_,eq⟩:=List.mem_map.mp reader
    have tile : DelayStructuralReader.readerTile mu p s b role=m.2:=congrArg Prod.snd eq
    obtain ⟨rfl,he⟩:=reader_exit_face mu p s b role e g exit ((congrFun tile e).trans face)
    exact ⟨(congrArg Prod.fst eq).symm,he⟩
  · exact False.elim (DelayStructuralExitReceivers.noExitWire_nativeStorePiece mu p s b m store e g exit face)
  · exact False.elim (return_piece_no_exit mu p s b m ret e g exit face)
  · obtain ⟨i,_,eq⟩:=List.mem_map.mp guide
    have tile : DelayStructuralGuide.guideTile mu p (delta s b).2 i=m.2:=congrArg Prod.snd eq
    exact False.elim (guide_no_exit mu p (delta s b).2 i e g exit ((congrFun tile e).trans face))

theorem station_project (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (member : m ∈ stationPiece μ p s b)
    (d : Direction 3) (g : Label) (face : m.2 d = some g)
    (notExit : DelayStructuralExitReceivers.isExitWire g ≠ true)
    (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (receive : u ((FrameAction.standard String).rotDir j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    ∃ v ∈ DelayStructuralInventory.delayFamily.fibre d.opposite (some g),
      dlyRenderedTile j v = u := by
  have forbid :=
    DelayStructuralStationExclusion.noForbidden_stationPiece μ p s b m member
  refine (R5StarDelayStationRegistration.star_station_fibre g ?_ ?_
    j d.opposite u).mp (Inventory.mem_fibre.mpr ⟨hu, receive⟩)
  · cases g with
    | north μ port => trivial
    | guide μ p state port => trivial
    | resetStart μ p key => exact False.elim (notExit rfl)
    | west w => exact False.elim (forbid d (.west w) face)
    | route μ p k port => exact False.elim (forbid d (.route μ p k port) face)
    | gate μ p => exact False.elim (forbid d (.gate μ p) face)
    | excursion μ p k port =>
        exact False.elim (forbid d (.excursion μ p k port) face)
  · intro ν q state equal
    apply notExit
    rw [equal]
    rfl
private theorem native_faceRel (j : Fin 4) :
    R5RotatedRef.FaceRel refDly (dlyRenderedTile j)
      ((FrameAction.standard String).rotDir j) R5DelayNativeLaw.Dom := by
  have hm : R5DelayNativeLaw.dlyN j = dlyRenderedTile j := rfl
  have hd : R5RotatedRef.dirR j.val =
      (FrameAction.standard String).rotDir j := by
    unfold R5RotatedRef.dirR
    rw [Nat.mod_eq_of_lt j.isLt]
    rfl
  simpa only [hm, hd] using R5DelayNativeLaw.faceRel_dlyN j

theorem native_incoming (parent child : PhysicalTile 3 Label)
    (j : Fin 4) (d : Direction 3)
    (parent_owned : parent ∈ DelayStructuralInventory.delayFamily.stock)
    (child_owned : child ∈ DelayStructuralInventory.delayFamily.stock)
    (matching : dlyRenderedTile j child
        (((FrameAction.standard String).rotDir j d).opposite) =
      dlyRenderedTile j parent ((FrameAction.standard String).rotDir j d))
    (present : (dlyRenderedTile j parent
      ((FrameAction.standard String).rotDir j d)).isSome = true) :
    child ∈ incomingTiles refDly parent d := by
  have hd : R5DelayNativeLaw.Dom parent := by
    simpa only [R5DelayNativeLaw.Dom, refDly_tileSet] using parent_owned
  have hc : child ∈ refDly.tileSet := by
    simpa only [refDly_tileSet] using child_owned
  have nativeMatch : child d.opposite = parent d ∧ (parent d).isSome :=
    (native_faceRel j parent hd d child hc).mp ⟨matching,present⟩
  apply mem_incomingTiles.mpr
  refine ⟨hc, ?_⟩
  exact (R5RotatedRef.pos_bond_iff refDly.glue refDly_pos _ _).mpr nativeMatch

theorem step_output_nonempty {B : Finset (Position 3)}
    {a b : PhysicalMove 3 Label} {d : Direction 3}
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet) B ⟨a,d,b⟩) :
    a.2 d ≠ none := by
  have hm : b.2 ∈ incomingTiles refDly a.2 d := by
    rw [← indexedIncoming_eq_incomingTiles refDly
      (canonicalIndex refDly.tileSet) (canonicalIndex_checkB refDly.tileSet)]
    rw [step.2.2.1]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  change 0 < PassDriverDelayStage.J.unitGlue.bond (b.2 d.opposite) (a.2 d) at hb
  obtain ⟨g, _, hg, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  rw [hg]
  exact Option.some_ne_none g

theorem reader_en_off_input (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (d : Direction 3) (g : Label) (hd : d ≠ xm)
    (face : readerTile μ p s b .en d = some g) :
    (d = ym ∧ g = .north μ (.branch p s false)) ∨
      (d = yp ∧ g = .north μ (.branch p s true)) := by
  simp only [readerTile] at face
  split_ifs at face <;> simp_all

end StationSupport


private def branchStationIndex (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    DelayStructuralStation.StationIndex :=
  ⟨(μ,p,s,b), ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 8)
    (station_length_ge_eight μ p s b)⟩⟩

private theorem branchStation_tile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    DelayStructuralStation.stationTile (branchStationIndex μ p s b) =
      DelayStructuralReader.readerTile μ p s b .branch := rfl

private theorem branchStation_input (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    nativeInput (.inl (branchStationIndex μ p s b)) = if b then ym else yp := by
  change stationInput μ p s b (branchStationIndex μ p s b).2 = _
  apply station_input_of_geometry
  cases b <;> funext axis <;> fin_cases axis <;> rfl

private theorem station_branch_receiver (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (receive : u ((FrameAction.standard String).rotDir j (if b then ym else yp)) =
      some (DelayDepositRepairLabels.boundaryRendered (.north μ (.branch p s b)) j)) :
    ∃ a : NativeSrc, DelayDepositFBoundary.dlyRenderedTile j (nativeTile a) = u ∧
      nativeInput a = if b then ym else yp := by
  have member : u ∈ DelayDepositRepairStock.starInventory.fibre
      ((FrameAction.standard String).rotDir j (if b then ym else yp))
      (some (DelayDepositRepairLabels.boundaryRendered (.north μ (.branch p s b)) j)) :=
    Inventory.mem_fibre.mpr ⟨hu, receive⟩
  obtain ⟨v,hv,rendered⟩ :=
    (R5StarDelayStationRegistration.star_station_fibre
      (.north μ (.branch p s b)) (by trivial)
      (by intro ν q state equal; cases equal)
      j (if b then ym else yp) u).mp member
  rw [DelayStructuralReaderReceivers.delayFamily_reader_branch_fibre μ p s b] at hv
  have veq := Finset.mem_singleton.mp hv
  refine ⟨.inl (branchStationIndex μ p s b), ?_, branchStation_input μ p s b⟩
  change DelayDepositFBoundary.dlyRenderedTile j
    (DelayStructuralStation.stationTile (branchStationIndex μ p s b)) = u
  rw [branchStation_tile, ← veq]
  exact rendered

private theorem station_nonfinal_nonexit
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hi : i.val + 1 < (stationList μ p s b).length)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ stationInput μ p s b i)
    (face : ((stationList μ p s b)[i.val]'i.isLt).2 d = some g) :
    DelayStructuralExitReceivers.isExitWire g ≠ true := by
  intro exit
  let pre := DelayStructuralStation.nativeStationPiece μ p s b ++
    DelayStructuralGuide.guidePiece μ p (delta s b).2
  have length : (stationList μ p s b).length = pre.length + 1 := by
    simp only [stationList, DelayStructuralStation.stationPiece, pre,
      List.length_append, List.length_singleton]
  have hi' : i.val + 1 < pre.length + 1 := by rw [← length]; exact hi
  have bound : i.val < pre.length := by omega
  have member : (stationList μ p s b)[i.val]'i.isLt ∈ pre := by
    have shape : stationList μ p s b =
        pre ++ [(pos 31 1 0, DelayStructuralStation.forkTile μ p s b)] := rfl
    simpa only [shape, List.getElem_append_left bound] using
      (List.getElem_mem bound : pre[i.val]'bound ∈ pre)
  obtain ⟨first,back⟩ := StationSupport.station_prefix_exit
    μ p s b _ member d g exit face
  have input := station_input_at_lu μ p s b i first
  exact notInput (back.trans input.symm)

private theorem station_two_port_contact
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length)
    (cover : DelayDepositRepairStock.PortCover
      ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2)
    (j : Fin 4) (d : Direction 3) (g : Label)
    (notInput : d ≠ stationInput μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩)
    (notExit : DelayStructuralExitReceivers.isExitWire g ≠ true)
    (face : ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2 d = some g)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (receive : u ((FrameAction.standard String).rotDir j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    ∃ a : NativeSrc, DelayDepositFBoundary.dlyRenderedTile j (nativeTile a) = u ∧
      nativeInput a = d.opposite := by
  obtain ⟨out, step⟩ := station_step μ p s b i hi
  have distinct := station_forward_distinct μ p s b i hi out step
  have hin : ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2
      (stationInput μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩) ≠ none := by
    intro he
    have h := station_hin μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩
    rw [he] at h
    cases h
  have hout := StationSupport.step_output_nonempty step
  have hed := StationSupport.cover_off_input _
    cover _ out d distinct hin hout (by rw [face]; exact Option.some_ne_none g) notInput
  subst d
  have member : (stationList μ p s b)[i]'(by omega) ∈
      DelayStructuralStation.stationPiece μ p s b :=
    List.getElem_mem (Nat.lt_of_succ_lt hi)
  obtain ⟨v,hv,rendered⟩ :=
    StationSupport.station_project μ p s b _ member
      out g face notExit j u hu receive
  have stock := (Family.mem_fibre.mp hv).1
  have senderFramed :
      dlyRenderedTile j ((stationList μ p s b)[i]'(by omega)).2
        ((FrameAction.standard String).rotDir j out) =
        some (DelayDepositRepairLabels.boundaryRendered g j) := by
    rw [dlyRenderedTile_face]
    simp only [Equiv.symm_apply_apply, face, Option.map_some]
  have matching :
      dlyRenderedTile j v (((FrameAction.standard String).rotDir j out).opposite) =
      dlyRenderedTile j ((stationList μ p s b)[i]'(by omega)).2
        ((FrameAction.standard String).rotDir j out) := by
    rw [rendered, ← DelayDepositRepairInternal.frame_opposite]
    exact receive.trans senderFramed.symm
  have incoming := StationSupport.native_incoming
    ((stationList μ p s b)[i]'(by omega)).2 v j out
    (native_mem (.inl ⟨(μ,p,s,b),⟨i,Nat.lt_of_succ_lt hi⟩⟩)) stock matching
    (by rw [senderFramed]; rfl)
  rw [← indexedIncoming_eq_incomingTiles refDly (canonicalIndex refDly.tileSet)
    (canonicalIndex_checkB refDly.tileSet), step.2.2.1] at incoming
  have exactNext := Finset.mem_singleton.mp incoming
  refine ⟨.inl ⟨(μ,p,s,b),⟨i+1,hi⟩⟩,?_,?_⟩
  · change DelayDepositFBoundary.dlyRenderedTile j
      ((stationList μ p s b)[i+1]'hi).2 = u
    rw [← exactNext]
    exact rendered
  · exact station_input_of_step μ p s b i hi out _ step

theorem station_contact
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (j : Fin 4) (d : Direction 3) (g : Label)
    (face : ((stationList μ p s b)[i.val]'i.isLt).2 d = some g)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (receive : u ((FrameAction.standard String).rotDir j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = stationInput μ p s b i ∨
      (∃ a : NativeSrc, DelayDepositFBoundary.dlyRenderedTile j (nativeTile a) = u ∧
        nativeInput a = d.opposite) ∨
      (((stationList μ p s b)[i.val]'i.isLt).2 =
        DelayStructuralStation.forkTile μ p s b ∧
        stationInput μ p s b i = xm) := by
  by_cases hd : d = stationInput μ p s b i
  · exact Or.inl hd
  by_cases hi : i.val + 1 < (stationList μ p s b).length
  · have member : (stationList μ p s b)[i.val]'i.isLt ∈
        DelayStructuralStation.stationPiece μ p s b := List.getElem_mem i.isLt
    rcases StationSupport.station_cover_or_forks
      μ p s b _ member with cover | en | fork
    · have notExit := station_nonfinal_nonexit μ p s b i hi d g hd face
      exact Or.inr (Or.inl
        (station_two_port_contact μ p s b i.val hi cover j d g
          hd notExit face u hu receive))
    · have input := station_input_at_en μ p s b i en.1
      have notXm : d ≠ xm := fun h => hd (h.trans input.symm)
      rw [en.2] at face
      rcases StationSupport.reader_en_off_input
        μ p s b d g notXm face with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl
          (station_branch_receiver μ p s false j u hu receive))
      · exact Or.inr (Or.inl
          (station_branch_receiver μ p s true j u hu receive))
    · exact Or.inr (Or.inr
        ⟨fork.2,station_input_at_fork μ p s b i fork.1⟩)
  · have last : i.val + 1 = (stationList μ p s b).length := by
      have := i.isLt
      omega
    exact Or.inr (Or.inr
      ⟨congrArg Prod.snd (station_last_move μ p s b i last),
       station_input_last μ p s b i last⟩)



private abbrev rot (j : Fin 4) := (FrameAction.standard String).rotDir j

private theorem rot_zm (j : Fin 4) : rot j zm = zm := by fin_cases j <;> rfl

private theorem rot_zp (j : Fin 4) : rot j zp = zp := by fin_cases j <;> rfl

private theorem rot_zp_opp (j : Fin 4) : (rot j zp).opposite = zm := by
  rw [rot_zp]; rfl

private theorem rot_yp_opp (j : Fin 4) : (rot j yp).opposite = rot j ym := by
  rw [← DelayDepositRepairInternal.frame_opposite j yp, yp_opp]

private def NativeReceiver (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) : Prop :=
  ∃ a : NativeSrc, dlyRenderedTile j (nativeTile a) = u ∧
    nativeInput a = d.opposite

private def Retained : Label → Prop
  | .west _ => True
  | .route _ _ _ (.lowerStart _) | .route _ _ _ .upperStart
  | .route _ _ _ (.lowerEdge _ _) | .route _ _ _ (.headEdge _) => True
  | _ => False

private theorem retained_receiver (g : Label) (hg : Retained g)
    (j : Fin 4) (d : Direction 3) (u : PhysicalTile 3 String)
    (t : PhysicalTile 3 Label)
    (hu : u ∈ starInventory.stock)
    (hf : u (rot j d) =
      some (DelayDepositRepairLabels.boundaryRendered g j))
    (ht : DelayStructuralInventory.delayFamily.fibre d (some g) = {t}) :
    dlyRenderedTile j t = u := by
  obtain ⟨w, hw, he⟩ :=
    (R5StarDelayTailRegistration.star_retained_fibre g
      (by change Retained g; exact hg) j d u).mp
      (Inventory.mem_fibre.mpr ⟨hu,hf⟩)
  rw [ht] at hw
  obtain rfl := Finset.mem_singleton.mp hw
  exact he

private theorem route_receiver (μ : Mode) (p : Parity)
    (s : LiveState) (r : Role (keyOf s.val))
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3)
    (ht : dlyRenderedTile j (roleTile μ p (keyOf s.val) r) = u)
    (hi : routeInput (keyOf s.val) r = d.opposite) :
    NativeReceiver j u d :=
  ⟨.inr ⟨(μ,p,s),r⟩,ht,hi⟩

private theorem lu_receiver (μ : Mode) (p : Parity) (s : DState)
    (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (hf : u (rot j zp.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered (.north μ (.lo p s 3)) j)) :
    NativeReceiver j u zp := by
  have hz : rot j zm = zm := by fin_cases j <;> rfl
  have hm : u ∈ starInventory.fibre zm
      (some (DelayDepositRepairLabels.boundaryRendered (.north μ (.lo p s 3)) j)) :=
    Inventory.mem_fibre.mpr ⟨hu,by simpa only [show zp.opposite = zm from rfl,hz] using hf⟩
  rw [R5StarDelayTailRegistration.star_lo3_fibre] at hm
  refine ⟨.inl (lu_index μ p s),?_,?_⟩
  · exact (Finset.mem_singleton.mp hm).symm
  · exact lu_index_input μ p s

private def lowerRole (k : DKey)
    (h : DelayStructuralWest.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : Role k :=
  match first with
  | true => .lowerFirst h i
  | false => .lowerMiddle h i

private theorem lowerRole_tile (μ : Mode) (p : Parity) (k : DKey)
    (h : DelayStructuralWest.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    roleTile μ p k (lowerRole k h first i) =
      lowerTile μ p k first 31 0 i := by
  cases first <;> rfl

private theorem lowerRole_input (k : DKey)
    (h : DelayStructuralWest.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    routeInput k (lowerRole k h first i) = lowerIncoming first i := by
  cases first <;> rfl

private theorem lower_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : DelayStructuralWest.continuing (keyOf s.val) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : lowerTile μ p (keyOf s.val) first 31 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = lowerIncoming first i ∨ NativeReceiver j u d := by
  rcases DelayStructuralSerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = lowerOutgoing first i := by
      simpa only [lowerOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.lowerEdge first i.val))
      trivial j (lowerOutgoing first i).opposite u
      (lowerTile μ p (keyOf s.val) first 31 0 ⟨i.val+1,more⟩)
      hu hr (DelayStructuralSegmentReceivers.delayFamily_lowerEdge_fibre
        μ p s.val hs first i more)
    apply Or.inr
    apply route_receiver μ p s (lowerRole (keyOf s.val) hs first ⟨i.val+1,more⟩)
    · simpa only [lowerRole_tile] using ht
    · rw [lowerRole_input]
      exact (lower_internal_geometry first i more).2
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    have ht := retained_receiver
      (.west ⟨μ,p,keyOf s.val,.entrance⟩) trivial j xp u
      (westTile μ p (keyOf s.val) 0) hu hr
      (DelayStructuralWestJoint.delayFamily_west_fibre μ p s.val 0 hs)
    exact Or.inr (route_receiver μ p s (.west hs 0) j u xm ht rfl)

private theorem head_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : DelayStructuralWest.continuing (keyOf s.val) = true)
    (i : Fin (headPoints (-1) 0).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = headIncoming i ∨ NativeReceiver j u d := by
  rcases DelayStructuralSerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = headOutgoing i := by
      simpa only [headOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.headEdge i.val))
      trivial j (headOutgoing i).opposite u
      (headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0
        ⟨i.val+1,more⟩) hu hr
      (DelayStructuralHeadReceivers.delayFamily_headEdge_fibre μ p s.val hs i more)
    exact Or.inr (route_receiver μ p s (.head hs ⟨i.val+1,more⟩) j u
      (headOutgoing i) ht (head_internal_geometry i more).2)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    exact Or.inr (lu_receiver μ p.flip (nextState (keyOf s.val)) j u hu hr)

private theorem tailFork_faces (μ : Mode) (p : Parity) (k : DKey) (e : Direction 3) :
    tailForkTile μ p k e ≠ none ↔ e = xp ∨ e = zm ∨ e = zp := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp only [tailForkTile, if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2])
  · rintro (rfl | rfl | rfl) <;> simp [tailForkTile, zm_ne_xp, zp_ne_xp, zp_ne_zm]

private theorem middleFork_faces (μ : Mode) (p : Parity) (k : DKey) (e : Direction 3) :
    middleForkTile μ p k e ≠ none ↔ e = xp ∨ e = zm ∨ e = zp := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp only [middleForkTile, if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2])
  · rintro (rfl | rfl | rfl) <;> simp [middleForkTile, zm_ne_xp, zp_ne_xp, zp_ne_zm]

private theorem fork_route_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : DelayStructuralWest.continuing (keyOf s.val) = true)
    (first : Bool) (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : (if first then tailForkTile μ p (keyOf s.val)
      else middleForkTile μ p (keyOf s.val)) d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = xp ∨ NativeReceiver j u d := by
  by_cases hi : d = xp
  · exact Or.inl hi
  by_cases hz : d = zm
  · subst d
    have hg : g = .route μ p (keyOf s.val) (.lowerStart first) := by
      cases first <;> simpa [tailForkTile,middleForkTile,xp,xm,yp,ym,zp,zm] using hf.symm
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.lowerStart first))
      trivial j zp u
      (lowerTile μ p (keyOf s.val) first 31 0 (DelayStructuralSegmentStarts.lowerZero first))
      hu hr (DelayStructuralSegmentStarts.delayFamily_lowerStart_fibre μ p s.val hs first)
    apply Or.inr
    apply route_receiver μ p s
      (lowerRole (keyOf s.val) hs first (DelayStructuralSegmentStarts.lowerZero first))
    · simpa only [lowerRole_tile] using ht
    · rw [lowerRole_input]
      cases first <;> rfl
  · have hz' : d = zp := by
      have hne' : (if first then tailForkTile μ p (keyOf s.val)
          else middleForkTile μ p (keyOf s.val)) d ≠ none := by
        rw [hf]; exact Option.some_ne_none g
      have hdom : d = xp ∨ d = zm ∨ d = zp := by
        cases first
        · exact (middleFork_faces μ p (keyOf s.val) d).mp hne'
        · exact (tailFork_faces μ p (keyOf s.val) d).mp hne'
      rcases hdom with h | h | h
      · exact absurd h hi
      · exact absurd h hz
      · exact h
    subst d
    have hg : g = .route μ p (keyOf s.val) .upperStart := by
      cases first <;> simpa [tailForkTile,middleForkTile,xp,xm,yp,ym,zp,zm] using hf.symm
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) .upperStart)
      trivial j zm u
      (headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0
        DelayStructuralSegmentStarts.headZero) hu hr
      (DelayStructuralSegmentStarts.delayFamily_upperStart_fibre μ p s.val hs)
    exact Or.inr (route_receiver μ p s (.head hs DelayStructuralSegmentStarts.headZero)
      j u zp ht (by rfl))

private theorem west_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : DelayStructuralWest.continuing (keyOf s.val) = true) (i : Fin 30)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : westTile μ p (keyOf s.val) i d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = xp ∨ NativeReceiver j u d := by
  by_cases hi : d = xp
  · exact Or.inl hi
  have hd : d = xm := by
    by_contra hne
    simp [westTile,DelayStructuralWest.westTile,hi,hne] at hf
  subst d
  have hg : g = .west (DelayStructuralWest.label μ p (keyOf s.val)
      (DelayStructuralWest.outgoing i)) := by
    simpa [westTile,DelayStructuralWest.westTile,xp,xm] using hf.symm
  subst g
  by_cases more : i.val+1 < 30
  · have hw : DelayStructuralWest.outgoing i =
        DelayStructuralWest.incoming ⟨i.val+1,more⟩ := by
      simp [DelayStructuralWest.outgoing,DelayStructuralWest.incoming,more]
    rw [hw] at hr
    have ht := retained_receiver (.west (DelayStructuralWest.label μ p (keyOf s.val)
      (DelayStructuralWest.incoming ⟨i.val+1,more⟩))) trivial j xp u
      (westTile μ p (keyOf s.val) ⟨i.val+1,more⟩) hu hr
      (DelayStructuralWestJoint.delayFamily_west_fibre μ p s.val ⟨i.val+1,more⟩ hs)
    exact Or.inr (route_receiver μ p s (.west hs ⟨i.val+1,more⟩) j u xm ht rfl)
  · have hw : DelayStructuralWest.outgoing i = .arrive := by
      simp only [DelayStructuralWest.outgoing,more,↓reduceDIte]
    rw [hw] at hr
    have ht := retained_receiver (.west (DelayStructuralWest.label μ p (keyOf s.val) .arrive))
      trivial j xp u (middleForkTile μ p (keyOf s.val)) hu hr
      (DelayStructuralSegmentReceivers.delayFamily_west_arrive_fibre μ p s.val hs)
    exact Or.inr (route_receiver μ p s (.middleFork hs) j u xm ht rfl)

private theorem deposit_prefix_not_star (μ : Mode) (p : Parity) (s : DState)
    (dep : ∃ phase bit first final, keyOf s = .deposit phase bit first final)
    (j : Fin 4) (i : Fin (prefixPoints 31 0 (keyOf s)).length) :
    dlyRenderedTile j (prefixTile μ p (keyOf s) 31 0 i) ∉ starInventory.stock := by
  let a : DelayDepositRepairStock.Params := (μ,p,⟨s,dep⟩)
  apply DelayDepositRepairStock.deleted_not_mem_star
  apply (DelayDepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,j,i,rfl⟩

private theorem prefix_contact (μ : Mode) (p : Parity) (s : LiveState)
    (i : Fin (prefixPoints 31 0 (keyOf s.val)).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hself : dlyRenderedTile j (prefixTile μ p (keyOf s.val) 31 0 i) ∈ starInventory.stock)
    (hu : u ∈ starInventory.stock)
    (hf : prefixTile μ p (keyOf s.val) 31 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = prefixIncoming (keyOf s.val) i ∨ NativeReceiver j u d := by
  have hidle : ∃ phase, keyOf s.val = .idle phase := by
    cases hk : keyOf s.val with
    | idle phase => exact ⟨phase, rfl⟩
    | deposit phase bit first final =>
        exact False.elim (deposit_prefix_not_star μ p s.val
          ⟨phase,bit,first,final,hk⟩ j i hself)
    | dormant =>
        have h := s.property
        rw [hk] at h
        cases h
  obtain ⟨phase,hkey⟩ := hidle
  rcases DelayStructuralSerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = prefixOutgoing (keyOf s.val) i := by
      simpa only [prefixOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have hmem : u ∈ starInventory.fibre (rot j (prefixOutgoing (keyOf s.val) i).opposite)
        (some (DelayDepositRepairLabels.boundaryRendered
          (.route μ p (.idle phase) (.tailEdge i.val)) j)) :=
      Inventory.mem_fibre.mpr ⟨hu,by simpa only [prefixEdge,hkey] using hr⟩
    obtain ⟨w,hw,he⟩ :=
      (R5StarDelayIdleRegistration.star_idle_edge_fibre
        μ p phase i.val j (prefixOutgoing (keyOf s.val) i).opposite u).mp hmem
    have hw' : w ∈ DelayStructuralInventory.delayFamily.fibre
        (prefixOutgoing (keyOf s.val) i).opposite
        (some (prefixEdge μ p (keyOf s.val) i.val)) := by
      simpa only [prefixEdge,hkey] using hw
    rw [DelayStructuralPrefixReceivers.delayFamily_prefixEdge_fibre μ p s.val
      s.property i more (DelayStructuralPrefixIndexed.internal_geometry s.val i more).2] at hw'
    obtain rfl := Finset.mem_singleton.mp hw'
    exact Or.inr (route_receiver μ p s (.prefix ⟨i.val+1,more⟩) j u
      (prefixOutgoing (keyOf s.val) i) he
      (DelayStructuralPrefixIndexed.internal_geometry s.val i more).2)
  · have hfin : prefixFinal μ p (keyOf s.val) =
        some (xm,.route μ p (keyOf s.val) .tailFork) := by
      rw [hkey]
      rfl
    rw [hfin] at hfinal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    have hs : DelayStructuralWest.continuing (keyOf s.val) = true := by
      rw [hkey]
      rfl
    have hm : u ∈ starInventory.fibre (rot j xp)
        (some (DelayDepositP5Boundary.framedQuery (.tail μ p (keyOf s.val)) j)) :=
      Inventory.mem_fibre.mpr ⟨hu,by
        simpa only [xm_opp, DelayDepositBoundaryEncoding.boundary_tail,
          DelayDepositP5Boundary.framedQuery, DelayDepositP5Boundary.querySpell] using hr⟩
    rw [DelayDepositRepairFibres.continuing_tail_fibre j μ p s.val hs] at hm
    exact Or.inr (route_receiver μ p s (.tailFork hs) j u xm
      (Finset.mem_singleton.mp hm).symm rfl)

private theorem route_contact (μ : Mode) (p : Parity) (s : LiveState)
    (r : Role (keyOf s.val)) (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) (g : Label)
    (hself : dlyRenderedTile j (roleTile μ p (keyOf s.val) r) ∈ starInventory.stock)
    (hu : u ∈ starInventory.stock)
    (hf : roleTile μ p (keyOf s.val) r d = some g)
    (hr : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j)) :
    d = routeInput (keyOf s.val) r ∨ NativeReceiver j u d := by
  cases r with
  | «prefix» i => exact prefix_contact μ p s i j u d g hself hu hf hr
  | tailFork hs => exact fork_route_contact μ p s hs true j u d g hu hf hr
  | lowerFirst hs i => exact lower_contact μ p s hs true i j u d g hu hf hr
  | lowerMiddle hs i => exact lower_contact μ p s hs false i j u d g hu hf hr
  | west hs i => exact west_contact μ p s hs i j u d g hu hf hr
  | middleFork hs => exact fork_route_contact μ p s hs false j u d g hu hf hr
  | head hs i => exact head_contact μ p s hs i j u d g hu hf hr


theorem idle_reset_native_child (μ : Mode) (p : Parity) (q : DState)
    (phase : Nat) (hq : keyOf q = .idle phase) :
    ∃ a : NativeSrc,
      nativeTile a = DelayStructuralPassDriver.headTile μ p q ∧
      nativeInput a = ym := by
  have hlive : (keyOf q).live = true := by rw [hq]; rfl
  let i := DelayStructuralRouteEntry.firstIndex 31 0 (keyOf q) hlive
  refine ⟨.inr ⟨(μ,p,⟨q,hlive⟩), .prefix i⟩, ?_, ?_⟩
  · exact (DelayStructuralExitReceivers.headTile_eq_first μ p q hlive).symm
  · change FanStructuralGuide.toward
      (DelayStructuralRoutePrefix.point (prefixPoints 31 0 (keyOf q)) i)
      (31,1,0) = ym
    have hp : DelayStructuralRoutePrefix.point
        (prefixPoints 31 0 (keyOf q)) i = (31,2,0) :=
      DelayStructuralRouteEntry.getElem_zero_of_head _ _
        (DelayStructuralRouteEntry.prefixPoints_head 31 0 (keyOf q) hlive)
        (DelayStructuralRouteEntry.prefixPoints_pos 31 0 (keyOf q) hlive)
    rw [hp]
    rfl



theorem boundary_not_port (j : Fin 4) (g : Label) :
    ¬ R5SeedRootedNative.portP (DelayDepositRepairLabels.boundaryRendered g j) := by
  have hs : R5FamilyAlphabetPresenter.NP.Stem
      (DelayDepositRepairLabels.boundaryRendered g j) := by
    change R5FamilyAlphabetPresenter.NP.Stem (FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotLabel j (FamilyF0DelayTagged.taggedSpell g)))
    apply R5FamilyAlphabetPresenter.NP.render_stem
    simpa only [FrameAction.standard_rotLabel, FrameAction.tagAdd,
      Equiv.coe_fn_mk] using
      R5FamilyAlphabetPresenter.NP.FLCTrv.delay_taggedSpell_stem g
  rintro ⟨k, hk⟩
  rw [R5StarOrientationResidueGate.port_eq] at hk
  exact hs.not_port k hk

theorem face_not_port (j : Fin 4) (t : PhysicalTile 3 Label)
    (e : Direction 3) (l : String)
    (hf : dlyRenderedTile j t e = some l) :
    ¬ R5SeedRootedNative.portP l := by
  rw [dlyRenderedTile_face] at hf
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact boundary_not_port j g

theorem no_port_face (j : Fin 4) (t : PhysicalTile 3 Label) (e : Direction 3) :
    ¬ R5StarOrientationCone.PortFace (dlyRenderedTile j t) e := by
  rintro ⟨_, l, hl, hp⟩
  exact face_not_port j t _ l hl hp


namespace DecisionFork
open DelayDepositRepairStock DelayDepositRepairInternal DelayDepositFBoundary

private theorem rot_zp (j : Fin 4) : rot j zp = zp := by
  fin_cases j <;> rfl

theorem lo3_receiver (mu : Mode) (p : Parity) (q : DState) (j : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hf : u zm = some
      (DelayDepositRepairLabels.boundaryRendered (.north mu (.lo p q 3)) j)) :
    u = dlyRenderedTile j (DelayStructuralPassDriver.luTile mu p q) := by
  have hm : u ∈ starInventory.fibre zm
      (some (DelayDepositRepairLabels.boundaryRendered (.north mu (.lo p q 3)) j)) :=
    Inventory.mem_fibre.mpr ⟨hu, hf⟩
  rw [R5StarDelayTailRegistration.star_lo3_fibre] at hm
  exact Finset.mem_singleton.mp hm

def ForkCase (mu : Mode) (p : Parity) (q : DState) (j : Fin 4)
    (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  e = rot j xm ∨
  (u = dlyRenderedTile j (DelayStructuralPassDriver.luTile mu p q) ∧
    e.opposite = zm) ∨
  (∃ phase : Nat, keyOf q = .idle phase ∧
    u = dlyRenderedTile j (DelayStructuralPassDriver.headTile mu p q) ∧
    e.opposite = rot j ym) ∨
  ∃ a : DelayDepositRepairStock.Params,
    a.1 = mu ∧ a.2.1 = p ∧ a.2.2.val = q ∧
    u = newTile a j (DelayDepositRepairInternal.firstIndex a) ∧
    e.opposite = rot j ym

theorem fork_positive_contact (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (j : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (dlyRenderedTile j (DelayStructuralStation.forkTile mu p s b)) u e) :
    ForkCase mu p (delta s b).2 j u e := by
  obtain ⟨d, rfl⟩ := (rot j).surjective e
  obtain ⟨L, hX, hY⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  rw [dlyRenderedTile_face] at hX
  simp only [Equiv.symm_apply_apply] at hX
  obtain ⟨g, hg, hgL⟩ := Option.map_eq_some_iff.mp hX
  rw [← hgL] at hY
  by_cases hi : d = xm
  · exact Or.inl (congrArg (rot j) hi)
  by_cases hz : d = zp
  · subst d
    have hlabel : g = .north mu (.lo p (delta s b).2 3) := by
      simpa [DelayStructuralStation.forkTile,xp,xm,yp,ym,zp,zm] using hg.symm
    subst g
    have hrecv : u zm = some
        (DelayDepositRepairLabels.boundaryRendered
          (.north mu (.lo p (delta s b).2 3)) j) := by
      simpa only [rot_zp_opp] using hY
    exact Or.inr (Or.inl
      ⟨lo3_receiver mu p (delta s b).2 j u hu hrecv, by rw [rot_zp]; rfl⟩)
  have hy : d = yp := by
    by_contra hne
    simp only [DelayStructuralStation.forkTile, if_neg hi, if_neg hz,
      if_neg hne] at hg
    cases hg
  subst d
  have hlabel : g = .resetStart mu p (resetToken (delta s b).2) := by
    simpa [DelayStructuralStation.forkTile,xp,xm,yp,ym,zp,zm] using hg.symm
  subst g
  have hrecv : u (rot j ym) =
      some (DelayDepositP5Boundary.framedQuery
        (.reset mu p (resetToken (delta s b).2)) j) := by
    simpa only [rot_yp_opp, DelayDepositBoundaryEncoding.boundary_reset,
      DelayDepositP5Boundary.framedQuery, DelayDepositP5Boundary.querySpell] using hY
  have hdir : (rot j yp).opposite = rot j ym :=
    (frame_opposite j yp).symm
  cases hkey : keyOf (delta s b).2 with
  | dormant =>
      have hf : u (rot j ym) =
          some (DelayDepositP5Boundary.framedQuery
            (.reset mu p (.dormant (delta s b).2)) j) := by
        simpa only [resetToken, hkey] using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (DelayDepositP5Boundary.framedQuery
            (.reset mu p (.dormant (delta s b).2)) j)) :=
        Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [DelayDepositRepairFibres.dormant_reset_empty] at hm
      exact False.elim (Finset.notMem_empty u hm)
  | idle phase =>
      have hf : u (rot j ym) =
          some (DelayDepositP5Boundary.framedQuery
            (.reset mu p (.live (keyOf (delta s b).2))) j) := by
        simpa only [resetToken, hkey] using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (DelayDepositP5Boundary.framedQuery
            (.reset mu p (.live (keyOf (delta s b).2))) j)) :=
        Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [DelayDepositRepairFibres.idle_reset_fibre j mu p (delta s b).2 phase hkey] at hm
      exact Or.inr (Or.inr (Or.inl ⟨phase, hkey, Finset.mem_singleton.mp hm, hdir⟩))
  | deposit phase bit first final =>
      let a : DelayDepositRepairStock.Params :=
        (mu, p, ⟨(delta s b).2, ⟨phase, bit, first, final, hkey⟩⟩)
      have hf : u (rot j ym) =
          some (DelayDepositP5Boundary.framedQuery
            (.reset a.1 a.2.1 (.live (DelayDepositRepairStock.key a))) j) := by
        simpa only [a, DelayDepositRepairStock.key, resetToken, hkey] using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (DelayDepositP5Boundary.framedQuery
            (.reset a.1 a.2.1 (.live (DelayDepositRepairStock.key a))) j)) :=
        Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [DelayDepositRepairFibres.deposit_reset_fibre a j] at hm
      exact Or.inr (Or.inr (Or.inr
        ⟨a, rfl, rfl, rfl, Finset.mem_singleton.mp hm, hdir⟩))
end DecisionFork


namespace Travel
open DelayDepositTravelBoundary
open R5StarTrvStationOrient (strTile)
open R5Lift1J (Ent readerTileL)
open R5TravelJ (entsT)
open TravelTrvR5Control (written)

def TRVChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (j : Fin 4) (mu : Mode) (p : Parity) (b : Bool) (en : Ent),
    en ∈ entsT p b (written (TravelTrvR5Control.initial (travelMode mu)) b) ∧
    FrozenFrames.tile j
      (strTile p (TravelTrvR5Control.initial (travelMode mu)) b en) = u ∧
    e.opposite = R5StarTrvStationOrient.rot j en.ind

private def luEntry : Ent := ⟨(-1, 1, 1), readerTileL false .lu, zm⟩
private def lnEntry : Ent := ⟨(0, 1, 1), readerTileL false .ln, xm⟩

private theorem luEntry_mem (p : Parity) (w : Bool) :
    luEntry ∈ entsT p false w := by
  change luEntry ∈ luEntry :: _
  exact List.mem_cons_self

private theorem lnEntry_mem (p : Parity) (w : Bool) :
    lnEntry ∈ entsT p false w := by
  change lnEntry ∈ _ :: lnEntry :: _
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem luEntry_tile (p : Parity) (s : TravelTrvR5Control.State) :
    strTile p s false luEntry = TravelTrvR5Reader.readerTile p s false .lu := by
  exact (R5TravelJ.readerTile_eqT p s false .lu).symm

private theorem lnEntry_tile (p : Parity) (s : TravelTrvR5Control.State) :
    strTile p s false lnEntry = TravelTrvR5Reader.readerTile p s false .ln := by
  exact (R5TravelJ.readerTile_eqT p s false .ln).symm

theorem renderedLU_child (j : Fin 4) (mu : Mode) (p : Parity)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (ht : renderedLU j mu p = u) (hd : e.opposite = zm) : TRVChild u e := by
  refine ⟨j, mu, p, false, luEntry, luEntry_mem p _, ?_, ?_⟩
  · rw [luEntry_tile]
    exact ht
  · change e.opposite = R5StarTrvStationOrient.rot j zm
    rw [show R5StarTrvStationOrient.rot j zm = zm from by fin_cases j <;> rfl]
    exact hd

theorem travelLU_positive_contact (j : Fin 4) (mu : Mode) (p : Parity)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (renderedLU j mu p) u e) :
    e = zm ∨ TRVChild u e := by
  let S := TravelTrvR5Control.initial (travelMode mu)
  have rsurj : Function.Surjective (R5StarTrvStationOrient.rot j) :=
    (FrameAction.dirPerm (QT.rhoPow j.val)).surjective
  obtain ⟨d, rfl⟩ := rsurj e
  obtain ⟨L, hX, hY⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hsupp : d = zm ∨ d = xp := by
    have hX' := hX
    rw [renderedLU, FrozenFrames.tile_apply] at hX'
    simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply] at hX'
    obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp hX'
    simp only [initialLU, TravelTrvR5Reader.readerTile] at ha
    by_cases hz : d = zm
    · exact Or.inl hz
    by_cases hx : d = xp
    · exact Or.inr hx
    · simp only [hz, hx] at ha
      cases ha
  rcases hsupp with rfl | rfl
  · left
    fin_cases j <;> rfl
  · right
    have hd : (R5StarTrvStationOrient.rot j xp).opposite =
        R5StarTrvStationOrient.rot j xm := by
      exact (DelayDepositRepairInternal.frame_opposite j xp).symm
    have hb :
        renderedLU j mu p (R5StarTrvStationOrient.rot j xp) =
          FrozenFrames.tile j (strTile p S false lnEntry)
            (R5StarTrvStationOrient.rot j xm) := by
      rw [lnEntry_tile, renderedLU, FrozenFrames.tile_apply, FrozenFrames.tile_apply]
      simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply]
      exact congrArg (Option.map (FrozenFrames.label j))
        (TravelTrvR5Reader.lu_to_ln p S false)
    have hf : u (R5StarTrvStationOrient.rot j lnEntry.ind) =
        FrozenFrames.tile j (strTile p S false lnEntry)
          (R5StarTrvStationOrient.rot j lnEntry.ind) := by
      change u (R5StarTrvStationOrient.rot j xm) =
        FrozenFrames.tile j (strTile p S false lnEntry) (R5StarTrvStationOrient.rot j xm)
      calc
        u (R5StarTrvStationOrient.rot j xm) = some L := by simpa only [hd] using hY
        _ = renderedLU j mu p (R5StarTrvStationOrient.rot j xp) := hX.symm
        _ = FrozenFrames.tile j (strTile p S false lnEntry)
            (R5StarTrvStationOrient.rot j xm) := hb
    have hu' := R5StarTrvStationRegistration.star_station p S false lnEntry
      (lnEntry_mem p (written S false)) u hu j hf
    exact ⟨j, mu, p, false, lnEntry, lnEntry_mem p _, hu'.symm, hd⟩
end Travel


/-- The installed-star membership of a rendered native occurrence. -/
def InStar (j : Fin 4) (a : NativeSrc) : Prop :=
  dlyRenderedTile j (nativeTile a) ∈ starInventory.stock

/-- Every original installed native role is retained, including aliases.
The second constructor preserves the old retained block's first TRV LU.
The native index is bundled with its installed-star witness. -/
inductive Src where
  | native (j : Fin 4) (p : { a : NativeSrc // InStar j a })
  | travelLU (j : Fin 4) (μ : Mode) (p : Parity)

def tileRaw : Src → PhysicalTile 3 String
  | .native j p => dlyRenderedTile j (nativeTile p.1)
  | .travelLU j μ p => DelayDepositTravelBoundary.renderedLU j μ p

def input : Src → Direction 3
  | .native j p => rot j (nativeInput p.1)
  | .travelLU _ _ _ => zm

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .native j p => by
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (native_hin p.1)
      change (dlyRenderedTile j (nativeTile p.1) (rot j (nativeInput p.1))).isSome = true
      rw [dlyRenderedTile_face]
      simp only [Equiv.symm_apply_apply, hg, Option.map_some, Option.isSome_some]
  | .travelLU j μ p =>
      R5StarOrientationDelayRetained.hin (.travelLU j μ p)

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .native j p => no_port_face j (nativeTile p.1) _
  | .travelLU j μ p => R5StarOrientationSplicePort.hinOK_travelLU j μ p

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .native _ p => p.2
  | .travelLU j μ p =>
      R5StarOrientationDelayRetained.star_mem (.travelLU j μ p)

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- Coverage of every installed native DELAY tile. -/
theorem source_complete (j : Fin 4) (t : PhysicalTile 3 Label)
    (ht : t ∈ DelayStructuralInventory.delayFamily.stock)
    (hstar : dlyRenderedTile j t ∈ starInventory.stock) :
    ∃ s : Src, tileRaw s = dlyRenderedTile j t := by
  obtain ⟨a,rfl⟩ := native_complete t ht
  exact ⟨.native j ⟨a, hstar⟩, rfl⟩

/-- Source occurrence coverage also retains the original input. -/
theorem indexed_coverage (j : Fin 4) (a : NativeSrc)
    (hstar : dlyRenderedTile j (nativeTile a) ∈ starInventory.stock) :
    ∃ s : Src, tileRaw s = dlyRenderedTile j (nativeTile a) ∧
      input s = rot j (nativeInput a) :=
  ⟨.native j ⟨a, hstar⟩, rfl, rfl⟩

/-- The exact first repaired deposit tile and its original input. -/
def NChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (a : DelayDepositRepairStock.Params) (j : Fin 4),
    DelayDepositRepairStock.newTile a j (DelayDepositRepairInternal.firstIndex a) = u ∧
    e.opposite = rot j
      (DelayDepositRepairStock.newInputFace a (DelayDepositRepairInternal.firstIndex a))

/-- An actual entry of the initial-H TRV station, with its original input. -/
abbrev TRVChild := Travel.TRVChild

/-- The installed TDM station component, as its own committed source carrier. This alternative
is not emitted by a native DELAY face: `R5StarTdmRouteRegistration.raw_tdm_terminal_delay_node`
proves that the cited TDM terminal boundary is *incoming* to DELAY, so no native DELAY branch
selects it. It is retained because the TDM block already exports a source carrier. -/
def TDMChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s' : R5StarOrientationTdm.Src,
    R5StarOrientationTdm.tileRaw s' = u ∧ e.opposite = R5StarOrientationTdm.input s'

/-- **The TDM block's first-DELAY child is a source of this block.**  The exact first repaired
DELAY tile `dlyRenderedTile f (luTile mu p initial)` is the native LU occurrence of the station
index zero, whose designated input is `zm`; this is the `DelayChild` handoff proved by
`R5StarOrientationTdm` (row 23). -/
theorem delayChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : R5StarOrientationTdm.DelayChild u e) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  obtain ⟨f, mu, p, hu, hd⟩ := h
  have hmem : dlyRenderedTile f
      (DelayStructuralPassDriver.luTile mu p DelayStructuralControl.initial)
      ∈ starInventory.stock :=
    R5StarOrientationTdm.delayChild_mem _ _ ⟨f, mu, p, rfl, hd⟩
  refine ⟨.native f ⟨.inl (lu_index mu p DelayStructuralControl.initial), ?_⟩, ?_, ?_⟩
  · simpa only [InStar, lu_index_tile, DelayStructuralPassDriver.luTile] using hmem
  · show dlyRenderedTile f (nativeTile (.inl (lu_index mu p DelayStructuralControl.initial))) = u
    rw [hu, lu_index_tile, DelayStructuralPassDriver.luTile]
  · show e.opposite = rot f (nativeInput (.inl (lu_index mu p DelayStructuralControl.initial)))
    rw [lu_index_input, rot_zm]
    exact hd

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      NChild u e ∨ TRVChild u e ∨ TDMChild u e

private theorem source_child (j : Fin 4) (a : NativeSrc)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (ht : dlyRenderedTile j (nativeTile a) = u)
    (hi : e.opposite = rot j (nativeInput a)) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  exact ⟨.native j ⟨a, by simpa only [InStar, ht] using hu⟩, ht, hi⟩

private theorem native_receiver_child (j : Fin 4)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (hu : u ∈ starInventory.stock) (h : NativeReceiver j u d) :
    ∃ s' : Src, tileRaw s' = u ∧ (rot j d).opposite = input s' := by
  obtain ⟨a,ht,hi⟩ := h
  apply source_child j a u (rot j d) hu ht
  exact (DelayDepositRepairInternal.frame_opposite j d).symm.trans
    (congrArg (rot j) hi.symm)

/-- Whole-star cone law for every installed original native DELAY source. -/
theorem native_case (j : Fin 4) (p : { a : NativeSrc // InStar j a }) :
    Case (.native j p) := by
  obtain ⟨a, hstar⟩ := p
  intro u e hu hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (dlyRenderedTile j (nativeTile a)) u e at hpos
  obtain ⟨d,rfl⟩ := (rot j).surjective e
  obtain ⟨L,hX,hY⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  rw [dlyRenderedTile_face] at hX
  simp only [Equiv.symm_apply_apply] at hX
  obtain ⟨g,hg,hgL⟩ := Option.map_eq_some_iff.mp hX
  have receive : u (rot j d.opposite) =
      some (DelayDepositRepairLabels.boundaryRendered g j) := by
    rw [DelayDepositRepairInternal.frame_opposite, hgL]
    exact hY
  cases a with
  | inl a =>
      rcases a with ⟨⟨μ,p,s,b⟩,i⟩
      rcases station_contact μ p s b i j d g hg u hu receive with back | child | fork
      · exact Or.inl (congrArg (rot j) back)
      · exact Or.inr (Or.inl (native_receiver_child j u d hu child))
      · have forkPositive : 0 < bondStrength R5Platform.glue.interactionLaw
            (dlyRenderedTile j (DelayStructuralStation.forkTile μ p s b)) u (rot j d) := by
          change 0 < bondStrength R5Platform.glue.interactionLaw
            (dlyRenderedTile j ((stationList μ p s b)[i.val]'i.isLt).2)
            u (rot j d) at hpos
          rw [fork.1] at hpos
          exact hpos
        rcases DecisionFork.fork_positive_contact μ p s b j u (rot j d) hu forkPositive
          with back | lo | idle | deposit
        · exact Or.inl (back.trans (congrArg (rot j) fork.2.symm))
        · apply Or.inr
          apply Or.inl
          apply source_child j (.inl (lu_index μ p (delta s b).2)) u (rot j d) hu
          · exact lo.1.symm
          · rw [lu_index_input]
            have hz : rot j zm = zm := by fin_cases j <;> rfl
            rw [hz]
            exact lo.2
        · obtain ⟨phase,hkey,ht,hi⟩ := idle
          obtain ⟨a,ha,hinput⟩ := idle_reset_native_child μ p (delta s b).2 phase hkey
          apply Or.inr
          apply Or.inl
          apply source_child j a u (rot j d) hu
          · rw [ha]
            exact ht.symm
          · rw [hinput]
            exact hi
        · obtain ⟨a,_hmode,_hparity,_hstate,ht,hi⟩ := deposit
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨a,j,ht.symm,?_⟩
          rw [DelayDepositRepairInternal.newInputFace_first]
          exact hi
  | inr a =>
      rcases a with ⟨⟨μ,p,s⟩,r⟩
      rcases route_contact μ p s r j u d g hstar hu hg receive with back | child
      · exact Or.inl (congrArg (rot j) back)
      · exact Or.inr (Or.inl (native_receiver_child j u d hu child))

/-- Every source of the full row-20 block satisfies its cone clause. -/
theorem case : ∀ s : Src, Case s
  | .native j p => native_case j p
  | .travelLU j μ p => by
      intro u e hu hpos
      rcases Travel.travelLU_positive_contact j μ p u e hu hpos with back | child
      · exact Or.inl back
      · exact Or.inr (Or.inr (Or.inr (Or.inl child)))

private theorem continuing_live (k : DKey)
    (hk : DelayStructuralWest.continuing k = true) : k.live = true := by
  cases k with
  | idle phase => rfl
  | deposit phase bit first final => rfl
  | dormant => simp [DelayStructuralWest.continuing] at hk

/-- Conservative extension of all three original retained-source constructors. -/
def ofRetained : R5StarOrientationDelayRetained.Src → Src
  | .idle μ p a j =>
      .native j ⟨
        .inr ⟨(μ,p,⟨a.val,R5StarOrientationDelayIdleTerminal.idle_live a⟩),
          .prefix (R5StarOrientationDelayIdleTerminal.lastIndex a)⟩,
        R5StarOrientationDelayRetained.star_mem (.idle μ p a j)⟩
  | .tailFork μ p s hs j =>
      .native j ⟨
        .inr ⟨(μ,p,⟨s,continuing_live (keyOf s) hs⟩),.tailFork hs⟩,
        R5StarOrientationDelayRetained.star_mem (.tailFork μ p s hs j)⟩
  | .travelLU j μ p => .travelLU j μ p

theorem ofRetained_tile (s : R5StarOrientationDelayRetained.Src) :
    tileRaw (ofRetained s) = R5StarOrientationDelayRetained.tileRaw s := by
  cases s <;> rfl

theorem ofRetained_input (s : R5StarOrientationDelayRetained.Src) :
    input (ofRetained s) = R5StarOrientationDelayRetained.input s := by
  cases s <;> rfl


end
end Tile.Section4.Round3.R5StarOrientationDelay

#print axioms Tile.Section4.Round3.R5StarOrientationDelay.case
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.hin
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.source_complete
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.delayChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationDelay.ofRetained_tile
