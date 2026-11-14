/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStationExclusion
public import Tile.Section4.U4.DelayStructuralRouteFacts
public import Tile.Section4.U4.DelayStructuralInventory
public import Tile.Section4.U4.DelayStructuralWestReceivers

@[expose] public section


/-! DELAY station tiles carry native north, guide, and reset labels only.
This source-piece proof excludes a west receiver before the route-family
fibre is lifted to the joint operational inventory. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStation

def NoWest (t : PhysicalTile 3 DelayStructuralCore.Label) : Prop :=
  ∀ (e : Direction 3) (w : DelayStructuralWest.WestLabel), t e ≠ some (.west w)

private theorem noWest_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : DelayStructuralCore.Label)
    (h₁ : ∀ w, g₁ ≠ .west w) (h₂ : ∀ w, g₂ ≠ .west w) :
    NoWest (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

private theorem noWest_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoWest (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_north_tile2 d₁ d₂ g₁ g₂ μ e (.west w)

theorem noWest_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : DelayStructuralReader.Role) : NoWest (readerTile μ p s b r) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_readerTile μ p s b r e (.west w)

theorem noWest_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ readerPiece μ p s b) : NoWest x.2 := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_readerPiece μ p s b x hx e (.west w)

theorem noWest_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoWest (guideTile μ p s i) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_guideTile μ p s i e (.west w)

theorem noWest_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ guidePiece μ p s) : NoWest x.2 := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_guidePiece μ p s x hx e (.west w)

private theorem noWest_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoWest (startTile μ p s b) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_startTile μ p s b e (.west w)

private theorem noWest_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoWest (startSecondTile μ p s b) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_startSecondTile μ p s b e (.west w)

private theorem noWest_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoWest (bridgeStartTile μ p s b) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_bridgeStartTile μ p s b e (.west w)

private theorem noWest_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoWest (northCornerTile μ p s b) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_northCornerTile μ p s b e (.west w)

private theorem noWest_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoWest (northRunTile μ p s b i) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_northRunTile μ p s b i e (.west w)

private theorem noWest_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_evenTerminal μ p s b x hx e (.west w)

private theorem noWest_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_oddTerminal μ p s b x hx e (.west w)

theorem noWest_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_rawStorePiece μ p s b x hx e (.west w)

private theorem noWest_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : NoWest t) :
    NoWest (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noWest_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_nativeStorePiece μ p s b x hx e (.west w)

private theorem noWest_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoWest (returnTile μ p s b i) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_returnTile μ p s b i e (.west w)

private theorem noWest_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoWest (changedReturnTile μ p s b i) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_changedReturnTile μ p s b i e (.west w)

private theorem noWest_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : NoWest t) : NoWest (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

private theorem noWest_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_evenLoTail μ p s b x hx e (.west w)

private theorem noWest_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_oddLoTail μ p s b x hx e (.west w)

theorem noWest_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_nativeReturnPath μ p s b x hx e (.west w)

theorem noWest_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoWest x.2 := by
  intro x hx e w
  exact DelayStructuralStationExclusion.noForbidden_nativeReturnPiece μ p s b x hx e (.west w)

theorem noWest_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoWest (forkTile μ p s b) := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_forkTile μ p s b e (.west w)

theorem noWest_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoWest x.2 := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_nativeStationPiece μ p s b x hx e (.west w)

theorem noWest_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ stationPiece μ p s b) : NoWest x.2 := by
  intro e w
  exact DelayStructuralStationExclusion.noForbidden_stationPiece μ p s b x hx e (.west w)

theorem stationFamily_noWest (e : Direction 3)
    (w : DelayStructuralWest.WestLabel)
    (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.west w) := by
  exact DelayStructuralStationExclusion.stationFamily_noForbidden e (.west w) t ht

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact DelayStructuralStationExclusion.stationFamily_noForbidden e (.route μ p k port) t ht

#check stationFamily_noWest
#print axioms stationFamily_noWest

end Tile.Section4.U4.DelayStructuralWestExclusion

/-!
The keyed west incoming port is received by its corresponding source west
role.  This module first excludes every other route role symbolically;
station-family exclusion and full-U4 transport remain separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.ATAM
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralWest
open Tile.Section4.U4.DelayStructuralWestReceivers
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation
open Tile.Section4.U4.DelayStructuralRouteRoles
open Tile.Section4.U4.DelayStructuralSerialReceivers
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralWestExclusion
open Tile.Section4.U4.DelayStructuralInventory

theorem incoming_ne_arrive (i : Fin 30) : incoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (incoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west_or_middle (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (port : WestPort) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k port))) :
    (∃ (h : continuing k' = true) (j : Fin 30), r = .west h j) ∨
      (∃ h : continuing k' = true, r = .middleFork h) := by
  cases r with
  | west h j => exact Or.inl ⟨h,j,rfl⟩
  | «prefix» j =>
      have h := serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
        (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
        (prefixFinal μ' p' k') j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; cases k' <;> simp [prefixEdge])
        (by
          intro d l hf hd
          cases k' with
          | idle phase =>
              simp [prefixFinal] at hf
              cases hf
              subst l
              simp
          | deposit phase bit first final =>
              cases final <;> simp [prefixFinal] at hf <;>
                cases hf <;> subst l <;> simp
          | dormant => simp [prefixFinal] at hf)
      exact False.elim (h hface)
  | tailFork h => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | lowerFirst h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
        (.route μ' p' k' (.lowerStart true))
        (fun n => .route μ' p' k' (.lowerEdge true n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | lowerMiddle h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
        (.route μ' p' k' (.lowerStart false))
        (fun n => .route μ' p' k' (.lowerEdge false n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | middleFork h => exact Or.inr ⟨h,rfl⟩
  | head h j =>
      have hn := serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
        (.route μ' p' k' .upperStart)
        (fun n => .route μ' p' k' (.headEdge n))
        (some (zp, nextLaunch μ' p' k')) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,zp] using hd))
      exact False.elim (hn hface)

theorem role_receiver_west (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (i : Fin 30) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k (incoming i)))) :
    ∃ (h : continuing k' = true) (j : Fin 30), r = .west h j := by
  obtain hwest | ⟨h,hr⟩ := role_receiver_west_or_middle μ μ' p p' k k' (incoming i) r hface
  · exact hwest
  · subst r
    simp [roleTile,middleForkTile,xp,xm,zm,zp] at hface
    have hp : incoming i = .arrive := (congrArg WestLabel.port hface).symm
    exact False.elim (incoming_ne_arrive i hp)

theorem routeFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    routeFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {DelayStructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Family.mem_stock.mp ht
    change roleTile μ' p' (keyOf s'.val) r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨h,j,hrole⟩ := role_receiver_west μ μ' p p'
      (keyOf s) (keyOf s'.val) i r hface
    subst r
    have hwest : label μ' p' (keyOf s'.val) (incoming j) =
        label μ p (keyOf s) (incoming i) := by
      simpa only [roleTile, DelayStructuralRouteContinuation.westTile,
        (west_faces μ' p' (keyOf s'.val) j).1, Option.map_some,
        Option.some.injEq, DelayStructuralCore.Label.west.injEq] using hface
    have hμ : μ' = μ := congrArg WestLabel.mode hwest
    have hp : p' = p := congrArg WestLabel.parity hwest
    have hk : keyOf s'.val = keyOf s := congrArg WestLabel.key hwest
    have hj : j = i := incoming_injective (congrArg WestLabel.port hwest)
    subst μ'; subst p'; subst j
    change DelayStructuralRouteContinuation.westTile μ p (keyOf s'.val) i ∈
      {DelayStructuralRouteContinuation.westTile μ p (keyOf s) i}
    simp [hk]
  · intro ht
    have ht' : t = DelayStructuralRouteContinuation.westTile μ p (keyOf s) i := by
      simpa using ht
    subst t
    have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [continuing, DKey.live]
    exact ⟨Family.gen_mem_stock routeFamily
      (⟨(μ,p,⟨s,hlive⟩),.west hs i⟩),
      by simp only [roleTile, DelayStructuralRouteContinuation.westTile,
        (west_faces μ p (keyOf s) i).1, Option.map_some]⟩

theorem delayFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {DelayStructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  have hstation : stationFamily.fibre xp
      (some (.west (label μ p (keyOf s) (incoming i)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hstock,hface⟩ := Family.mem_fibre.mp ht
    exact stationFamily_noWest xp (label μ p (keyOf s) (incoming i)) t hstock hface
  rw [delayFamily_fibre_union, hstation,
    routeFamily_west_fibre μ p s i hs]
  simp

/-- A west step has exactly the next structural west tile as receiver in the
joint local DELAY inventory. The full U4 String-stock lift is separate. -/
theorem mem_west_receivers_iff (S : System 3 DelayStructuralCore.Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (i : Fin 30)
    (hs : continuing (keyOf s) = true) (hi : i.val + 1 < 30)
    (t : PhysicalTile 3 DelayStructuralCore.Label) :
    t ∈ incomingTiles S
        (DelayStructuralRouteContinuation.westTile μ p (keyOf s) i) xm ↔
      t = DelayStructuralRouteContinuation.westTile μ p (keyOf s)
        ⟨i.val + 1,hi⟩ := by
  let j : Fin 30 := ⟨i.val + 1,hi⟩
  have hu : DelayStructuralRouteContinuation.westTile μ p (keyOf s) i xm =
      some (.west (label μ p (keyOf s) (incoming j))) := by
    change (DelayStructuralWest.westTile μ p (keyOf s) i xm).map
      DelayStructuralCore.Label.west = _
    rw [west_edge_matches μ p (keyOf s) i hi]
    rw [(west_faces μ p (keyOf s) j).1]
    simp [j]
  have hf := delayFamily_west_fibre μ p s j hs
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west (label μ p (keyOf s) (incoming j))))) ↔
      t = DelayStructuralRouteContinuation.westTile μ p (keyOf s) j
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west (label μ p (keyOf s) (incoming j))) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming j)))) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming j)))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hmember,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hmember,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west (label μ p (keyOf s) (incoming j)),hface,rfl,hpos _⟩

end Tile.Section4.U4.DelayStructuralWestJoint

#check Tile.Section4.U4.DelayStructuralWestJoint.role_receiver_west
#check Tile.Section4.U4.DelayStructuralWestJoint.routeFamily_west_fibre
#check Tile.Section4.U4.DelayStructuralWestJoint.delayFamily_west_fibre
#check Tile.Section4.U4.DelayStructuralWestJoint.mem_west_receivers_iff
#print axioms Tile.Section4.U4.DelayStructuralWestJoint.role_receiver_west
#print axioms Tile.Section4.U4.DelayStructuralWestJoint.routeFamily_west_fibre
#print axioms Tile.Section4.U4.DelayStructuralWestJoint.delayFamily_west_fibre
#print axioms Tile.Section4.U4.DelayStructuralWestJoint.mem_west_receivers_iff
