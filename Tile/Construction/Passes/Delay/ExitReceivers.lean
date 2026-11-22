/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.GuideFork

@[expose] public section


/-! Whole-family receivers for both physical exits of a DELAY station.
The outgoing reset and launch aliases are retained; the queried opposite
faces distinguish them from their producers. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.ReturnIndexed
open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute
open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

/-- Wires used by either station exit: next-reader launch or keyed reset start. -/
def isExitWire : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.lo _ _ 3) | .resetStart .. => true
  | _ => false

def NoExitWire (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isExitWire g = true → t e ≠ some g

private theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

private theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

private theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

private theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

private theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

private theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

private theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

private theorem noExitWire_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoExitWire (guideTile μ p s i) := by
  intro e g hg hf
  simp only [guideTile] at hf
  split_ifs at hf <;> first
    | exact exitWireLabel_false hf rfl hg
    | contradiction

private theorem nativeReturn_exit_blank (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    x.2 e ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noExitWire_nativeReturnPath μ p s b x hp e g hg
  · obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp ht
    cases p <;> simp [evenLoTail,oddLoTail] at hr
    · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]
    · rcases hr with ⟨rfl,rfl⟩
      rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]

theorem noExitWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k)
    (hn : ∀ i, r ≠ .prefix i) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    roleTile μ p k r e ≠ some g := by
  have exclude : ∀ l, isExitWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i => exact False.elim (hn i rfl)
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact exitWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      rcases he with rfl | rfl <;> simp [zm,ym,zp] at hd

/-- On an exit-receiver face, the complete family reduces to reader roles
or keyed prefix roles. Other station/route sources are excluded structurally. -/
theorem exit_wire_source (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock)
    (e : Direction 3) (he : e = zm ∨ e = ym) (g : Label)
    (hg : isExitWire g = true) (hf : t e = some g) :
    (∃ μ p s b r, t = readerTile μ p s b r) ∨
    (∃ (μ : Mode) (p : Parity) (u : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState),
      ∃ i, t = prefixTile μ p (keyOf u.val) 31 0 i) := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hr | hs) | ht) | hg₀) | hfork
    · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
      exact Or.inl ⟨μ,p,s,b,r,(congrArg Prod.snd heq).symm⟩
    · exact False.elim (noExitWire_nativeStorePiece μ p s b (q,t) hs e g hg hf)
    · exact False.elim (nativeReturn_exit_blank μ p s b (q,t) ht e he g hg hf)
    · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg₀
      exact False.elim (noExitWire_guideTile μ p (delta s b).2 i e g hg
        ((congrFun (congrArg Prod.snd heq) e).trans hf))
    · have heq : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [heq] at hf
      rcases he with rfl | rfl <;> simp [forkTile,zm,ym,xm,zp,yp] at hf
  · obtain ⟨⟨⟨μ,p,u⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf u.val) r = t at heq
    by_cases hp : ∃ i, r = .prefix i
    · obtain ⟨i,rfl⟩ := hp
      exact Or.inr ⟨μ,p,u,i,heq.symm⟩
    · exact False.elim (noExitWire_roleTile μ p (keyOf u.val) r
        (by intro i hi; exact hp ⟨i,hi⟩) e he g hg ((congrFun heq e).trans hf))

private theorem prefix_no_launch (μ ν : Mode) (p q : Parity)
    (k : DKey) (next : DState) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3) :
    prefixTile μ p k 31 0 i e ≠ some (.north ν (.lo q next 3)) := by
  apply serialTile_ne_face
  · intro h; cases h
  · intro n; cases k <;> intro h <;> cases h
  · intro d l hf hd
    cases k with
    | idle ph => simp [prefixFinal] at hf; rcases hf with ⟨rfl,rfl⟩; intro h; cases h
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hf <;> rcases hf with ⟨rfl,rfl⟩ <;> intro h <;> cases h
    | dormant => simp [prefixFinal] at hf

/-- The next-reader launch fibre in the complete operational stock. Every
control state has its reader tile, independent of predecessor reachability. -/
theorem delayFamily_launch_fibre (μ : Mode) (p : Parity) (next : DState) :
    delayFamily.fibre zm (some (.north μ (.lo p next 3))) =
      {Tile.Construction.Passes.Delay.Driver.luTile μ p next} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht zm (Or.inl rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp [readerTile,zm,xm,xp,ym,yp,zp] at hf
      case branchBack =>
        cases b <;> simp [zm, ym, yp] at hf
      rcases hf with ⟨rfl,rfl,rfl⟩
      exact Finset.mem_singleton.mpr rfl
    · exact False.elim (prefix_no_launch ν μ q p (keyOf u.val) next i zm hf)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,next,false,readerPos false .lu,?_⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨.lu,by simp,rfl⟩
    · simp [Tile.Construction.Passes.Delay.Driver.luTile,readerTile]

private theorem prefix_reset_decode (μ ν : Mode) (p q : Parity)
    (k target : DKey) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3)
    (hf : prefixTile μ p k 31 0 i e = some (.resetStart ν q (.live target))) :
    μ = ν ∧ p = q ∧ k = target ∧ i.val = 0 := by
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (prefixPoints 31 0 k) i) (prior (prefixPoints 31 0 k) (31,1,0) i)
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hf
      have hh := Label.resetStart.inj (Option.some.inj hf)
      exact ⟨hh.1,hh.2.1,ResetToken.live.inj hh.2.2,hz⟩
    · simp only [hz,↓reduceIte] at hf
      cases k <;> simp [prefixEdge] at hf
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hi : i.val + 1 < (prefixPoints 31 0 k).length
    · simp only [hi,dite_true] at hf
      split_ifs at hf <;> cases k <;> simp [prefixEdge] at hf
    · simp only [hi,dite_false] at hf
      cases k with
      | idle ph => simp [prefixFinal] at hf
      | dormant => simp [prefixFinal] at hf
      | deposit ph bit first final => cases final <;> simp [prefixFinal] at hf

/-- The driver's live reset head is the first actual keyed prefix tile. -/
theorem headTile_eq_first (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    Tile.Construction.Passes.Delay.Driver.headTile μ p next =
      prefixTile μ p (keyOf next) 31 0 (firstIndex 31 0 (keyOf next) hlive) := by
  have hn := prefixPoints_pos 31 0 (keyOf next) hlive
  have hh : (List.finRange (prefixPoints 31 0 (keyOf next)).length).head? =
      some (firstIndex 31 0 (keyOf next) hlive) := by
    rw [List.head?_eq_getElem?]
    simp [List.finRange,List.getElem?_ofFn,firstIndex,hn]
  simp [Tile.Construction.Passes.Delay.Driver.headTile,prefixPiece,List.head?_map,hh]

/-- A live reset key has exactly its source prefix head as receiver on ym.
This is the complete typed DELAY family, not a route-local inventory. -/
theorem delayFamily_reset_fibre (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    delayFamily.fibre ym (some (.resetStart μ p (.live (keyOf next)))) =
      {Tile.Construction.Passes.Delay.Driver.headTile μ p next} := by
  rw [headTile_eq_first μ p next hlive]
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht ym (Or.inr rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [readerTile] at hf <;>
        split_ifs at hf <;> simp_all
    · obtain ⟨hν,hq,hkey,hi⟩ := prefix_reset_decode ν μ q p
        (keyOf u.val) (keyOf next) i ym hf
      subst ν
      subst q
      apply Finset.mem_singleton.mpr
      have aux : ∀ (k k' : DKey) (h : k = k')
          (i : Fin (prefixPoints 31 0 k).length)
          (j : Fin (prefixPoints 31 0 k').length),
          i.val = j.val → prefixTile μ p k 31 0 i = prefixTile μ p k' 31 0 j := by
        intro k k' h
        subst k'
        intro i j hij
        rw [Fin.ext hij]
      exact aux _ _ hkey i (firstIndex 31 0 (keyOf next) hlive) hi
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      right
      exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨next,hlive⟩),.prefix (firstIndex 31 0 (keyOf next) hlive)⟩
    · exact first_prefix_receives μ p (keyOf next) hlive 31 0

#print axioms exit_wire_source
#print axioms delayFamily_launch_fibre
#print axioms delayFamily_reset_fibre

end Tile.Construction.Passes.Delay.ExitReceivers
