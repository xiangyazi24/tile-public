/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.GuideEntrance

@[expose] public section


/-! Compose the already verified guide with the actual DELAY prefix, then
close its final edge into the fork. Internal guide edges are not re-proved. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideFork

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

/-- The guide-to-fork wire shared by the final guide emitter and fork receiver. -/
def isGuideFork : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .guide _ _ _ .fork => true
  | _ => false

def NoGuideFork (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isGuideFork g = true → t e ≠ some g

private theorem guideForkLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isGuideFork l = false) (hg : isGuideFork g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem guideForkLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isGuideFork l = false)
    (hg : isGuideFork g = true) : False :=
  guideForkLabel_ne l g hl hg (Option.some.inj he)

private theorem noGuideFork_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isGuideFork g₁ = false) (h₂ : isGuideFork g₂ = false) :
    NoGuideFork (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideFork_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoGuideFork (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideForkLabel_false he rfl hg
      | contradiction

private theorem noGuideFork_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideFork (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideFork x.2 := by
  cases p
  · simp [rawStorePiece, noGuideFork_startTile, noGuideFork_bridgeStartTile,
      noGuideFork_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideFork_northRunTile μ .even s b i
    · exact noGuideFork_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideFork_startTile, noGuideFork_startSecondTile,
      noGuideFork_bridgeStartTile, noGuideFork_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideFork_northRunTile μ .odd s b i
    · exact noGuideFork_oddTerminal μ .odd s b (a, t) h

private theorem noGuideFork_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideFork t) :
    NoGuideFork (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideForkLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideFork_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideFork t := noGuideFork_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideFork_tile2 <;> simp [isGuideFork]
    · simpa only [hbridge] using noGuideFork_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideFork_changedStoreTile μ p s b q t ht

private theorem noGuideFork_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideFork (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
    | contradiction

private theorem noGuideFork_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideFork (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideForkLabel_false he rfl hg } <;> try contradiction
  exact noGuideFork_returnTile μ p s b i e g hg he

private theorem noGuideFork_changedLoTile_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoGuideFork t)
    (g : Label) (hg : isGuideFork g = true) :
    changedLoTile μ p s b q t xm ≠ some g := by
  simpa [changedLoTile,xm,xp,zp] using ht xm g hg

private theorem noGuideFork_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

private theorem noGuideFork_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideFork_changedReturnTile μ p s b i
    · apply noGuideFork_tile2 <;> simp [isGuideFork]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideFork_changedReturnTile μ p s b i

theorem noGuideFork_nativeReturnPiece_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (g : Label)
    (hg : isGuideFork g = true) : x.2 xm ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noGuideFork_nativeReturnPath μ p s b x hp xm g hg
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp ht
    have ht : NoGuideFork t := by
      cases p
      · exact noGuideFork_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideFork_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideFork_changedLoTile_xm μ p s b q t ht g hg

theorem noGuideFork_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoGuideFork (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideFork l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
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
      exact guideForkLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- Guide fork ports only occur on the final guide tile's east face, so no
guide tile can be a west-facing receiver of the fork wire. -/
theorem guideTile_no_fork_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (j : Fin 63) :
    guideTile μ p s j xm ≠ some (.guide ν q next .fork) := by
  intro hf
  obtain ⟨hμ,hp,hs⟩ := guide_receiver_label μ ν p q s next j xm .fork hf
  subst μ
  subst p
  subst s
  simp only [guideTile] at hf
  split_ifs at hf with hin hout
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (incoming j) = 63 at hc
    rw [portCode_incoming] at hc
    omega
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (outgoing j) = 63 at hc
    rw [portCode_outgoing] at hc
    have hj : j = 62 := Fin.ext (by omega)
    subst j
    have hd : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62)
        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint 62) = xp := by decide
    rw [hd] at hout
    exact (by decide : xm ≠ xp) hout

private theorem fork_receiver (μ ν : Mode) (p q : Parity)
    (s u : DState) (b c : Bool)
    (hf : forkTile ν q u c xm = some (.guide μ p (delta s b).2 .fork)) :
    forkTile ν q u c = forkTile μ p s b := by
  have he : ν = μ ∧ q = p ∧ (delta u c).2 = (delta s b).2 := by
    simpa [forkTile] using hf
  rcases he with ⟨rfl,rfl,hn⟩
  simp [forkTile,hn]

/-- The exact final guide receiver over the complete operational family.
Physical duplicates from transitions sharing a successor state collapse. -/
theorem delayFamily_guide_fork_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm (some (.guide μ p (delta s b).2 .fork)) =
      {forkTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (((hr | hs) | ht) | hg) | hfork
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        exact False.elim (noGuideFork_readerTile ν q u c r xm _ rfl
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noGuideFork_nativeStorePiece ν q u c (x,t) hs xm _ rfl hf)
      · exact False.elim (noGuideFork_nativeReturnPiece_xm ν q u c (x,t) ht _ rfl hf)
      · obtain ⟨j,_,he⟩ := List.mem_map.mp hg
        exact False.elim (guideTile_no_fork_xm ν μ q p (delta u c).2
          (delta s b).2 j ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · have he : t = forkTile ν q u c := congrArg Prod.snd hfork
        rw [he] at hf ⊢
        exact fork_receiver μ ν p q s u b c hf
    · obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile ν q (keyOf u.val) r = t at he
      exact False.elim (noGuideFork_roleTile ν q (keyOf u.val) r xm _ rfl
        ((congrFun he xm).trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,pos 31 1 0,?_⟩
      exact List.mem_append_right _ (by simp)
    · simp [forkTile]

/-- Final guide and fork moves in the driver frame. -/
def lastGuideMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  (pos 30 1 0,guideTile μ p next 62)

def forkMove (μ : Mode) (p : Parity) (s : DState) (b : Bool) : PhysicalMove 3 Label :=
  (pos 31 1 0,forkTile μ p s b)

private theorem guide_last_tile (μ : Mode) (p : Parity) (next : DState) :
    guideTile μ p next 62 = tile2 xm (.guide μ p next (.edge 61))
      xp (.guide μ p next .fork) := by
  have hc : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62 = (30,1,0) := by decide
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.prevPoint 62 = (29,1,0) := by decide
  have hn : Tile.Construction.Passes.Fan.StructuralGuide.nextPoint 62 = (31,1,0) := by decide
  funext e
  simp [guideTile,hc,hp,hn,incoming,outgoing,tile2,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,xm,xp]
  rfl

/-- The final guide step into the physical fork, using its full-family fibre. -/
theorem guide_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (A : Finset (Position 3)) (hprev : pos 29 1 0 ∈ A)
    (hvacant : pos 31 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨lastGuideMove μ p (delta s b).2,xp,forkMove μ p s b⟩ := by
  simp only [lastGuideMove,guide_last_tile]
  refine ⟨?_,hvacant,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · simp only [indexedIncoming,tile2,show xp ≠ xm from by decide,
      ↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet),hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.guide μ p (delta s b).2 .fork)) ↔ _
    rw [←Tile.Construction.Family.Family.mem_fibre,delayFamily_guide_fork_fibre]
    rfl
  · intro e he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      funext i
      fin_cases i <;> rfl
    · right
      simp [indexedIncoming,tile2,hin,he]

/-- Adding occupied blockers preserves a route if its future destinations
avoid the added sites. The first route site is not a future destination. -/
theorem route_union_occupied (S : System 3 Label) (index : PortIndex 3 Label)
    (route : List (PhysicalMove 3 Label)) (B E : Finset (Position 3))
    (hroute : RouteOK S index B route)
    (hfresh : ∀ m ∈ route.tail, m.1 ∉ E) :
    RouteOK S index (B ∪ E) route := by
  induction route generalizing B with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨out,hstep⟩,htail⟩ := hroute
      constructor
      · refine ⟨out,hstep.1,?_,hstep.2.2.1,?_⟩
        · simp only [Finset.mem_union,not_or]
          exact ⟨hstep.2.1,hfresh next (by simp)⟩
        · intro e he
          rcases hstep.2.2.2 e he with hb | hz
          · exact Or.inl (Finset.mem_union_left _ hb)
          · exact Or.inr hz
      · have h := ih (insert current.1 B) htail
          (by intro m hm; exact hfresh m (by simp only [List.tail_cons]; exact List.mem_cons_of_mem
                                              _ hm))
        simpa only [Finset.insert_union] using h

private theorem guidePiece_first (μ : Mode) (p : Parity) (next : DState) :
    [firstGuideMove μ p next] ++ (guidePiece μ p next).drop 1 =
      guidePiece μ p next := by
  have hlen : 0 < (guidePiece μ p next).length := by simp [guidePiece]
  have h := List.drop_eq_getElem_cons hlen
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 0 = (8,1,0) := by decide
  simpa [guidePiece,firstGuideMove,hp] using h.symm

private theorem guidePiece_last (μ : Mode) (p : Parity) (next : DState) :
    (guidePiece μ p next).dropLast ++ [lastGuideMove μ p next] =
      guidePiece μ p next := by
  have hlen : (guidePiece μ p next).length = 63 := by simp [guidePiece]
  have hi : 62 < (guidePiece μ p next).length := by omega
  have hd : (guidePiece μ p next).drop 62 = [lastGuideMove μ p next] := by
    rw [List.drop_eq_getElem_cons hi]
    have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62 = (30,1,0) := by decide
    simp [guidePiece,lastGuideMove,hp]
  have hs := List.take_append_drop 62 (guidePiece μ p next)
  rw [hd] at hs
  rw [←hs]
  simp

private theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre)
        (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Reuse the checked 63-cell guide route in the actual prefix occupancy.
The only new cut condition is vacancy of its remaining destination cells. -/
theorem fullGuidePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (preLO : List (PhysicalMove 3 Label))
    (hsplit : preLO = preLO.dropLast ++ [lastLoMove μ p (delta s b).2])
    (prior : RouteOK S (canonicalIndex S.tileSet) A
      (preLO ++ [firstGuideMove μ p (delta s b).2]))
    (hfresh : ∀ m ∈ (guidePiece μ p (delta s b).2).drop 1,
      m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast)) :
    RouteOK S (canonicalIndex S.tileSet) A (preLO ++ guidePiece μ p (delta s b).2) := by
  have hg := Tile.Construction.Passes.Delay.GuideRoute.guidePiece_route
    S hstock hpositive μ p s b
  have hext := route_union_occupied S (canonicalIndex S.tileSet)
    (guidePiece μ p (delta s b).2) {pos 7 1 0}
    (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast)) hg
    (by simpa only [List.drop_one] using hfresh)
  have hocc : ({pos 7 1 0} : Finset (Position 3)) ∪
      Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast) =
      Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO) := by
    calc
      _ = Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
          (preLO.dropLast ++ [lastLoMove μ p (delta s b).2]) := by
        cases p <;> simp [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter,List.foldl_append,
            lastLoMove,loMove,loCount]
      _ = _ := congrArg (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A) hsplit.symm
  rw [hocc] at hext
  have hhead := guidePiece_first μ p (delta s b).2
  rw [←hhead] at hext
  have hr := route_splice S (canonicalIndex S.tileSet) A
    (preLO) (firstGuideMove μ p (delta s b).2)
    ((guidePiece μ p (delta s b).2).drop 1) prior hext
  change RouteOK S (canonicalIndex S.tileSet) A
    (preLO ++ guidePiece μ p (delta s b).2)
  rw [←hhead]
  exact hr

private theorem fullGuidePrefix_last (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label)) :
    ((preLO ++ guidePiece μ p (delta s b).2)).dropLast ++ [lastGuideMove μ p (delta s b).2] =
      (preLO ++ guidePiece μ p (delta s b).2) := by
  have hs := guidePiece_last μ p (delta s b).2
  have he : (preLO ++ guidePiece μ p (delta s b).2) = preLO ++
      (guidePiece μ p (delta s b).2).dropLast ++
        [lastGuideMove μ p (delta s b).2] := by
    rw [←hs]
    simp [List.append_assoc]
  rw [he]
  simp

private theorem mem_occupiedAfter (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A xs ↔ q ∈ A ∨ q ∈
        xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter]
  | cons x xs ih =>
    simpa [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter,ih,Finset.mem_insert,or_assoc,
        or_left_comm,or_comm]
      using ih (insert x.1 A)

/-- The previous guide cell at `(29,1,0)` is already in the actual prefix
before the final guide step; it is not an additional environment premise. -/
theorem guide_penultimate_occupied_parity (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label))
    (A : Finset (Position 3)) :
    pos 29 1 0 ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
        ((preLO ++ guidePiece μ p (delta s b).2)).dropLast := by
  have hlen : 61 < ((guidePiece μ p (delta s b).2).dropLast).length := by
    simp [guidePiece]
  have hm := List.getElem_mem hlen
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 61 = (29,1,0) := by decide
  have hm' : (pos 29 1 0,guideTile μ p (delta s b).2 61) ∈
      (guidePiece μ p (delta s b).2).dropLast := by
    simpa [guidePiece,hp] using hm
  rw [mem_occupiedAfter]
  right
  apply List.mem_map.mpr
  refine ⟨(pos 29 1 0,guideTile μ p (delta s b).2 61),?_,rfl⟩
  have hs := guidePiece_last μ p (delta s b).2
  rw [←hs]
  simpa [List.append_assoc] using List.mem_append_right (preLO) hm'


/-- Extend the complete source guide by its fork for either station parity.
The occupied predecessor is derived from guide61 in the accumulated prefix. -/
theorem fullForkPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label)) (A : Finset (Position 3))
    (hguide : RouteOK S (canonicalIndex S.tileSet) A
      (preLO ++ guidePiece μ p (delta s b).2))
    (hvacant : pos 31 1 0 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
      (preLO ++ guidePiece μ p (delta s b).2).dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A
      ((preLO ++ guidePiece μ p (delta s b).2) ++ [forkMove μ p s b]) := by
  have hs := fullGuidePrefix_last μ p s b preLO
  rw [←hs] at hguide
  have hlocal := guide_fork_localStep S hstock hpositive μ p s b
    (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
        (preLO ++ guidePiece μ p (delta s b).2).dropLast)
    (guide_penultimate_occupied_parity μ p s b preLO A) hvacant
  have h := route_splice S (canonicalIndex S.tileSet) A
    (preLO ++ guidePiece μ p (delta s b).2).dropLast
    (lastGuideMove μ p (delta s b).2) [forkMove μ p s b]
    hguide ⟨⟨xp,hlocal⟩,trivial⟩
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

open Tile.Construction.Passes.Delay.PassRouteRun
open Tile.Construction.Passes.Delay.ReaderRoute
open Tile.Construction.Passes.Delay.StorePrefix
open Tile.Construction.Passes.Delay.StoreBridge
open Tile.Construction.Passes.Delay.StoreCorner

#print axioms delayFamily_guide_fork_fibre
#print axioms guide_fork_localStep
#print axioms route_union_occupied
end Tile.Construction.Passes.Delay.GuideFork

#print axioms Tile.Construction.Passes.Delay.GuideFork.fullGuidePrefix_route

#print axioms Tile.Construction.Passes.Delay.GuideFork.fullForkPrefix_route
