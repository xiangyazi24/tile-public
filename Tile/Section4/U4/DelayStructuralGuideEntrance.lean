/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralLoRoute
public import Tile.Section4.U4.DelayStructuralGuideRoute

@[expose] public section


/-! The LO3-to-guide entrance seam of the typed DELAY driver. The receiver
classification keeps the shared entrance label on LO3, but excludes its east
emitter face from the queried west receiver fibre. Guide internals remain in
DelayStructuralGuideRoute. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralGuideEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation
open Tile.Section4.U4.DelayStructuralRouteRoles
open Tile.Section4.U4.DelayStructuralSerialReceivers
open Tile.Section4.U4.DelayStructuralReturnIndexed
open Tile.Section4.U4.DelayStructuralReturnRoute

open Tile.Section4.U4.DelayStructuralLoRoute
open Tile.Section4.U4.DelayStructuralGuideReceivers

/-- The guide entrance wire, shared with the outgoing face of patched LO3. -/
def isGuideEntrance : DelayStructuralCore.Label → Bool
  | .guide _ _ _ .entrance => true
  | _ => false

def NoGuideEntrance (t : PhysicalTile 3 DelayStructuralCore.Label) : Prop :=
  ∀ (e : Direction 3) (g : DelayStructuralCore.Label),
    isGuideEntrance g = true → t e ≠ some g

private theorem guideEntranceLabel_ne (l g : DelayStructuralCore.Label)
    (hl : isGuideEntrance l = false) (hg : isGuideEntrance g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem guideEntranceLabel_false {l g : DelayStructuralCore.Label}
    (he : some l = some g) (hl : isGuideEntrance l = false)
    (hg : isGuideEntrance g = true) : False :=
  guideEntranceLabel_ne l g hl hg (Option.some.inj he)

private theorem noGuideEntrance_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : DelayStructuralCore.Label)
    (h₁ : isGuideEntrance g₁ = false) (h₂ : isGuideEntrance g₂ = false) :
    NoGuideEntrance (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideEntrance_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : DelayStructuralReader.Role) :
    NoGuideEntrance (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideEntranceLabel_false he rfl hg
      | contradiction

private theorem noGuideEntrance_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideEntrance (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideEntrance x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEntrance_startTile, noGuideEntrance_bridgeStartTile,
      noGuideEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEntrance_northRunTile μ .even s b i
    · exact noGuideEntrance_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideEntrance_startTile, noGuideEntrance_startSecondTile,
      noGuideEntrance_bridgeStartTile, noGuideEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEntrance_northRunTile μ .odd s b i
    · exact noGuideEntrance_oddTerminal μ .odd s b (a, t) h

private theorem noGuideEntrance_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : NoGuideEntrance t) :
    NoGuideEntrance (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideEntranceLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideEntrance_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEntrance t := noGuideEntrance_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]
    · simpa only [hbridge] using noGuideEntrance_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEntrance_changedStoreTile μ p s b q t ht

private theorem noGuideEntrance_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEntrance (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction

private theorem noGuideEntrance_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEntrance (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideEntranceLabel_false he rfl hg } <;> try contradiction
  exact noGuideEntrance_returnTile μ p s b i e g hg he

private theorem noGuideEntrance_changedLoTile_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoGuideEntrance t)
    (g : Label) (hg : isGuideEntrance g = true) :
    changedLoTile μ p s b q t xm ≠ some g := by
  simpa [changedLoTile,xm,xp,zp] using ht xm g hg

private theorem noGuideEntrance_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

private theorem noGuideEntrance_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEntrance_changedReturnTile μ p s b i
    · apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEntrance_changedReturnTile μ p s b i

theorem noGuideEntrance_nativeReturnPiece_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (g : Label)
    (hg : isGuideEntrance g = true) : x.2 xm ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noGuideEntrance_nativeReturnPath μ p s b x hp xm g hg
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp ht
    have ht : NoGuideEntrance t := by
      cases p
      · exact noGuideEntrance_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideEntrance_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideEntrance_changedLoTile_xm μ p s b q t ht g hg

theorem noGuideEntrance_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction


theorem noGuideEntrance_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : DelayStructuralRouteRoles.Role k) : NoGuideEntrance (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideEntrance l = false → l ≠ g := by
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
    | exact guideEntranceLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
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
    simp only [roleTile, DelayStructuralRouteContinuation.westTile] at he
    cases hw : DelayStructuralWest.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact guideEntranceLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The entrance label selects guide role zero without enumerating all
63 roles; the existing port code separates incoming from outgoing wires. -/
theorem guide_entrance_receiver_index (μ : Mode) (p : Parity)
    (s : DState) (j : Fin 63) (e : Direction 3)
    (hf : guideTile μ p s j e = some (.guide μ p s .entrance)) : j = 0 := by
  simp only [guideTile] at hf
  split_ifs at hf with hin hout
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (incoming j) = 0 at hc
    rw [portCode_incoming] at hc
    exact Fin.ext hc
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (outgoing j) = 0 at hc
    rw [portCode_outgoing] at hc
    omega

/-- The exact full-family guide entrance receiver, for a successor state
actually produced by the DELAY control transition. -/
theorem delayFamily_guide_entrance_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm (some (.guide μ p (delta s b).2 .entrance)) =
      {guideTile μ p (delta s b).2 0} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (((hr | hs) | ht) | hg) | hfork
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        exact False.elim (noGuideEntrance_readerTile ν q u c r xm _ rfl
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noGuideEntrance_nativeStorePiece ν q u c (x,t) hs xm _ rfl hf)
      · exact False.elim (noGuideEntrance_nativeReturnPiece_xm ν q u c (x,t) ht _ rfl hf)
      · obtain ⟨j,_,he⟩ := List.mem_map.mp hg
        have he' : guideTile ν q (delta u c).2 j = t := congrArg Prod.snd he
        rw [←he'] at hf ⊢
        obtain ⟨hν,hq,hs⟩ := guide_receiver_label ν μ q p
          (delta u c).2 (delta s b).2 j xm .entrance hf
        subst ν
        subst q
        rw [hs] at hf ⊢
        rw [guide_entrance_receiver_index μ p (delta s b).2 j xm hf]
      · exact False.elim (noGuideEntrance_forkTile ν q u c xm _ rfl
          ((congrFun (congrArg Prod.snd hfork).symm xm).trans hf))
    · obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Family.mem_stock.mp hr
      change roleTile ν q (keyOf u.val) r = t at he
      exact False.elim (noGuideEntrance_roleTile ν q (keyOf u.val) r xm _ rfl
        ((congrFun he xm).trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      let a := Tile.Section4.U4.FanStructuralGuide.thisPoint 0
      refine ⟨μ,p,s,b,pos a.1 a.2.1 a.2.2,?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,by simp,rfl⟩
    · change guideTile μ p (delta s b).2 0
        (Tile.Section4.U4.FanStructuralGuide.toward
          (Tile.Section4.U4.FanStructuralGuide.thisPoint 0)
          (Tile.Section4.U4.FanStructuralGuide.prevPoint 0)) = _
      rw [guide_incoming_face]
      rfl

/-- The source guide's first move is the east neighbor of LO3. -/
def firstGuideMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  (pos 8 1 0,guideTile μ p next 0)

/-- Source LO3 after patching, for either length of the LO tail. -/
def lastLoMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  loMove μ p next ⟨loCount p - 1,by cases p <;> decide⟩

private theorem lastLoMove_normalized (μ : Mode) (p : Parity) (next : DState) :
    lastLoMove μ p next = (pos 7 1 0,
      tile2 xm (.north μ (.lo p next (loCount p - 1)))
        xp (.guide μ p next .entrance)) := by
  cases p <;> rfl

/-- LO3 forces the first guide tile in the whole operational DELAY family. -/
theorem lo_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos 6 1 0 ∈ A) (hvacant : pos 8 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨lastLoMove μ p (delta s b).2,xp,firstGuideMove μ p (delta s b).2⟩ := by
  rw [lastLoMove_normalized]
  refine ⟨?_,hvacant,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · simp only [indexedIncoming,tile2,
      show xp ≠ xm from by decide,↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)]
    rw [hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.guide μ p (delta s b).2 .entrance)) ↔ _
    rw [←Family.mem_fibre,delayFamily_guide_entrance_fibre]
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

theorem odd_lo_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos 6 1 0 ∈ A) (hvacant : pos 8 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨oddLoMove μ (delta s b).2,xp,firstGuideMove μ .odd (delta s b).2⟩ := by
  exact lo_guide_localStep S hstock hpositive μ .odd s b A hprev hvacant

private theorem guidePiece_first (μ : Mode) (p : Parity) (next : DState) :
    [firstGuideMove μ p next] ++ (guidePiece μ p next).drop 1 =
      guidePiece μ p next := by
  have hlen : 0 < (guidePiece μ p next).length := by simp [guidePiece]
  have h := List.drop_eq_getElem_cons hlen
  have hp : Tile.Section4.U4.FanStructuralGuide.thisPoint 0 = (8,1,0) := by decide
  simpa [guidePiece,firstGuideMove,hp] using h.symm

private theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Splice guide entrance after the actual last LO cell of either parity. -/
theorem fullGuideEntrancePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++ [lastLoMove μ p (delta s b).2])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A preRoute)
    (hprev : pos 6 1 0 ∈ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A preRoute.dropLast)
    (hvacant : pos 8 1 0 ∉ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A preRoute.dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A
      (preRoute ++ [firstGuideMove μ p (delta s b).2]) := by
  have hp : RouteOK S (canonicalIndex S.tileSet) A
      (preRoute.dropLast ++ [lastLoMove μ p (delta s b).2]) := by
    rw [←hsplit]
    exact hpre
  have hs := lo_guide_localStep S hstock hpositive μ p s b
    (Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A preRoute.dropLast) hprev hvacant
  have h := route_splice S (canonicalIndex S.tileSet) A preRoute.dropLast
    (lastLoMove μ p (delta s b).2) [firstGuideMove μ p (delta s b).2]
    hp ⟨⟨xp,hs⟩,trivial⟩
  have he : preRoute ++ [firstGuideMove μ p (delta s b).2] =
      preRoute.dropLast ++ lastLoMove μ p (delta s b).2 :: [firstGuideMove μ p (delta s b).2] := by
    calc
      _ = (preRoute.dropLast ++ [lastLoMove μ p (delta s b).2]) ++
          [firstGuideMove μ p (delta s b).2] :=
        congrArg (fun xs => xs ++ [firstGuideMove μ p (delta s b).2]) hsplit
      _ = _ := by simp
  rwa [he]

open Tile.Section4.U4.DelayStructuralPassRouteRun
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralStoreBridge
open Tile.Section4.U4.DelayStructuralStoreCorner

private theorem mem_occupiedAfter (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter]
  | cons x xs ih =>
    simpa [Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

#print axioms delayFamily_guide_entrance_fibre
#print axioms odd_lo_guide_localStep
end Tile.Section4.U4.DelayStructuralGuideEntrance

#print axioms Tile.Section4.U4.DelayStructuralGuideEntrance.lo_guide_localStep

#print axioms Tile.Section4.U4.DelayStructuralGuideEntrance.fullGuideEntrancePrefix_route
