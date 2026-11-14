/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralReturnRoute

@[expose] public section


/-! The shared LO tail after the native DELAY return path. Receiver exclusion
uses the semantic LO level and face, preserving physical deduplication across
transitions with the same successor state. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralLoRoute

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

/-- Internal LO receiver wires (levels 0, 1, 2); the launch wire at level 3
is excluded. These state keys deliberately forget the source transition. -/
def isLoInternal : DelayStructuralCore.Label → Bool
  | .north _ (.lo _ _ k) => decide (k < 3)
  | _ => false

def NoLoInternal (t : PhysicalTile 3 DelayStructuralCore.Label) : Prop :=
  ∀ (e : Direction 3) (g : DelayStructuralCore.Label),
    isLoInternal g = true → t e ≠ some g

private theorem loInternalLabel_ne (l g : DelayStructuralCore.Label)
    (hl : isLoInternal l = false) (hg : isLoInternal g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem loInternalLabel_false {l g : DelayStructuralCore.Label}
    (he : some l = some g) (hl : isLoInternal l = false)
    (hg : isLoInternal g = true) : False :=
  loInternalLabel_ne l g hl hg (Option.some.inj he)

private theorem noLoInternal_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : DelayStructuralCore.Label)
    (h₁ : isLoInternal g₁ = false) (h₂ : isLoInternal g₂ = false) :
    NoLoInternal (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noLoInternal_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : DelayStructuralReader.Role) :
    NoLoInternal (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction

private theorem noLoInternal_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoLoInternal (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoLoInternal (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noLoInternal_tile2 <;> simp [isLoInternal]

private theorem noLoInternal_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noLoInternal_tile2 <;> simp [isLoInternal]

theorem noLoInternal_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoLoInternal x.2 := by
  cases p
  · simp [rawStorePiece, noLoInternal_startTile, noLoInternal_bridgeStartTile,
      noLoInternal_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoInternal_northRunTile μ .even s b i
    · exact noLoInternal_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noLoInternal_startTile, noLoInternal_startSecondTile,
      noLoInternal_bridgeStartTile, noLoInternal_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoInternal_northRunTile μ .odd s b i
    · exact noLoInternal_oddTerminal μ .odd s b (a, t) h

private theorem noLoInternal_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : NoLoInternal t) :
    NoLoInternal (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact loInternalLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noLoInternal_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoLoInternal x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLoInternal t := noLoInternal_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noLoInternal_tile2 <;> simp [isLoInternal]
    · simpa only [hbridge] using noLoInternal_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLoInternal_changedStoreTile μ p s b q t ht

theorem noLoInternal_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : DelayStructuralRouteRoles.Role k) :
    NoLoInternal (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isLoInternal l = false → l ≠ g := by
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
    simp only [roleTile,tailForkTile] at he
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile,middleForkTile] at he
    split_ifs at he <;> first
      | exact loInternalLabel_false he rfl hg
      | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm,.west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile,DelayStructuralRouteContinuation.westTile] at he
    cases hw : DelayStructuralWest.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw,Option.map_some] at he
      exact loInternalLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp,nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl


private theorem noLoInternal_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoLoInternal (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact loInternalLabel_false he rfl hg
    | contradiction

private theorem noLoInternal_forkTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) : NoLoInternal (forkTile μ p s b) := by
  intro e g hg he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact loInternalLabel_false he rfl hg
    | contradiction

/-- Every final return step points east, uniformly in its finite source
path index. This prevents a return emitter from becoming an LO receiver. -/
theorem return_final_output_east (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : ¬ i.val + 1 < (returnPoints p w).length) :
    Tile.Section4.U4.FanStructuralGuide.toward
      (returnPoint p w i) (successor p w i) = xp := by
  have he : i.val = (returnPoints p w).length - 1 := by omega
  cases p <;> cases w <;>
    simp [returnPoint,successor,hi,he,returnPoints,evenReturnPoints,
      oddReturnPoints,sourceStoreY,Tile.Section4.U4.FanStructuralGuide.toward,xp]

private theorem returnTile_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnTile μ p s b i xm ≠ some (.north ν (.lo q next level)) := by
  intro hf
  simp only [returnTile] at hf
  split_ifs at hf with hinput hout hinternal
  · simp at hf
  · simp at hf
  · have he := return_final_output_east p (delta s b).1 i hinternal
    rw [he] at hout
    exact (by decide : xm ≠ xp) hout

private theorem changedReturn_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat)
    (i : Fin (returnPoints p (delta s b).1).length) :
    changedReturnTile μ p s b i xm ≠ some (.north ν (.lo q next level)) := by
  simpa [changedReturnTile,xm,ym,yp] using
    returnTile_no_loInternal_xm μ ν p q s next b level i


/-- The odd shared LO receiver in its patched native form. -/
def oddLoMove (μ : Mode) (next : DState) : PhysicalMove 3 Label :=
  (pos 7 1 0, tile2 xm (.north μ (.lo .odd next 0))
    xp (.guide μ .odd next .entrance))

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

private theorem nativeReturn_no_loInternal_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (b : Bool) (level : Nat) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b) :
    x.2 xm ≠ some (.north ν (.lo q next level)) := by
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact changedReturn_no_loInternal_xm μ ν p q s next b level i
    · simp [returnBridge,tile2,xm,yp,ym]
  · simp [hc] at hx
    subst x
    exact changedReturn_no_loInternal_xm μ ν p q s next b level i

/-- One odd or three even LO cells connect the return path to the guide. -/
def loCount : Parity → Nat | .even => 3 | .odd => 1

def loMove (μ : Mode) (p : Parity) (next : DState) (i : Fin (loCount p)) :
    PhysicalMove 3 Label :=
  (pos (8 - (loCount p : Int) + i.val) 1 0,
    tile2 xm (.north μ (.lo p next i.val)) xp
      (if i.val+1 < loCount p then .north μ (.lo p next (i.val+1))
       else .guide μ p next .entrance))

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

private theorem loTail_receiver (μ ν : Mode) (p p₀ : Parity)
    (s next : DState) (b : Bool) (i : Fin (loCount p₀)) (x : PhysicalMove 3 Label)
    (hx : x ∈ ((if p == .odd then oddLoTail μ p s b
      else evenLoTail μ p s b).map fun (q,t) =>
        (q,changedLoTile μ p s b q t)))
    (hf : x.2 xm = some (.north ν (.lo p₀ next i.val))) :
    x.2 = (loMove ν p₀ next i).2 := by
  rw [loTail_normalized] at hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  cases p₀ <;> fin_cases i <;> cases p <;> fin_cases j <;>
    simp_all [loMove,loCount,tile2,xm,xp]

/-- The complete operational family has exactly the intended odd LO receiver;
state transitions with the same target share one physical tile. -/
theorem delayFamily_lo_fibre (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (loCount p₀)) :
    delayFamily.fibre xm (some (.north μ (.lo p₀ (delta s b).2 i.val))) =
      {(loMove μ p₀ (delta s b).2 i).2} := by
  have hwire : isLoInternal (.north μ (.lo p₀ (delta s b).2 i.val)) = true := by
    cases p₀ <;> fin_cases i <;> rfl
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,p,u,c,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hq
      rcases hq with (((hr | hs) | ht) | hg) | hf₀
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        have he' := congrArg Prod.snd he
        exact False.elim (noLoInternal_readerTile ν p u c r xm _ hwire
          ((congrFun he' xm).trans hf))
      · exact False.elim (noLoInternal_nativeStorePiece ν p u c (q,t) hs xm _ hwire hf)
      · simp only [nativeReturnPiece,List.mem_append] at ht
        rcases ht with hp | hl
        · exact False.elim (nativeReturn_no_loInternal_xm ν μ p p₀ u
            (delta s b).2 c i.val (q,t) hp hf)
        · exact loTail_receiver ν μ p p₀ u (delta s b).2 c i (q,t) hl hf
      · obtain ⟨i,_,he⟩ := List.mem_map.mp hg
        exact False.elim (noLoInternal_guideTile ν p (delta u c).2 i xm _ hwire
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noLoInternal_forkTile ν p u c xm _ hwire
          ((congrFun (congrArg Prod.snd hf₀).symm xm).trans hf))
    · obtain ⟨⟨⟨ν,p,u⟩,r⟩,he⟩ := Family.mem_stock.mp hr
      change roleTile ν p (keyOf u.val) r = t at he
      exact False.elim (noLoInternal_roleTile ν p (keyOf u.val) r xm _ hwire
        (congrFun he xm |>.trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,(loMove μ p₀ (delta s b).2 i).1,?_⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_append_right
      change loMove μ p₀ (delta s b).2 i ∈ _
      rw [loTail_normalized]
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · simp [loMove,tile2,xm,xp]

theorem delayFamily_odd_lo_fibre (μ : Mode) (s : DState) (b : Bool) :
    delayFamily.fibre xm (some (.north μ (.lo .odd (delta s b).2 0))) =
      {(oddLoMove μ (delta s b).2).2} := by
  exact delayFamily_lo_fibre μ .odd s b ⟨0,by decide⟩


/-- Every internal LO edge uses the same eastward source geometry and the
indexed full-family fibre, including both even edges in one statement. -/
theorem lo_internal_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (loCount p - 1)) (A : Finset (Position 3))
    (hprev : pos (7 - (loCount p : Int) + i.val) 1 0 ∈ A)
    (hvacant : (loMove μ p (delta s b).2
      ⟨i.val+1,by have h := i.isLt; omega⟩).1 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨loMove μ p (delta s b).2 ⟨i.val,by have h := i.isLt; omega⟩,
        xp,loMove μ p (delta s b).2 ⟨i.val+1,by have h := i.isLt; omega⟩⟩ := by
  have hi : i.val+1 < loCount p := by have h := i.isLt; omega
  refine ⟨?_,hvacant,?_,?_⟩
  · ext k
    fin_cases k <;>
      simp [loMove,nbr,pos,Position.translate,Direction.step,Pi.single_apply,
        AxisSign.coefficient,xp] <;> omega
  · have hface : (loMove μ p (delta s b).2 ⟨i.val,by omega⟩).2 xp =
        some (.north μ (.lo p (delta s b).2 (i.val+1))) := by
      simp [loMove,tile2,xp,xm,hi]
    simp only [indexedIncoming,hface,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet),hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.north μ (.lo p (delta s b).2 (i.val+1)))) ↔ _
    rw [←Family.mem_fibre,delayFamily_lo_fibre μ p s b ⟨i.val+1,hi⟩]
  · intro e he
    change e ≠ xp at he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      ext k
      fin_cases k <;>
        simp [loMove,nbr,pos,Position.translate,Direction.step,Pi.single_apply,
          AxisSign.coefficient,xm] <;> omega
    · right
      simp [indexedIncoming,loMove,tile2,hin,he]


/-- Patched LO tail in its source order. -/
def loPiece (μ : Mode) (p : Parity) (next : DState) : List (PhysicalMove 3 Label) :=
  (List.finRange (loCount p)).map (loMove μ p next)

private def loNat (μ : Mode) (p : Parity) (next : DState) (k : Nat) :
    PhysicalMove 3 Label :=
  loMove μ p next ⟨k % loCount p, Nat.mod_lt _ (by cases p <;> decide)⟩

/-- The one-cell odd and three-cell even LO tails use one indexed route
induction. The cut supplies only the previous return cell and LO vacancies. -/
theorem loPiece_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3))
    (hprev : pos (7 - (loCount p : Int)) 1 0 ∈ B)
    (hvacant : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉ B) :
    RouteOK S (canonicalIndex S.tileSet) B (loPiece μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    let move := loNat μ p (delta s b).2
    have hstep : ∀ k, k+1 < loCount p → ∃ out,
        LocalStepOK S (canonicalIndex S.tileSet)
          (DelayStructuralIndexedRoute.rangeOccupied B move k)
          ⟨move k,out,move (k+1)⟩ := by
      intro k hk
      let i : Fin (loCount p - 1) := ⟨k,by omega⟩
      have hp : pos (7 - (loCount p : Int) + i.val) 1 0 ∈
          DelayStructuralIndexedRoute.rangeOccupied B move k := by
        by_cases hz : k = 0
        · subst k
          exact Finset.mem_union_left _ (by simpa [i] using hprev)
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨k-1,by simp; omega,?_⟩
          ext j
          fin_cases j <;>
            simp [move,loNat,Nat.mod_eq_of_lt (show k-1 < loCount p by omega),
              loMove,pos,i] <;> omega
      have hv : (loMove μ p (delta s b).2 ⟨i.val+1,by dsimp [i]; omega⟩).1 ∉
          DelayStructuralIndexedRoute.rangeOccupied B move k := by
        intro hm
        rcases Finset.mem_union.mp hm with hb | hh
        · exact hvacant _ hb
        · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
          have hjk : j < k := Finset.mem_range.mp hj
          have hex := congrArg (fun q : Position 3 => q 0) he
          simp [move,loNat,Nat.mod_eq_of_lt (show j < loCount p by omega),
            loMove,pos,i] at hex
          omega
      refine ⟨xp,?_⟩
      have h := lo_internal_localStep S hstock hpositive μ p s b i _ hp hv
      simpa only [move,loNat,Nat.mod_eq_of_lt (show k < loCount p by omega),
        Nat.mod_eq_of_lt hk,i] using h
    have h := DelayStructuralIndexedRoute.indexed_range_route S (canonicalIndex S.tileSet)
      move (DelayStructuralIndexedRoute.rangeOccupied B move) (loCount p)
      (DelayStructuralIndexedRoute.rangeOccupied_succ B move) hstep
      (loCount p) 0 (by omega)
    have heq : (List.range' 0 (loCount p)).map move = loPiece μ p (delta s b).2 := by
      cases p <;> simp [move,loNat,loPiece,loCount,List.range',List.finRange_succ,List.map_cons,List.map_nil]
    simpa [heq,DelayStructuralIndexedRoute.rangeOccupied] using h


theorem returnPoints_positive (p : Parity) (w : Bool) :
    0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

/-- The terminal source index, independent of generated row identifiers. -/
def lastReturnIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(returnPoints p w).length - 1, by have := returnPoints_positive p w; omega⟩

private theorem last_return_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    returnMove μ p s b (lastReturnIndex p (delta s b).1) =
      (pos (7 - (loCount p : Int)) 1 0, tile2 xm (.north μ (.returnPath (transitionOf p s b)
        ((returnPoints p (delta s b).1).length - 1)))
        xp (.north μ (.lo p (delta s b).2 0))) := by
  apply Prod.ext
  · cases p <;> rcases Bool.eq_false_or_eq_true (delta s b).1 with hw | hw <;>
      simp [returnMove,lastReturnIndex,returnPoint,returnPoints,
        loCount,evenReturnPoints,oddReturnPoints,sourceStoreY,northShift,hw,pos]
  · funext e
    cases p <;> rcases Bool.eq_false_or_eq_true (delta s b).1 with hw | hw <;>
      simp [returnMove,lastReturnIndex,changedReturnTile,crossesDown,crossesIn,
        returnTile,returnPoint,predecessor,successor,returnPoints,
        loCount,evenReturnPoints,oddReturnPoints,sourceStoreY,hw,tile2,
        Tile.Section4.U4.FanStructuralGuide.toward,xm,xp] <;> rfl

private theorem odd_last_return_normalized (μ : Mode) (s : DState) (b : Bool) :
    returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1) =
      (pos 6 1 0, tile2 xm (.north μ (.returnPath (transitionOf .odd s b)
        ((returnPoints .odd (delta s b).1).length - 1)))
        xp (.north μ (.lo .odd (delta s b).2 0))) := by
  exact last_return_normalized μ .odd s b

/-- The actual final native return tile forces the shared odd LO tile. Only
predecessor occupancy and vacancy of the destination are required at the cut. -/
theorem return_lo_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos (6 - (loCount p : Int)) 1 0 ∈ A) (hvacant : pos (8 - (loCount p : Int)) 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨returnMove μ p s b (lastReturnIndex p (delta s b).1),xp,
        loMove μ p (delta s b).2 ⟨0,by cases p <;> decide⟩⟩ := by
  rw [last_return_normalized]
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    cases p <;> fin_cases i <;> rfl
  · simpa only [loMove,Int.ofNat_zero,add_zero] using hvacant
  · simp only [indexedIncoming,tile2,show xp ≠ xm from by decide,
      ↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)]
    rw [hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.north μ (.lo p (delta s b).2 0))) ↔ _
    rw [← Family.mem_fibre,delayFamily_lo_fibre μ p s b ⟨0,by cases p <;> decide⟩]
  · intro e he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      congr 1
      funext i
      cases p <;> fin_cases i <;> rfl
    · right
      simp [indexedIncoming,tile2,hin,he]

theorem odd_return_lo_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos 5 1 0 ∈ A) (hvacant : pos 7 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1),xp,
        oddLoMove μ (delta s b).2⟩ := by
  exact return_lo_localStep S hstock hpositive μ .odd s b A hprev hvacant

private theorem odd_last_chunk (μ : Mode) (s : DState) (b : Bool) :
    returnChunk μ .odd s b (lastReturnIndex .odd (delta s b).1) =
      [returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)] := by
  have hc : crossesDown .odd (delta s b).1
      (lastReturnIndex .odd (delta s b).1) = false := by
    cases hw : (delta s b).1 <;>
      simp [crossesDown,lastReturnIndex,returnPoint,successor,
        returnPoints,oddReturnPoints,sourceStoreY,hw]
  simp [returnChunk,hc]

private theorem nativeReturnPath_last_split (μ : Mode) (s : DState) (b : Bool) :
    ∃ pre, nativeReturnPath μ .odd s b = pre ++
      [returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)] := by
  let n := (returnPoints .odd (delta s b).1).length
  have hn : 0 < n := returnPoints_positive _ _
  have hi : n - 1 < (List.finRange n).length := by simp; omega
  have hd : (List.finRange n).drop (n-1) = [lastReturnIndex .odd (delta s b).1] := by
    rw [List.drop_eq_getElem_cons hi]
    have he : n - 1 + 1 = n := by omega
    simp [he,lastReturnIndex,n]
  rw [nativeReturnPath_eq_chunks]
  refine ⟨((List.finRange n).take (n-1)).flatMap (returnChunk μ .odd s b),?_⟩
  have hs := List.take_append_drop (n-1) (List.finRange n)
  rw [hd] at hs
  conv_lhs => rw [← hs]
  simp [List.flatMap_append,odd_last_chunk]

/-- Occupied sites after a physical prefix, used for the LO boundary cut. -/
def occupiedAfter (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  xs.foldl (fun acc x => insert x.1 acc) A

private theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Splice either source LO tail after a certified return-ending prefix.
Only its predecessor and LO destinations are read from the prefix cut. -/
theorem fullLoPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++
      [returnMove μ p s b (lastReturnIndex p (delta s b).1)])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A preRoute)
    (hprev : pos (6 - (loCount p : Int)) 1 0 ∈ occupiedAfter A preRoute.dropLast)
    (hvacant : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉
      occupiedAfter A preRoute.dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A (preRoute ++ loPiece μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    let last := returnMove μ p s b (lastReturnIndex p (delta s b).1)
    let B := occupiedAfter A preRoute.dropLast
    have hcut : ∀ i : Fin (loCount p), (loMove μ p (delta s b).2 i).1 ∉ insert last.1 B := by
      intro i hm
      rcases Finset.mem_insert.mp hm with he | hb
      · dsimp [last] at he
        rw [last_return_normalized] at he
        cases p <;> fin_cases i <;> simp [loMove,loCount,pos] at he
      · exact hvacant i hb
    have htail := loPiece_route S hstock hpositive μ p s b (insert last.1 B)
      (by dsimp [last]; rw [last_return_normalized]; simp) hcut
    have hlocal := return_lo_localStep S hstock hpositive μ p s b B hprev
      (by simpa only [loMove,Int.ofNat_zero,add_zero] using
        hvacant ⟨0,by cases p <;> decide⟩)
    obtain ⟨tail,hhead⟩ : ∃ tail, loPiece μ p (delta s b).2 =
        loMove μ p (delta s b).2 ⟨0,by cases p <;> decide⟩ :: tail := by
      cases p <;> simp [loPiece,loCount,List.finRange_succ,List.map_cons,List.map_nil]
    have hpost : RouteOK S (canonicalIndex S.tileSet) B
        (last :: loPiece μ p (delta s b).2) := by
      rw [hhead] at htail ⊢
      exact ⟨⟨xp,hlocal⟩,htail⟩
    have hpre' : RouteOK S (canonicalIndex S.tileSet) A (preRoute.dropLast ++ [last]) := by
      change RouteOK S (canonicalIndex S.tileSet) A
        (preRoute.dropLast ++ [returnMove μ p s b (lastReturnIndex p (delta s b).1)])
      rw [←hsplit]
      exact hpre
    have h := route_splice S (canonicalIndex S.tileSet) A preRoute.dropLast last
      (loPiece μ p (delta s b).2) hpre' hpost
    have he : preRoute ++ loPiece μ p (delta s b).2 =
        preRoute.dropLast ++ last :: loPiece μ p (delta s b).2 := by
      calc
        _ = (preRoute.dropLast ++ [last]) ++ loPiece μ p (delta s b).2 :=
          congrArg (fun xs => xs ++ loPiece μ p (delta s b).2) hsplit
        _ = _ := by simp
    rwa [he]

open Tile.Section4.U4.DelayStructuralPassRouteRun
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralStoreBridge
open Tile.Section4.U4.DelayStructuralStoreCorner

#print axioms delayFamily_odd_lo_fibre
#print axioms odd_return_lo_localStep
end Tile.Section4.U4.DelayStructuralLoRoute

#print axioms Tile.Section4.U4.DelayStructuralLoRoute.delayFamily_lo_fibre

#print axioms Tile.Section4.U4.DelayStructuralLoRoute.return_lo_localStep

#print axioms Tile.Section4.U4.DelayStructuralLoRoute.lo_internal_localStep

#print axioms Tile.Section4.U4.DelayStructuralLoRoute.loPiece_route

#print axioms Tile.Section4.U4.DelayStructuralLoRoute.fullLoPrefix_route
