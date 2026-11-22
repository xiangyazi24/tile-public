/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ReturnIndexed
public import Tile.Construction.Passes.Delay.StoreRoute

@[expose] public section


/-! Source-role classification for DELAY return-path receiver wires. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.ReturnIndexed
open Tile.Construction.Passes.Delay.PassRouteRun

/-- The source return channel includes the path wires and its inserted
second north17 bridge; bridge0 belongs to the preceding store segment. -/
def isReturnPathWire : Label → Bool
  | .north _ (.returnPath ..) => true
  | .north _ (.bridge _ n _) => n == (1 : Fin 2)
  | _ => false

def NoReturnPath (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (g : Label),
    isReturnPathWire g = true → t e ≠ some g

private theorem returnPathLabel_false {l g : Label}
    (he : some l = some g) (hl : isReturnPathWire l = false)
    (hg : isReturnPathWire g = true) : False := by
  have h := congrArg isReturnPathWire (Option.some.inj he)
  simp [hl,hg] at h

private theorem noReturnPath_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Label)
    (h₁ : isReturnPathWire g₁ = false)
    (h₂ : isReturnPathWire g₂ = false) :
    NoReturnPath (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noReturnPath_readerTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (r : Role) :
    NoReturnPath (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact returnPathLabel_false he rfl hg
      | contradiction

theorem noReturnPath_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) :
    NoReturnPath (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact returnPathLabel_false he rfl hg
    | contradiction

theorem noReturnPath_forkTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    NoReturnPath (forkTile μ p s b) := by
  intro e g hg he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact returnPathLabel_false he rfl hg
    | contradiction

private theorem noReturnPath_changedLoTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoReturnPath t) :
    NoReturnPath (changedLoTile μ p s b q t) := by
  intro e g hg he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact returnPathLabel_false he rfl hg } <;>
    try contradiction
  exact ht e g hg he

private theorem noReturnPath_evenLoTail (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReturnPath_tile2 <;> simp [isReturnPathWire]

private theorem noReturnPath_oddLoTail (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  apply noReturnPath_tile2 <;> simp [isReturnPathWire]

theorem noReturnPath_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
    NoReturnPath (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isReturnPathWire l = false → l ≠ g := by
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
      | exact returnPathLabel_false he rfl hg
      | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile,middleForkTile] at he
    split_ifs at he <;> first
      | exact returnPathLabel_false he rfl hg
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
    simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw,Option.map_some] at he
      exact returnPathLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp,nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- Every physical receiver for a return-path or its second bridge wire is a
source store terminal or a native return-path tile. The terminal's outgoing
face is retained here; the queried direction distinguishes it later. -/
theorem returnPath_wire_source (t : PhysicalTile 3 Label)
    (ht : t ∈ delayFamily.stock) (e : Direction 3)
    (g : Label) (hg : isReturnPathWire g = true)
    (hf : t e = some g) :
    ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool)
      (q : Position 3),
      (q,t) ∈ nativeStorePiece μ p s b ∨
        (q,t) ∈ nativeReturnPath μ p s b := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,
      List.mem_singleton] at hq
    rcases hq with (((hreader | hstore) | hreturn) | hguide) | hfork
    · obtain ⟨r,_,htile⟩ := List.mem_map.mp hreader
      have he : readerTile μ p s b r = t := congrArg Prod.snd htile
      rw [←he] at hf
      exact False.elim (noReturnPath_readerTile μ p s b r e g hg hf)
    · exact ⟨μ,p,s,b,q,Or.inl hstore⟩
    · simp only [nativeReturnPiece,List.mem_append] at hreturn
      rcases hreturn with hpath | htail
      · exact ⟨μ,p,s,b,q,Or.inr hpath⟩
      · obtain ⟨⟨q₀,t₀⟩,hraw,heq⟩ := List.mem_map.mp htail
        have ht₀ : NoReturnPath t₀ := by
          cases p
          · exact noReturnPath_evenLoTail μ .even s b (q₀,t₀) (by simpa using hraw)
          · exact noReturnPath_oddLoTail μ .odd s b (q₀,t₀) (by simpa using hraw)
        have he : t = changedLoTile μ p s b q₀ t₀ :=
          congrArg Prod.snd heq.symm
        rw [he] at hf
        exact False.elim
          (noReturnPath_changedLoTile μ p s b q₀ t₀ ht₀ e g hg hf)
    · obtain ⟨i,_,htile⟩ := List.mem_map.mp hguide
      have he : guideTile μ p (delta s b).2 i = t := congrArg Prod.snd htile
      rw [←he] at hf
      exact False.elim
        (noReturnPath_guideTile μ p (delta s b).2 i e g hg hf)
    · have he : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [he] at hf
      exact False.elim (noReturnPath_forkTile μ p s b e g hg hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at he
    rw [←he] at hf
    exact False.elim
      (noReturnPath_roleTile μ p (keyOf s.val) r e g hg hf)

private theorem rawStore_no_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 xm = some (.north μ₀ (.returnPath tr₀ 0))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2,xm,xp,ym,yp,zp,zm] at hf
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2,xm,xp,ym,yp,zp,zm] at hf
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2,xm,ym,yp,zp] at hf
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2,xm,xp,yp,ym,zp,zm] at hf
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2,xm,xp,yp,ym,zp,zm] at hf

theorem nativeStore_no_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b) :
    x.2 xm ≠ some (.north μ₀ (.returnPath tr₀ 0)) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2,xm,ym,yp] at hf
    · have he : changedStoreTile μ p s b q t xm = t xm := by
        simp [changedStoreTile,xm,ym,yp]
      have hfx : changedStoreTile μ p s b q t xm =
          some (.north μ₀ (.returnPath tr₀ 0)) := by
        simpa [hbridge] using hf
      rw [he] at hfx
      exact rawStore_no_return0_xm μ μ₀ p s b tr₀ (q,t) hraw hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    have he : changedStoreTile μ p s b q t xm = t xm := by
      simp [changedStoreTile,xm,ym,yp]
    change changedStoreTile μ p s b q t xm = _ at hf
    rw [he] at hf
    exact rawStore_no_return0_xm μ μ₀ p s b tr₀ (q,t) hraw hf

private theorem returnTile_return0_xm (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hf : changedReturnTile μ p s b i xm =
      some (.north μ₀ (.returnPath tr₀ 0))) :
    i.val = 0 ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  have hraw : returnTile μ p s b i xm =
      some (.north μ₀ (.returnPath tr₀ 0)) := by
    simpa [changedReturnTile,xm,ym,yp] using hf
  simp only [returnTile] at hraw
  split_ifs at hraw <;> simp_all <;> omega

private theorem nativeReturn_receiver0_xm (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (s₀ : DState) (b₀ : Bool)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 xm = some (.north μ₀
      (.returnPath (transitionOf p₀ s₀ b₀) 0))) :
    p = p₀ ∧ μ = μ₀ ∧ s = s₀ ∧ b = b₀ ∧
      x.2 = (firstReturn μ₀ p₀ s₀ b₀).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · obtain ⟨hi,hm,htr⟩ := returnTile_return0_xm μ μ₀ p s b
        (transitionOf p₀ s₀ b₀) i hf
      have hp : p = p₀ := congrArg Transition.parity htr
      have hs : s = s₀ := congrArg Transition.current htr
      have hb : b = b₀ := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      have he : i = ⟨0, by
            cases p₀ <;> cases hw : (delta s₀ b₀).1 <;>
              simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩ := Fin.ext hi
      exact congrArg (fun j => (returnMove μ₀ p₀ s₀ b₀ j).2) he
    · simp [returnBridge,tile2,xm,yp,ym] at hf
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_singleton]
      at hpart
    have hxmove : x = returnMove μ p s b i := by simpa [hcross] using hpart
    subst x
    obtain ⟨hi,hm,htr⟩ := returnTile_return0_xm μ μ₀ p s b
      (transitionOf p₀ s₀ b₀) i hf
    have hp : p = p₀ := congrArg Transition.parity htr
    have hs : s = s₀ := congrArg Transition.current htr
    have hb : b = b₀ := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    have he : i = ⟨0, by
          cases p₀ <;> cases hw : (delta s₀ b₀).1 <;>
            simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩ := Fin.ext hi
    exact congrArg (fun j => (returnMove μ₀ p₀ s₀ b₀ j).2) he

private theorem firstReturn_mem (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) :
    firstReturn μ p₀ s b ∈ nativeReturnPath μ p₀ s b := by
  rw [nativeReturnPath_eq_chunks]
  let i : Fin (returnPoints p₀ (delta s b).1).length :=
    ⟨0, by cases p₀ <;> cases hw : (delta s b).1 <;>
      simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  change firstReturn μ p₀ s b ∈ returnChunk μ p₀ s b i
  by_cases hc : crossesDown p₀ (delta s b).1 i = true <;>
    simp [returnChunk,hc,firstReturn,i]

theorem delayFamily_returnPath0_xm_fibre_parity (μ : Mode) (p₀ : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm
      (some (.north μ (.returnPath (transitionOf p₀ s b) 0))) =
        {(firstReturn μ p₀ s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ :=
      returnPath_wire_source t ht xm
        (.north μ (.returnPath (transitionOf p₀ s b) 0)) rfl hf
    rcases hq with hstore | hreturn
    · exact False.elim
        (nativeStore_no_return0_xm μ' μ p' s' b'
          (transitionOf p₀ s b) (q,t) hstore hf)
    · obtain ⟨hp,hm,hs,hb,he⟩ :=
        nativeReturn_receiver0_xm μ' μ p' p₀ s' b' s b (q,t) hreturn hf
      exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    have hpath := firstReturn_mem μ p₀ s b
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,(firstReturn μ p₀ s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · cases p₀ <;> cases hw : (delta s b).1 <;>
        simp [firstReturn,returnMove,returnPoint,returnPoints,
          oddReturnPoints,evenReturnPoints,changedReturnTile,returnTile,predecessor,
          sourceStoreY,hw,xm,ym,yp,
          Tile.Construction.Passes.Fan.StructuralGuide.toward]

/-- Final terminal producer and its incoming predecessor, indexed uniformly. -/
def lastTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove μ p s b
    ⟨Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount p - 1,by cases p <;> decide⟩

def penultimateTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove μ p s b
    ⟨Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount p - 2,by cases p <;> decide⟩

theorem terminal_returnHead_localStep_parity (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : (penultimateTerminal μ p s b).1 ∈ occupied)
    (hvacant : (firstReturn μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastTerminal μ p s b,xp,
        firstReturn μ p s b⟩ := by
  refine ⟨?_,hvacant,?_,?_⟩
  · rw [firstReturn_position]
    have hq : (lastTerminal μ p s b).1 =
        pos 2 (sourceStoreY (delta s b).1 + 1) 0 := by
      cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
        patchMove,northShift,pos]
    change nbr (lastTerminal μ p s b).1 xp = _
    rw [hq]
    ext k
    fin_cases k <;>
      norm_num [nbr,pos,Position.translate,Direction.step,
        Pi.single_apply,AxisSign.coefficient,xp] <;> omega
  · have hface : (lastTerminal μ p s b).2 xp =
        some (.north μ (.returnPath (transitionOf p s b) 0)) := by
      cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
        patchMove,changedStoreTile,tile2,xp,zp,storeX,pos]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (xm,some (.north μ (.returnPath (transitionOf p s b) 0))) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,delayFamily_returnPath0_xm_fibre_parity]
  · intro d hne
    by_cases hzp : d = zp
    · left
      subst d
      have hgeom : nbr (lastTerminal μ p s b).1 zp =
          (penultimateTerminal μ p s b).1 := by
        have hq5 : (lastTerminal μ p s b).1 =
            pos 2 (sourceStoreY (delta s b).1 + 1) 0 := by
          cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
            patchMove,northShift,pos]
        have hq4 : (penultimateTerminal μ p s b).1 =
            pos 2 (sourceStoreY (delta s b).1 + 1) 1 := by
          cases p <;> simp [lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,evenTerminal,
            oddTerminal,
            patchMove,northShift,pos]
        rw [hq5,hq4]
        ext k
        fin_cases k <;>
          norm_num [nbr,pos,Position.translate,Direction.step,
            Pi.single_apply,AxisSign.coefficient,Fin.ext_iff,zp] <;> omega
      rw [hgeom]
      exact hprev
    · right
      have hxp : d ≠ xp := by simpa only using hne
      cases p <;> simp [indexedIncoming,lastTerminal,penultimateTerminal,
        Tile.Construction.Passes.Delay.TerminalIndexed.terminalMove,
            Tile.Construction.Passes.Delay.TerminalIndexed.terminalCount,terminalMoves,
        evenTerminal,oddTerminal,patchMove,changedStoreTile,tile2,hzp,hxp,
        storeX,pos]

private theorem changedReturn_returnPath_source (μ ν : Mode)
    (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedReturnTile μ p s b i e =
      some (.north ν (.returnPath tr k))) :
    returnTile μ p s b i e =
      some (.north ν (.returnPath tr k)) := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try { cases Option.some.inj hf }
  exact hf

theorem returnTile_receiver_index (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i j : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hf : changedReturnTile μ p s b j
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val+1,hi⟩)).opposite =
      some (.north μ (.returnPath (transitionOf p s b) (i.val+1)))) :
    j.val = i.val + 1 := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
    (returnPoint p (delta s b).1 i)
    (returnPoint p (delta s b).1 ⟨i.val+1,hi⟩)
  have hraw := changedReturn_returnPath_source μ μ p s b j d.opposite
    (transitionOf p s b) (i.val+1) hf
  simp only [returnTile] at hraw
  by_cases hin : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 j) (predecessor p (delta s b).1 j)
  · rw [if_pos hin] at hraw
    have h := (NorthPort.returnPath.inj
      (Label.north.inj (Option.some.inj hraw)).2).2
    simpa using h
  · rw [if_neg hin] at hraw
    by_cases hout : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j) (successor p (delta s b).1 j)
    · rw [if_pos hout] at hraw
      by_cases hj : j.val + 1 < (returnPoints p (delta s b).1).length
      · rw [if_pos hj] at hraw
        have h := (NorthPort.returnPath.inj
          (Label.north.inj (Option.some.inj hraw)).2).2
        have heq : j = i := Fin.ext (by omega)
        subst j
        have hs : successor p (delta s b).1 i =
            returnPoint p (delta s b).1 ⟨i.val+1,hi⟩ := by
          simp [successor,hi]
        rw [hs] at hout
        exact False.elim (Direction.opposite_ne_self d hout)
      · rw [if_neg hj] at hraw
        simp at hraw
    · rw [if_neg hout] at hraw
      contradiction

private theorem rawStore_no_returnSucc (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (k : Nat)
    (x : PhysicalMove 3 Label) (hx : x ∈ rawStorePiece μ p s b)
    (e : Direction 3)
    (hf : x.2 e = some (.north ν (.returnPath tr (k+1)))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2] at hf <;> split_ifs at hf <;> simp_all
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2] at hf <;> split_ifs at hf <;> simp_all
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2] at hf
    split_ifs at hf <;> simp_all
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega

theorem nativeStore_no_returnSucc (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (k : Nat)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeStorePiece μ p s b)
    (e : Direction 3) :
    x.2 e ≠ some (.north ν (.returnPath tr (k+1))) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2] at hf
      split_ifs at hf <;> simp_all
    · have hfx : changedStoreTile μ p s b q t e =
          some (.north ν (.returnPath tr (k+1))) := by
        simpa [hbridge] using hf
      simp only [changedStoreTile] at hfx
      split_ifs at hfx <;> try { simp at hfx }
      exact rawStore_no_returnSucc μ ν p s b tr k (q,t) hraw e hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t e = _ at hf
    simp only [changedStoreTile] at hf
    split_ifs at hf <;> try { simp at hf }
    exact rawStore_no_returnSucc μ ν p s b tr k (q,t) hraw e hf

private theorem rawStore_no_bridge1 (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (out : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ rawStorePiece μ p s b)
    (e : Direction 3)
    (hf : x.2 e = some (.north ν (.bridge tr 1 out))) : False := by
  simp only [rawStorePiece,List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile,bridgeStartTile,northCornerTile,
        tile2] at hf <;> split_ifs at hf <;> simp_all
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile,startSecondTile,bridgeStartTile,
        northCornerTile,tile2] at hf <;> split_ifs at hf <;> simp_all
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile,tile2] at hf
    split_ifs at hf <;> simp_all
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false]
        at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2] at hf <;> split_ifs at hf <;>
        simp_all <;> omega

theorem nativeStore_no_bridge1 (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr : Transition) (out : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeStorePiece μ p s b)
    (e : Direction 3) :
    x.2 e ≠ some (.north ν (.bridge tr 1 out)) := by
  intro hf
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge,tile2] at hf
      split_ifs at hf <;> simp_all
    · have hfx : changedStoreTile μ p s b q t e =
          some (.north ν (.bridge tr 1 out)) := by
        simpa [hbridge] using hf
      simp only [changedStoreTile] at hfx
      split_ifs at hfx <;> try { simp at hfx }
      exact rawStore_no_bridge1 μ ν p s b tr out (q,t) hraw e hfx
  · simp only [hbridge,↓reduceIte,List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t e = _ at hf
    simp only [changedStoreTile] at hf
    split_ifs at hf <;> try { simp at hf }
    exact rawStore_no_bridge1 μ ν p s b tr out (q,t) hraw e hf

private theorem changedReturn_label_decode (μ ν : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (returnPoints p (delta s b).1).length)
    (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedReturnTile μ p s b j e =
      some (.north ν (.returnPath tr k))) :
    μ = ν ∧ transitionOf p s b = tr := by
  have hraw := changedReturn_returnPath_source μ ν p s b j e tr k hf
  simp only [returnTile] at hraw
  split_ifs at hraw <;> simp_all

theorem nativeReturn_receiver_succ
    (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (i : Fin (returnPoints q (delta t c).1).length)
    (hi : i.val + 1 < (returnPoints q (delta t c).1).length)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint q (delta t c).1 i)
        (returnPoint q (delta t c).1 ⟨i.val+1,hi⟩)).opposite =
        some (.north ν (.returnPath (transitionOf q t c) (i.val+1)))) :
    μ = ν ∧ p = q ∧ s = t ∧ b = c ∧
      x.2 = (returnMove ν q t c ⟨i.val+1,hi⟩).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨j,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 j = true
  · simp only [returnChunk,hcross,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hface : changedReturnTile μ p s b j
          (Tile.Construction.Passes.Fan.StructuralGuide.toward
            (returnPoint q (delta t c).1 i)
            (returnPoint q (delta t c).1 ⟨i.val+1,hi⟩)).opposite =
          some (.north ν (.returnPath (transitionOf q t c) (i.val+1))) := hf
      obtain ⟨hm,htr⟩ := changedReturn_label_decode μ ν p s b j _
        (transitionOf q t c) (i.val+1) hface
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      have hj := returnTile_receiver_index ν q t c i j hi hface
      have he : j = ⟨i.val+1,hi⟩ := Fin.ext hj
      subst j
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · simp [returnBridge,tile2] at hf
      split_ifs at hf <;> simp_all
  · have hxmove : x = returnMove μ p s b j := by
      simpa [returnChunk,hcross] using hpart
    subst x
    obtain ⟨hm,htr⟩ := changedReturn_label_decode μ ν p s b j _
      (transitionOf q t c) (i.val+1) hf
    have hp : p = q := congrArg Transition.parity htr
    have hs : s = t := congrArg Transition.current htr
    have hb : b = c := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    have hj := returnTile_receiver_index ν q t c i j hi hf
    have he : j = ⟨i.val+1,hi⟩ := Fin.ext hj
    subst j
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem returnMove_mem_nativeReturnPath (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnMove μ p s b i ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk, hc]

/-- On an ordinary source return edge, the next physical tile receives the
actual indexed wire. The bridge crossing is handled as a separate route role. -/
theorem returnMove_succ_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hin : crossesIn p (delta s b).1 ⟨i.val + 1, hi⟩ = false) :
    (returnMove μ p s b ⟨i.val + 1, hi⟩).2
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩)).opposite =
      some (.north μ (.returnPath (transitionOf p s b) (i.val + 1))) := by
  let j : Fin (returnPoints p (delta s b).1).length := ⟨i.val + 1, hi⟩
  have hdir :
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 j)).opposite =
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j)
        (predecessor p (delta s b).1 j) := by
    rw [return_adjacent_opposite p (delta s b).1 i hi]
    rw [return_next_predecessor p (delta s b).1 i hi]
  rw [hdir]
  change changedReturnTile μ p s b j
    (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 j)
      (predecessor p (delta s b).1 j)) = _
  have hinj : crossesIn p (delta s b).1 j = false := hin
  have hnotDown : ¬(crossesDown p (delta s b).1 j = true ∧
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 j)
        (predecessor p (delta s b).1 j) = ym) := by
    rintro ⟨hc,he⟩
    exact return_crossing_input_ne_ym p (delta s b).1 j hc he
  simp [changedReturnTile, returnTile, hinj, hnotDown]
  rfl

/-- The complete typed DELAY family has one receiver at a non-bridge source
return edge. This is a family fibre statement; it does not assert a full-U4
receiver law or a route with discharged vacancy premises. -/
theorem delayFamily_returnPath_succ_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hin : crossesIn p (delta s b).1 ⟨i.val + 1, hi⟩ = false) :
    delayFamily.fibre
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (returnPoint p (delta s b).1 ⟨i.val + 1, hi⟩)).opposite
      (some (.north μ (.returnPath (transitionOf p s b) (i.val + 1)))) =
      {(returnMove μ p s b ⟨i.val + 1, hi⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    obtain ⟨ν,q,u,c,x,hx⟩ := returnPath_wire_source t ht _ _ rfl hf
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_returnSucc ν μ q u c
        (transitionOf p s b) i.val (x,t) hstore _ hf)
    · obtain ⟨_,_,_,_,he⟩ := nativeReturn_receiver_succ
        ν μ q p u s c b i hi (x,t) hreturn hf
      exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    have hpath := returnMove_mem_nativeReturnPath μ p s b ⟨i.val + 1, hi⟩
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnMove μ p s b ⟨i.val + 1, hi⟩).1, ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · exact returnMove_succ_face μ p s b i hi hin

/-- On its incoming yp face, the inserted second bridge receives only the
outgoing wire of the source return tile at the unique downward crossing. -/
theorem nativeReturn_bridgeFalse_yp (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 yp = some (.north ν
      (.bridge (transitionOf q t c) 1 false))) :
    x.2 = (returnBridge ν q t c).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hc,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hdir : yp ≠ ym := by decide
      simp [returnMove,changedReturnTile,returnTile] at hf
      split_ifs at hf <;> simp_all
    · have he : (.north μ (.bridge (transitionOf p s b) 1 false) : Label) =
          .north ν (.bridge (transitionOf q t c) 1 false) := by
        simpa [returnBridge,tile2,yp,ym] using hf
      have hm : μ = ν := (Label.north.inj he).1
      have htr : transitionOf p s b = transitionOf q t c :=
        (NorthPort.bridge.inj (Label.north.inj he).2).1
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      rfl
  · have hfalse : crossesDown p (delta s b).1 i = false := by
      cases hval : crossesDown p (delta s b).1 i <;> simp_all
    have hxmove : x = returnMove μ p s b i := by
      simpa [returnChunk,hfalse] using hpart
    subst x
    have hdir : yp ≠ ym := by decide
    simp [returnMove,changedReturnTile,returnTile] at hf
    split_ifs at hf <;> simp_all

end Tile.Construction.Passes.Delay.ReturnReceivers

#check Tile.Construction.Passes.Delay.ReturnReceivers.returnPath_wire_source
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.returnPath_wire_source
#check Tile.Construction.Passes.Delay.ReturnReceivers.nativeReturn_receiver_succ
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.nativeReturn_receiver_succ
#check Tile.Construction.Passes.Delay.ReturnReceivers.delayFamily_returnPath_succ_fibre
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.delayFamily_returnPath_succ_fibre
#check Tile.Construction.Passes.Delay.ReturnReceivers.nativeStore_no_bridge1
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.nativeStore_no_bridge1
#check Tile.Construction.Passes.Delay.ReturnReceivers.nativeReturn_bridgeFalse_yp
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.nativeReturn_bridgeFalse_yp

#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.delayFamily_returnPath0_xm_fibre_parity
#print axioms Tile.Construction.Passes.Delay.ReturnReceivers.terminal_returnHead_localStep_parity
