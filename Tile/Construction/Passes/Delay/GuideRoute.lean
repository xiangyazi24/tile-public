/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ReaderReceivers
public import Tile.Checker.RouteTransport

@[expose] public section


/-! The source-native 63-cell DELAY guide receiver and route certificate.
Interior guide edges are classified over the complete typed DELAY family;
the source entrance and fork aliases remain distinct. This is a component
of `Tile.Construction.Passes.Delay.Delay.delay_obligations.route`, not a full pass certificate. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Guide

def portCode : GuidePort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .fork => 63

theorem portCode_incoming (i : Fin 63) : portCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, portCode, hi]
  · simp [incoming, portCode, hi]
    omega

theorem portCode_outgoing (i : Fin 63) : portCode (outgoing i) = i.val + 1 := by
  by_cases hi : i.val + 1 < 63
  · simp [outgoing, portCode, hi]
  · simp [outgoing, portCode, hi]
    omega

theorem guide_receiver_label (μ ν : Mode) (p q : Parity) (s t : DState)
    (j : Fin 63) (e : Direction 3) (g : GuidePort)
    (hf : guideTile μ p s j e = some (.guide ν q t g)) :
    μ = ν ∧ p = q ∧ s = t := by
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem guide_receiver_index (μ : Mode) (p : Parity) (s : DState)
    (i j : Fin 63) (hi : i.val + 1 < 63)
    (hf : guideTile μ p s j (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite =
      some (.guide μ p s (outgoing i))) : j.val = i.val + 1 := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)
  change guideTile μ p s j d.opposite = _ at hf
  by_cases hin : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint j)
  · rw [hin, guide_incoming_face] at hf
    have h := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode h
    simpa only [portCode_incoming, portCode_outgoing] using hc
  · by_cases hout : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint j)
    · rw [hout, guide_outgoing_face] at hf
      have h := (Label.guide.inj (Option.some.inj hf)).2.2.2
      have hc := congrArg portCode h
      have hj : j = i := by
        apply Fin.ext
        simp only [portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · simp [guideTile, hin, hout] at hf

end Tile.Construction.Passes.Delay.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideExclusion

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

/-- Only interior guide wires; source entrance/fork sharing is preserved. -/
def isGuideEdge : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .guide _ _ _ (.edge _) => true
  | _ => false

def NoGuideEdge (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isGuideEdge g = true → t e ≠ some g

private theorem guideEdgeLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isGuideEdge l = false) (hg : isGuideEdge g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem guideEdgeLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isGuideEdge l = false)
    (hg : isGuideEdge g = true) : False :=
  guideEdgeLabel_ne l g hl hg (Option.some.inj he)

private theorem noGuideEdge_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isGuideEdge g₁ = false) (h₂ : isGuideEdge g₂ = false) :
    NoGuideEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideEdge_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoGuideEdge (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideEdgeLabel_false he rfl hg
      | contradiction

private theorem noGuideEdge_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideEdge (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideEdge x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_bridgeStartTile,
      noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile μ .even s b i
    · exact noGuideEdge_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_startSecondTile,
      noGuideEdge_bridgeStartTile, noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile μ .odd s b i
    · exact noGuideEdge_oddTerminal μ .odd s b (a, t) h

private theorem noGuideEdge_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideEdge_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEdge t := noGuideEdge_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideEdge_tile2 <;> simp [isGuideEdge]
    · simpa only [hbridge] using noGuideEdge_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedStoreTile μ p s b q t ht

private theorem noGuideEdge_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEdge (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction

private theorem noGuideEdge_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEdge (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact noGuideEdge_returnTile μ p s b i e g hg he

private theorem noGuideEdge_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideEdge t) : NoGuideEdge (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

private theorem noGuideEdge_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

private theorem noGuideEdge_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_changedReturnTile μ p s b i
    · apply noGuideEdge_tile2 <;> simp [isGuideEdge]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedReturnTile μ p s b i

theorem noGuideEdge_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGuideEdge_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEdge t := by
      cases p
      · exact noGuideEdge_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideEdge_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideEdge_changedLoTile μ p s b q t ht

theorem noGuideEdge_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction


theorem noGuideEdge_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoGuideEdge (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideEdge l = false → l ≠ g := by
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
    | exact guideEdgeLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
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
      exact guideEdgeLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- An interior guide wire in the station stock can only be received by
the next guide role. The entrance and fork aliases remain distinct cases. -/
theorem station_guide_receiver (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock)
    (hf : t (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite =
        some (.guide μ p s (outgoing i))) :
    t = guideTile μ p s ⟨i.val + 1, hi⟩ := by
  let e := (Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
  have hf' : t e = some (.guide μ p s (.edge ⟨i.val, by omega⟩)) := by
    simpa [e, outgoing, hi] using hf
  obtain ⟨ν, q, u, b, x, hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht') | hg) | hfork
  · obtain ⟨r, _, htile⟩ := List.mem_map.mp hr
    have he : readerTile ν q u b r = t := congrArg Prod.snd htile
    rw [← he] at hf'
    exact False.elim (noGuideEdge_readerTile ν q u b r e _ rfl hf')
  · exact False.elim (noGuideEdge_nativeStorePiece ν q u b (x,t) hs e _ rfl hf')
  · exact False.elim (noGuideEdge_nativeReturnPiece ν q u b (x,t) ht' e _ rfl hf')
  · obtain ⟨j, _, htile⟩ := List.mem_map.mp hg
    have he : guideTile ν q (delta u b).2 j = t := congrArg Prod.snd htile
    rw [← he] at hf ⊢
    obtain ⟨hν, hq, hu⟩ :=
      Tile.Construction.Passes.Delay.StructuralGuideReceivers.guide_receiver_label ν μ q p
          (delta u b).2 s
        j e _ (by simpa [e] using hf)
    subst ν
    subst q
    rw [hu] at hf ⊢
    have hj := Tile.Construction.Passes.Delay.StructuralGuideReceivers.guide_receiver_index μ p s i
        j hi hf
    have hjeq : j = ⟨i.val + 1, hi⟩ := Fin.ext hj
    subst j
    rfl
  · have he : t = forkTile ν q u b := congrArg Prod.snd hfork
    rw [he] at hf'
    exact False.elim (noGuideEdge_forkTile ν q u b e _ rfl hf')

theorem station_guide_fibre (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    stationFamily.fibre (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
      (some (.guide μ p s (outgoing i))) =
        {guideTile μ p s ⟨i.val + 1, hi⟩} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    exact Finset.mem_singleton.mpr (station_guide_receiver μ p s i hi t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨u,b,hs⟩ := hstate
    have hmem : guideTile μ p s ⟨i.val + 1,hi⟩ ∈ stationFamily.stock := by
      apply (mem_stationFamily_stock_iff _).mpr
      let j : Fin 63 := ⟨i.val + 1, hi⟩
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j
      refine ⟨μ,p,u,b,pos a.1 a.2.1 a.2.2, ?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      rw [← hs]
      exact List.mem_map.mpr ⟨j, by simp, rfl⟩
    refine ⟨hmem, ?_⟩
    rw [guide_successor_face μ p s i hi, guide_outgoing_face]

/-- Release roles cannot emit a private guide edge, so the station fibre
is also the joint operational DELAY fibre. -/
theorem delayFamily_guide_fibre (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    delayFamily.fibre (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
      (some (.guide μ p s (outgoing i))) =
        {guideTile μ p s ⟨i.val + 1, hi⟩} := by
  let e := (Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
  have hr : routeFamily.fibre e (some (.guide μ p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨ht, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile ν q (keyOf u.val) r = t at he
    rw [← he] at hf
    have hf' : roleTile ν q (keyOf u.val) r e =
        some (.guide μ p s (.edge ⟨i.val, by omega⟩)) := by
      simpa [outgoing, hi] using hf
    exact noGuideEdge_roleTile ν q (keyOf u.val) r e _ rfl hf'
  rw [delayFamily_fibre_union, hr]
  simp only [Finset.union_empty]
  exact station_guide_fibre μ p s hstate i hi

/-- One physical guide successor satisfies the actual canonical route step
over the joint typed DELAY inventory. -/
theorem guide_localStep (S : Tile.ATAM.System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) ∉ occupied)
    (hprev : nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q, guideTile μ p s i),
        Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i),
        (nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)),
          guideTile μ p s ⟨i.val + 1, hi⟩)⟩ := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)
  refine ⟨rfl, hnext, ?_, ?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (guideTile μ p s i) d = {guideTile μ p s ⟨i.val + 1, hi⟩}
    have hface : guideTile μ p s i d = some (.guide μ p s (outgoing i)) := by
      simpa [d] using guide_outgoing_face μ p s i
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (d.opposite,
        some (.guide μ p s (outgoing i))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_guide_fibre μ p s hstate i hi]
  · intro e he
    by_cases hp : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)
    · subst e
      exact Or.inl hprev
    · right
      simp [indexedIncoming, guideTile, hp, he]

#check delayFamily_guide_fibre
#print axioms delayFamily_guide_fibre
#check guide_localStep
#print axioms guide_localStep


end Tile.Construction.Passes.Delay.StructuralGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.StructuralGuideExclusion
open Tile.Construction.Passes.Fan.StructuralGuide

def guideIndex (i : Nat) : Fin 63 := ⟨i % 63, Nat.mod_lt _ (by decide)⟩

def guidePos (i : Nat) : Position 3 :=
  let q := thisPoint (guideIndex i)
  pos q.1 q.2.1 q.2.2

def guideMove (μ : Mode) (p : Parity) (s : DState) (i : Nat) :
    PhysicalMove 3 Label :=
  (guidePos i, Tile.Construction.Passes.Delay.Guide.guideTile μ p s (guideIndex i))

def guideOccupied (i : Nat) : Finset (Position 3) :=
  insert (pos 7 1 0) ((Finset.range i).image guidePos)

theorem guideIndex_eq (i : Nat) (hi : i < 63) : guideIndex i = ⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

private theorem next_position (i : Fin 63) (hi : i.val + 1 < 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (nextPoint i)) =
      guidePos (i.val + 1) := by
  decide +revert

private theorem next_vacant (i : Fin 63) (hi : i.val + 1 < 63) :
    guidePos (i.val + 1) ∉ guideOccupied i.val := by
  decide +revert

private theorem previous_occupied (i : Fin 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (prevPoint i)) ∈
      guideOccupied i.val := by
  decide +revert

theorem guideOccupied_succ (i : Nat) :
    guideOccupied (i + 1) = insert (guidePos i) (guideOccupied i) := by
  have hr : Finset.range (i + 1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  simp [guideOccupied, hr, Finset.insert_comm]

theorem guide_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied i.val)
      ⟨guideMove μ p s i.val, toward (thisPoint i) (nextPoint i),
        guideMove μ p s (i.val + 1)⟩ := by
  have h := guide_localStep S hstock hpositive μ p s hstate i hi
    (guidePos i.val) (guideOccupied i.val)
    (by rw [next_position i hi]; exact next_vacant i hi)
    (previous_occupied i)
  simpa only [guideMove, guideIndex_eq i.val i.isLt,
    guideIndex_eq (i.val + 1) hi, next_position i hi] using h

theorem guide_range_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (n k : Nat) (hbound : k + n ≤ 63) :
    RouteOK S (canonicalIndex S.tileSet) (guideOccupied k)
      ((List.range' k n).map (guideMove μ p s)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range', RouteOK]
    | succ n =>
      rw [List.range'_succ, List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied k)
        ⟨guideMove μ p s k, out, guideMove μ p s (k + 1)⟩) ∧ _
      constructor
      · have hk : k < 63 := by omega
        have hk1 : k + 1 < 63 := by omega
        exact ⟨_, guide_source_localStep S hstock hpositive μ p s hstate ⟨k,hk⟩ hk1⟩
      · have hb : k + 1 + (n + 1) ≤ 63 := by omega
        have h := ih (k + 1) hb
        simpa only [guideOccupied_succ, List.range'_succ, List.map_cons, guideMove] using h

theorem guidePiece_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (u : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta u b).2) := by
  have h := guide_range_route S hstock hpositive μ p (delta u b).2
    ⟨u,b,rfl⟩ 63 0 (by omega)
  have heq : (List.range' 0 63).map (guideMove μ p (delta u b).2) =
      Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta u b).2 := by
    apply List.ext_getElem
    · simp [Tile.Construction.Passes.Delay.Guide.guidePiece]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range']
      simp [Tile.Construction.Passes.Delay.Guide.guidePiece, guideMove, guidePos,
        guideIndex_eq i (by simpa using h₁)]
  simpa only [heq, guideOccupied, Finset.range_zero, Finset.image_empty,
    Finset.insert_empty] using h

#check guidePiece_route
#print axioms guidePiece_route

end Tile.Construction.Passes.Delay.GuideRoute
