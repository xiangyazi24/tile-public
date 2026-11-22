/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Receivers

@[expose] public section


/-! Source-role classification of the complete typed DELAY reader receiver. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station

/-- Labels internal to the reader chain. SA is excluded because the store
receives it; LO is excluded because the return path produces it. -/
def isReaderLabel : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.ln ..) | .north _ (.bi ..) | .north _ (.cp ..)
  | .north _ (.branch ..) | .north _ (.q ..) | .north _ (.d ..) => true
  | _ => false

/-- A non-reader source piece has no reader-internal label on any face. -/
def NoReader (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isReaderLabel g = true → t e ≠ some g

private theorem readerLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isReaderLabel l = false) (hg : isReaderLabel g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem readerLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isReaderLabel l = false)
    (hg : isReaderLabel g = true) : False :=
  readerLabel_ne l g hl hg (Option.some.inj he)

private theorem noReader_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isReaderLabel g₁ = false) (h₂ : isReaderLabel g₂ = false) :
    NoReader (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noReader_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoReader (guideTile μ p s i) := by
  intro e g hg
  intro he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

theorem noReader_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoReader x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noReader_guideTile μ p s i

private theorem noReader_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoReader (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoReader x.2 := by
  cases p
  · simp [rawStorePiece, noReader_startTile, noReader_bridgeStartTile,
      noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .even s b i
    · exact noReader_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noReader_startTile, noReader_startSecondTile,
      noReader_bridgeStartTile, noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .odd s b i
    · exact noReader_oddTerminal μ .odd s b (a, t) h

private theorem noReader_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) :
    NoReader (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noReader_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReader t := noReader_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noReader_tile2 <;> simp [isReaderLabel]
    · simpa only [hbridge] using noReader_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReader_changedStoreTile μ p s b q t ht

private theorem noReader_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

private theorem noReader_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact noReader_returnTile μ p s b i e g hg he

private theorem noReader_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) : NoReader (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

private theorem noReader_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

private theorem noReader_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noReader_changedReturnTile μ p s b i
    · apply noReader_tile2 <;> simp [isReaderLabel]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noReader_changedReturnTile μ p s b i

theorem noReader_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noReader_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoReader t := by
      cases p
      · exact noReader_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noReader_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noReader_changedLoTile μ p s b q t ht

theorem noReader_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

/-- The LN incoming face fixes mode, parity and state; its read bit is unused. -/
theorem reader_receiver_ln (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (h : readerTile μ' p' s' b r xm = some (.north μ (.ln p s 0))) :
    readerTile μ' p' s' b r = readerTile μ p s false .ln := by
  cases r <;> cases b <;>
    simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Membership is decomposed by the native station source pieces. -/
theorem station_receiver_ln (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b)
    (h : x.2 xm = some (.north μ (.ln p s 0))) :
    x.2 = readerTile μ p s false .ln := by
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact reader_receiver_ln μ μ' p p' s s' b r h
  · exact False.elim (noReader_nativeStorePiece μ' p' s' b x hs xm (.north μ (.ln p s 0)) rfl h)
  · exact False.elim (noReader_nativeReturnPiece μ' p' s' b x ht xm (.north μ (.ln p s 0)) rfl h)
  · exact False.elim (noReader_guidePiece μ' p' (delta s' b).2 x hg xm (.north μ (.ln p s 0)) rfl h)
  · subst x
    exact False.elim (noReader_forkTile μ' p' s' b xm (.north μ (.ln p s 0)) rfl h)

/-- The PB incoming face fixes mode, parity and state; its read bit is unused. -/
theorem reader_receiver_pb (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (h : readerTile μ' p' s' b r xm = some (.north μ (.ln p s 1))) :
    readerTile μ' p' s' b r = readerTile μ p s false .pb := by
  cases r <;> cases b <;>
    simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Membership is decomposed by the native station source pieces. -/
theorem station_receiver_pb (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b)
    (h : x.2 xm = some (.north μ (.ln p s 1))) :
    x.2 = readerTile μ p s false .pb := by
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact reader_receiver_pb μ μ' p p' s s' b r h
  · exact False.elim (noReader_nativeStorePiece μ' p' s' b x hs xm (.north μ (.ln p s 1)) rfl h)
  · exact False.elim (noReader_nativeReturnPiece μ' p' s' b x ht xm (.north μ (.ln p s 1)) rfl h)
  · exact False.elim (noReader_guidePiece μ' p' (delta s' b).2 x hg xm (.north μ (.ln p s 1)) rfl h)
  · subst x
    exact False.elim (noReader_forkTile μ' p' s' b xm (.north μ (.ln p s 1)) rfl h)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.Inventory

/-- Keyed route source roles have no reader-internal label. -/
theorem noReader_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoReader (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isReaderLabel l = false → l ≠ g := by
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
    | exact readerLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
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
      exact readerLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The complete typed operational DELAY stock has exactly the native LN
receiver on the LU output glue. This is the fibre used by the driver step. -/
theorem delayFamily_reader_ln_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.ln p s 0))) =
      {readerTile μ p s false .ln} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ', p', s', b, q, hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_ln μ μ' p p' s s' b (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r xm (.north μ (.ln p s 0)) rfl hf)
  · intro ht
    have ht' : t = readerTile μ p s false .ln := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,false,readerPos false .ln,?_⟩
      simp [stationPiece, nativeStationPiece, readerPiece]
    · simp [readerTile, xm]

/-- The complete typed operational DELAY stock has exactly the native PB
receiver on the LN output glue. This is the fibre used by the driver step. -/
theorem delayFamily_reader_pb_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.ln p s 1))) =
      {readerTile μ p s false .pb} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ', p', s', b, q, hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_pb μ μ' p p' s s' b (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r xm (.north μ (.ln p s 1)) rfl hf)
  · intro ht
    have ht' : t = readerTile μ p s false .pb := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,false,readerPos false .pb,?_⟩
      simp [stationPiece, nativeStationPiece, readerPiece]
    · simp [readerTile, xm]

/-- Any reader-role classifier lifts to the complete typed DELAY inventory:
every other source piece excludes all reader-internal labels. -/
theorem delayFamily_reader_fibre (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hg : isReaderLabel g = true)
    (hface : readerTile μ p s b r e = some g)
    (hunique : ∀ μ' p' s' b' r', readerTile μ' p' s' b' r' e = some g →
      readerTile μ' p' s' b' r' = readerTile μ p s b r) :
    delayFamily.fibre e (some g) = {readerTile μ p s b r} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ',p',s',b',q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece, nativeStationPiece, List.mem_append,
        List.mem_singleton] at hq
      rcases hq with (((hr | hs) | ht) | hg') | hfork
      · obtain ⟨r', _, heq⟩ := List.mem_map.mp hr
        have heqt := congrArg Prod.snd heq
        change readerTile μ' p' s' b' r' = t at heqt
        subst t
        exact Finset.mem_singleton.mpr (hunique μ' p' s' b' r' hf)
      · exact False.elim (noReader_nativeStorePiece μ' p' s' b' (q,t) hs e g hg hf)
      · exact False.elim (noReader_nativeReturnPiece μ' p' s' b' (q,t) ht e g hg hf)
      · exact False.elim (noReader_guidePiece μ' p' (delta s' b').2 (q,t) hg' e g hg hf)
      · have heqt := congrArg Prod.snd hfork
        change t = forkTile μ' p' s' b' at heqt
        subst t
        exact False.elim (noReader_forkTile μ' p' s' b' e g hg hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r'⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r' = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r' e g hg hf)
  · intro ht
    have ht' := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), hface⟩
    apply (mem_stationFamily_stock_iff _).mpr
    refine ⟨μ,p,s,b,readerPos b r,?_⟩
    have hr : (readerPos b r, readerTile μ p s b r) ∈ readerPiece μ p s b := by
      cases r <;> simp [readerPiece]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr)))

/-- Complete typed DELAY receiver fibre for the source `bl` reader role. -/
theorem delayFamily_reader_bl_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre zp (some (.north μ (.bi p s))) =
      {readerTile μ p s false .bl} := by
  apply delayFamily_reader_fibre μ p s false .bl zp (.north μ (.bi p s)) rfl
  · rfl
  · intro μ' p' s' b' r' h
    cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `en` reader role. -/
theorem delayFamily_reader_en_fibre (μ : Mode) (p : Parity) (s : DState) :
    delayFamily.fibre xm (some (.north μ (.cp p s))) =
      {readerTile μ p s false .en} := by
  apply delayFamily_reader_fibre μ p s false .en xm (.north μ (.cp p s)) rfl
  · rfl
  · intro μ' p' s' b' r' h
    cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branch` reader role. -/
theorem delayFamily_reader_branch_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre (if b then ym else yp) (some (.north μ (.branch p s b))) =
      {readerTile μ p s b .branch} := by
  apply delayFamily_reader_fibre μ p s b .branch (if b then ym else yp) (.north μ (.branch p s b))
      rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branchBack` reader role. -/
theorem delayFamily_reader_branchBack_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.q p s b))) =
      {readerTile μ p s b .branchBack} := by
  apply delayFamily_reader_fibre μ p s b .branchBack xp (.north μ (.q p s b)) rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Complete typed DELAY receiver fibre for the source `branchLow` reader role. -/
theorem delayFamily_reader_branchLow_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre (if b then ym else yp) (some (.north μ (.d p s b))) =
      {readerTile μ p s b .branchLow} := by
  apply delayFamily_reader_fibre μ p s b .branchLow (if b then ym else yp) (.north μ (.d p s b)) rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

#print axioms delayFamily_reader_bl_fibre
#print axioms delayFamily_reader_en_fibre
#print axioms delayFamily_reader_branch_fibre
#print axioms delayFamily_reader_branchBack_fibre
#print axioms delayFamily_reader_branchLow_fibre

#check delayFamily_reader_ln_fibre
#print axioms delayFamily_reader_ln_fibre
#check delayFamily_reader_pb_fibre
#print axioms delayFamily_reader_pb_fibre

end Tile.Construction.Passes.Delay.ReaderReceivers
