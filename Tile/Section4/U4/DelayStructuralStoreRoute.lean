/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralGuideRoute

@[expose] public section


/-! The internal source store ports have no receiver outside native store
roles. This is the first classifier for the actual PassDriverDelay route. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreRoute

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

def isStoreWire : DelayStructuralCore.Label → Bool
  | .north _ (.store ..) | .north _ (.northPath ..)
  | .north _ (.evenJog ..) | .north _ (.evenDrop ..)
  | .north _ (.oddRepair ..) | .north _ (.bridge _ 0 _) => true
  | _ => false

def NoStoreWire (t : PhysicalTile 3 DelayStructuralCore.Label) : Prop :=
  ∀ (e : Direction 3) (g : DelayStructuralCore.Label),
    isStoreWire g = true → t e ≠ some g

private theorem storeWireLabel_ne (l g : DelayStructuralCore.Label)
    (hl : isStoreWire l = false) (hg : isStoreWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem storeWireLabel_false {l g : DelayStructuralCore.Label}
    (he : some l = some g) (hl : isStoreWire l = false)
    (hg : isStoreWire g = true) : False :=
  storeWireLabel_ne l g hl hg (Option.some.inj he)

private theorem noStoreWire_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : DelayStructuralCore.Label)
    (h₁ : isStoreWire g₁ = false) (h₂ : isStoreWire g₂ = false) :
    NoStoreWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noStoreWire_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : DelayStructuralReader.Role) :
    NoStoreWire (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact storeWireLabel_false he rfl hg
      | contradiction

theorem noStoreWire_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoStoreWire (guideTile μ p s i) := by
  intro e g hg he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction

private theorem noStoreWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoStoreWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction

private theorem noStoreWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoStoreWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact storeWireLabel_false he rfl hg } <;> try contradiction
  exact noStoreWire_returnTile μ p s b i e g hg he

private theorem noStoreWire_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : NoStoreWire t) : NoStoreWire (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact storeWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

private theorem noStoreWire_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noStoreWire_tile2 <;> simp [isStoreWire]

private theorem noStoreWire_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noStoreWire_tile2 <;> simp [isStoreWire]

theorem noStoreWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noStoreWire_changedReturnTile μ p s b i
    · apply noStoreWire_tile2 <;> simp [isStoreWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noStoreWire_changedReturnTile μ p s b i

theorem noStoreWire_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoStoreWire x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noStoreWire_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoStoreWire t := by
      cases p
      · exact noStoreWire_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noStoreWire_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noStoreWire_changedLoTile μ p s b q t ht

theorem noStoreWire_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoStoreWire (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
    | contradiction


theorem noStoreWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : DelayStructuralRouteRoles.Role k) : NoStoreWire (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isStoreWire l = false → l ≠ g := by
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
    | exact storeWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact storeWireLabel_false he rfl hg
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
      exact storeWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl


/-- A stock tile receiving a store-internal wire comes from a native store
piece. Source occurrence indices may alias the same physical tile. -/
theorem store_receiver_source (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : t ∈ delayFamily.stock) (e : Direction 3)
    (g : DelayStructuralCore.Label) (hg : isStoreWire g = true)
    (hf : t e = some g) :
    ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool)
      (q : Position 3),
      (q,t) ∈ nativeStorePiece μ p s b := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece, nativeStationPiece, List.mem_append,
      List.mem_singleton] at hq
    rcases hq with (((hreader | hstore) | hreturn) | hguide) | hfork
    · obtain ⟨r, _, htile⟩ := List.mem_map.mp hreader
      have he : readerTile μ p s b r = t := congrArg Prod.snd htile
      rw [← he] at hf
      exact False.elim (noStoreWire_readerTile μ p s b r e g hg hf)
    · exact ⟨μ,p,s,b,q,hstore⟩
    · exact False.elim (noStoreWire_nativeReturnPiece μ p s b (q,t) hreturn e g hg hf)
    · obtain ⟨i,_,htile⟩ := List.mem_map.mp hguide
      have he : guideTile μ p (delta s b).2 i = t := congrArg Prod.snd htile
      rw [← he] at hf
      exact False.elim (noStoreWire_guideTile μ p (delta s b).2 i e g hg hf)
    · have he : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [he] at hf
      exact False.elim (noStoreWire_forkTile μ p s b e g hg hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,he⟩ := Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at he
    rw [← he] at hf
    exact False.elim (noStoreWire_roleTile μ p (keyOf s.val) r e g hg hf)

#check noStoreWire_nativeReturnPiece
#print axioms noStoreWire_nativeReturnPiece
#check noStoreWire_roleTile
#print axioms noStoreWire_roleTile
#check store_receiver_source
#print axioms store_receiver_source

end Tile.Section4.U4.DelayStructuralStoreRoute
