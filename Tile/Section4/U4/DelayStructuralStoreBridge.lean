/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStorePrefix

@[expose] public section


/-! The next actual native DELAY store edge joins the second odd start (or
first even start) to the shared bridge-start tile. Its label preserves the
semantic transition; source occurrences remain quotiented by physical tile. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralStoreRoute
open Tile.Section4.U4.DelayStructuralStoreReceivers
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralStoreDecoder

private theorem other_zm (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = northCornerTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, zm, xp, xm, zp]
  all_goals simp [startSecondTile, northCornerTile, northRunTile,
    tile2, zm, xp, xm, yp, ym, zp]

private theorem even_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

private theorem odd_terminal_zm (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 zm ≠ some (.north μ₀ (.store tr₀ .saSb)) := by
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, zm, xp, xm, zp, ym]

private theorem changedStore_zm (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) :
    changedStoreTile μ p s b q t zm = t zm := by
  simp [changedStoreTile, zm, yp, ym]

/-- Among a raw native store source path, only its bridge-start tile receives
an `.saSb` wire on zm, for either parity. -/
theorem rawStore_saSb_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .saSb))) :
    x = (pos (storeX p) (sourceStartY b) 1, bridgeStartTile μ p s b) ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp at hstart
      rcases hstart with rfl | rfl | rfl
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _ (Or.inl rfl) hf)
      · have hkey : μ = μ₀ ∧ transitionOf .even s b = tr₀ := by
          simpa [bridgeStartTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
      · exact False.elim (other_zm μ μ₀ .even s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .even s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_zm μ μ₀ s b tr₀ x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _ (Or.inl rfl) hf)
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inl rfl)) hf)
      · subst x
        have hkey : μ = μ₀ ∧ transitionOf .odd s b = tr₀ := by
          simpa [bridgeStartTile, tile2, zm] using hf
        exact ⟨rfl,hkey.1,hkey.2⟩
      · subst x
        exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_zm μ μ₀ .odd s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_zm μ μ₀ s b tr₀ x hterm hf)

/-- The translated bridge-start retains its zm receiver; the inserted
vertical bridge has no zm store wire. -/
theorem nativeStore_saSb_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 zm = some (.north μ₀ (.store tr₀ .saSb))) :
    x.2 = bridgeStartTile μ p s b ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, zm, ym, yp] at hf
    · change changedStoreTile μ p s b _ t zm = _ at hf
      rw [changedStore_zm] at hf
      obtain ⟨he,hm,htr⟩ := rawStore_saSb_any μ μ₀ p s b tr₀
        (q,t) (by simpa only [hbridge] using hraw) hf
      have hq := congrArg Prod.fst he
      change q = pos (storeX p) (sourceStartY b) 1 at hq
      rw [hbridge] at hq
      have hz := congrFun hq 2
      change (2 : Int) = 1 at hz
      omega
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t zm = _ at hf
    rw [changedStore_zm] at hf
    obtain ⟨he,hm,htr⟩ := rawStore_saSb_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b) 1 at hq
    change t = bridgeStartTile μ p s b at ht
    subst q; subst t
    exact ⟨by simp [changedStoreTile, pos, yp, ym],hm,htr⟩

theorem bridgeStart_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, bridgeStartTile μ p s b) ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b) 1
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q,bridgeStartTile μ p s b), ?_, ?_⟩
  · cases p <;> simp [rawStorePiece, q]
  · simp [q,y,changedStoreTile,pos,yp,ym]

/-- The source bridge-start is the only typed-family zm receiver for this
semantic `.saSb` wire, for both parities. -/
theorem delayFamily_store_saSb_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre zm (some (.north μ (.store (transitionOf p s b) .saSb))) =
      {bridgeStartTile μ p s b} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht zm
      (.north μ (.store (transitionOf p s b) .saSb)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_saSb_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := bridgeStart_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [bridgeStartTile, tile2, zm]

/-- The next odd store move rises from the second start cell into the
shared bridge start; the previously placed first start blocks its xp face. -/
theorem rise_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hfirst : pos (storeX p + 1) (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStartY b) 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨riseMove μ p s b, zp,
        (pos (storeX p) (sourceStartY b) 1, bridgeStartTile μ p s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 0) zp =
      pos (storeX p) (sourceStartY b) 1
    cases p <;> cases b <;> decide
  · have hface : (riseMove μ p s b).2 zp =
        some (.north μ (.store (transitionOf p s b) .saSb)) := by
      cases p <;> simp [riseMove,startTile,startSecondTile,tile2,zp,xp]
    have hop : zp.opposite = zm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (zm, some (.north μ (.store (transitionOf p s b) .saSb))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Family.mem_fibre, delayFamily_store_saSb_fibre]
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStartY b) 0) xp =
          pos (storeX p + 1) (sourceStartY b) 0 := by
        cases p <;> cases b <;> decide
      change nbr (pos (storeX p) (sourceStartY b) 0) xp ∈ occupied
      rw [hgeom]
      exact hfirst
    · right
      cases p <;> simp [indexedIncoming,riseMove,startTile,startSecondTile,tile2,hne,hxp]

theorem odd_second_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hfirst : pos 0 (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (-1) (sourceStartY b) 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b), zp,
        (pos (-1) (sourceStartY b) 1, bridgeStartTile μ .odd s b)⟩ := by
  exact rise_bridge_localStep S hstock hpositive μ .odd s b occupied hfirst hvacant

/-- Source reader/start prefix extended to SB for either parity. -/
def readerBridgePrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerRisePrefix μ p s b ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)]

/-- Reuse the established reader/start route and append its common rise edge. -/
theorem readerBridgePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerRisePrefix μ p s b))
    (hvacant : pos (storeX p) (sourceStartY b) 1 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerBridgePrefix μ p s b) := by
  let B := DelayStructuralIndexedRoute.occupiedAfter A (readerRisePrefix μ p s b).dropLast
  have hp : pos (storeX p + 1) (sourceStartY b) 0 ∈ B := by
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    cases p <;> cases b <;>
      simp [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,readerPos,
        sourceStartY,branchY,storeX,pos]
  have hv : pos (storeX p) (sourceStartY b) 1 ∉ B := by
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    cases p <;> cases b <;>
      simp_all [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,readerPos,
        sourceStartY,branchY,storeX,pos]
  have hs := readerRisePrefix_split μ p s b
  rw [←hs] at hpre
  have hlocal := rise_bridge_localStep S hstock hpositive μ p s b B hp hv
  have h := DelayStructuralIndexedRoute.route_splice S (canonicalIndex S.tileSet) A
    (readerRisePrefix μ p s b).dropLast (riseMove μ p s b)
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)]
    hpre ⟨⟨zp,hlocal⟩,trivial⟩
  unfold readerBridgePrefix
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h


def oddReaderBridgePrefix (μ : Mode) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  oddReaderStorePrefix μ s b ++
    [(pos (-1) (sourceStartY b) 1, bridgeStartTile μ .odd s b)]

/-- Eleven actual odd source placements now run through the north store
bridge start, with the two new moves checked against whole typed stock. -/
theorem oddReaderBridgePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hsecondVac : pos (-1) (sourceStartY b) 0 ∉ occupied)
    (hbridgeVac : pos (-1) (sourceStartY b) 1 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (oddReaderBridgePrefix μ s b) := by
  exact readerBridgePrefix_route S hstock hpositive μ .odd s b occupied
    (oddReaderStorePrefix_route S hstock hpositive μ s b occupied
      hparent hguard hreaderVac hstartVac hsecondVac) hbridgeVac

#check rawStore_saSb_any
#print axioms rawStore_saSb_any
#check delayFamily_store_saSb_fibre
#print axioms delayFamily_store_saSb_fibre
#check odd_second_bridge_localStep
#print axioms odd_second_bridge_localStep
#check oddReaderBridgePrefix_route
#print axioms oddReaderBridgePrefix_route

end Tile.Section4.U4.DelayStructuralStoreBridge

#print axioms Tile.Section4.U4.DelayStructuralStoreBridge.rise_bridge_localStep
#print axioms Tile.Section4.U4.DelayStructuralStoreBridge.readerBridgePrefix_route
