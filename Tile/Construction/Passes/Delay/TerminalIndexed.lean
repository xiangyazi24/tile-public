/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.IndexedRoute
public import Tile.Construction.Passes.Delay.PassRouteRun

@[expose] public section


/-! Parity-indexed source terminal cells. Both five-cell even and six-cell odd
paths use the same receiver classifier and route induction. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TerminalIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.ReaderRoute
open Tile.Construction.Passes.Delay.StorePrefix
open Tile.Construction.Passes.Delay.StoreBridge
open Tile.Construction.Passes.Delay.StoreCorner
open Tile.Construction.Passes.Delay.StoreRun
open Tile.Construction.Passes.Delay.StoreBridge0
open Tile.Construction.Passes.Delay.PassRouteRun
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.StoreRoute

/-- Number of source terminal cells, including the return-path producer. -/
def terminalCount : Parity → Nat | .even => 5 | .odd => 6

def rawTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  match p with
  | .even => evenTerminal μ p s b
  | .odd => oddTerminal μ p s b

theorem terminalMoves_length (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (terminalMoves μ p s b).length = terminalCount p := by
  cases p <;> simp [terminalCount,terminalMoves,evenTerminal,oddTerminal]

/-- Source terminal move after the native north translation and entry patch. -/
def terminalMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p)) : PhysicalMove 3 Label :=
  (terminalMoves μ p s b)[i.val]'(by rw [terminalMoves_length]; exact i.isLt)

def receiverDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  match p with
  | .even => if i.val < 2 then xm else zp
  | .odd => if i.val = 0 ∨ i.val = 4 then zp else xm

def outputDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  match p with
  | .even => if i.val < 2 then xp else zm
  | .odd => if i.val = 0 ∨ i.val = 4 then zm else xp

/-- Internal wire indexed by edge rather than tile identity. -/
def edgeWire (μ : Mode) (p : Parity) (tr : Transition)
    (i : Fin (terminalCount p - 1)) : Label :=
  match p with
  | .even => if h : i.val < 2 then .north μ (.evenJog tr ⟨i.val,h⟩)
      else .north μ (.evenDrop tr ⟨i.val-2,by have hi :=
                                                  i.isLt; simp only [terminalCount] at hi; omega⟩)
  | .odd => .north μ (.oddRepair tr i.val)

def receiverWire (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : Label :=
  edgeWire μ p (transitionOf p s b) i

def nextIndex (p : Parity) (i : Fin (terminalCount p - 1)) : Fin (terminalCount p) :=
  ⟨i.val+1,by have h := i.isLt; omega⟩

def rawNext (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : PhysicalMove 3 Label :=
  (rawTerminal μ p s b)[(nextIndex p i).val]'(by
    have h := (nextIndex p i).isLt
    cases p <;> simpa [rawTerminal,evenTerminal,oddTerminal,terminalCount] using h)

/-- An internal terminal receiver forces the source parity and transition.
The same finite source classification handles both terminal geometries. -/
private theorem raw_receiver (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (terminalCount p₀ - 1)) (x : PhysicalMove 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 (receiverDir p₀ i) = some (edgeWire μ₀ p₀ tr₀ i)) :
    ∃ h : p = p₀, x = rawNext μ p₀ s b i ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  cases p₀ <;> fin_cases i
  all_goals
    simp only [rawStorePiece,List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterminal
    · cases p
      · simp [storeX] at hstart
        rcases hstart with rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,terminalCount,startTile,
          bridgeStartTile,northCornerTile,tile2,xm,xp,yp,ym,zp,zm] at hf
      · simp [storeX] at hstart
        rcases hstart with (rfl | rfl) | rfl | rfl
        all_goals simp [receiverDir,edgeWire,terminalCount,startTile,
          startSecondTile,bridgeStartTile,northCornerTile,tile2,xm,xp,yp,ym,zp,zm] at hf
    · obtain ⟨j,_,heq⟩ := List.mem_map.mp hrun
      subst x
      simp [receiverDir,edgeWire,terminalCount,northRunTile,
        tile2,xm,ym,yp,zp] at hf
    · cases p
      · change x ∈ evenTerminal μ .even s b at hterminal
        simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hterminal
        rcases hterminal with rfl | rfl | rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,rawNext,nextIndex,rawTerminal,
          terminalCount,evenTerminal,tile2,xm,xp,yp,ym,zp,zm] at hf ⊢
        all_goals exact hf
      · change x ∈ oddTerminal μ .odd s b at hterminal
        simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hterminal
        rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [receiverDir,edgeWire,rawNext,nextIndex,rawTerminal,
          terminalCount,oddTerminal,tile2,xm,xp,yp,ym,zp,zm] at hf ⊢
        all_goals exact hf

private theorem rawNext_ne_first (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    (rawNext μ p₀ s b i).1 ≠
      pos (storeX p₀) (sourceStoreY (delta s b).1) 2 := by
  cases p₀ <;> fin_cases i <;>
    simp [rawNext,nextIndex,terminalCount,rawTerminal,evenTerminal,oddTerminal,storeX,pos]

private theorem rawNext_patched (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    changedStoreTile μ p₀ s b (rawNext μ p₀ s b i).1
      (rawNext μ p₀ s b i).2 =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).2 := by
  cases p₀ <;> fin_cases i <;>
    simp [rawNext,terminalMove,nextIndex,terminalCount,
      terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,changedStoreTile,
      storeX,pos]

theorem nativeStore_receiver (μ μ₀ : Mode) (p p₀ : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (i : Fin (terminalCount p₀ - 1))
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 (receiverDir p₀ i) =
      some (edgeWire μ₀ p₀ tr₀ i)) :
    p = p₀ ∧ x.2 = (terminalMove μ p₀ s b (nextIndex p₀ i)).2 ∧
      μ = μ₀ ∧ transitionOf p₀ s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hterminal : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hterminal,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
        storeBridge,tile2,xm,zp,ym,yp] at hf
    · have heq : changedStoreTile μ p s b q t (receiverDir p₀ i) =
          t (receiverDir p₀ i) := by
        cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
          changedStoreTile,xm,zp,ym,yp]
      rw [hterminal] at heq
      change changedStoreTile μ p s b
        (pos (storeX p) (sourceStoreY (delta s b).1) 2)
        t (receiverDir p₀ i) = _ at hf
      rw [heq] at hf
      obtain ⟨hp,hqt,_,_⟩ := raw_receiver μ μ₀ p p₀ s b tr₀ i
        (q,t) hraw hf
      subst p
      have hq := congrArg Prod.fst hqt
      rw [hterminal] at hq
      exact False.elim (rawNext_ne_first μ p₀ s b i hq.symm)
  · simp only [hterminal,↓reduceIte,List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t (receiverDir p₀ i) =
        t (receiverDir p₀ i) := by
      cases p₀ <;> fin_cases i <;> simp [receiverDir,terminalCount,
        changedStoreTile,xm,zp,ym,yp]
    change changedStoreTile μ p s b q t (receiverDir p₀ i) = _ at hf
    rw [heq] at hf
    obtain ⟨hp,hqt,hm,htr⟩ := raw_receiver μ μ₀ p p₀ s b tr₀ i
      (q,t) hraw hf
    subst p
    have hq := congrArg Prod.fst hqt
    have ht := congrArg Prod.snd hqt
    change q = (rawNext μ p₀ s b i).1 at hq
    change t = (rawNext μ p₀ s b i).2 at ht
    rw [hq,ht]
    exact ⟨rfl,rawNext_patched μ p₀ s b i,hm,htr⟩

theorem terminalNext_mem (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    ∃ q, (q,(terminalMove μ p₀ s b (nextIndex p₀ i)).2) ∈
      nativeStorePiece μ p₀ s b := by
  let x := rawNext μ p₀ s b i
  have hraw : x ∈ rawStorePiece μ p₀ s b := by
    apply List.mem_append.mpr
    right
    cases p₀ <;> apply List.getElem_mem
  have hne : x.1 ≠ pos (storeX p₀)
      (sourceStoreY (delta s b).1) 2 := rawNext_ne_first μ p₀ s b i
  refine ⟨northShift (sourceStoreY (delta s b).1) x.1,
    List.mem_flatMap.mpr ⟨x,hraw,?_⟩⟩
  simp only [hne,↓reduceIte,List.mem_singleton]
  exact Prod.ext rfl (rawNext_patched μ p₀ s b i).symm

theorem terminal_receiver_fibre (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    delayFamily.fibre (receiverDir p₀ i)
      (some (receiverWire μ p₀ s b i)) =
        {(terminalMove μ p₀ s b (nextIndex p₀ i)).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht
      (receiverDir p₀ i) (receiverWire μ p₀ s b i) (by
        cases p₀ <;> fin_cases i <;> rfl) hf
    obtain ⟨hp,he,hm,htr⟩ := nativeStore_receiver μ' μ p' p₀ s' b'
      (transitionOf p₀ s b) i (q,t) hq (by
        simpa [receiverWire] using hf)
    subst p'
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨q,hq⟩ := terminalNext_mem μ p₀ s b i
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p₀,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · cases p₀ <;> fin_cases i <;>
        simp [receiverWire,edgeWire,receiverDir,terminalMove,nextIndex,
          terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,
          changedStoreTile,tile2,xm,zp,ym,yp,pos,storeX]

/-- The incoming face of a terminal source cell; the first cell receives its
entry patch from the north-run bridge. -/
def previousDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  if i.val = 0 then ym else
  match p with
  | .even => if i.val ≤ 2 then xm else zp
  | .odd => if i.val = 1 then zp else xm

def previousPos (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : Position 3 :=
  if i.val = 0 then (storeBridge μ p s b).1
  else (terminalMove μ p s b ⟨i.val-1,by have h := i.isLt; omega⟩).1

private theorem output_opposite (p₀ : Parity) (i : Fin (terminalCount p₀ - 1)) :
    (outputDir p₀ i).opposite = receiverDir p₀ i := by
  cases p₀ <;> fin_cases i <;> decide

private theorem terminal_output (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).2 (outputDir p₀ i) =
        some (receiverWire μ p₀ s b i) := by
  cases p₀ <;> fin_cases i <;>
    simp [terminalMove,terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,
      patchMove,outputDir,receiverDir,receiverWire,edgeWire,changedStoreTile,
      tile2,xp,xm,zm,zp,ym,yp,pos,storeX] <;> decide

private theorem terminal_neighbor_next (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    nbr (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).1 (outputDir p₀ i) =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).1 := by
  cases p₀ <;> fin_cases i <;> ext k <;> fin_cases k <;>
    simp [terminalMove,nextIndex,terminalCount,terminalMoves,
      evenTerminal,oddTerminal,patchMove,northShift,outputDir,receiverDir,nbr,pos,
      Position.translate,Direction.step,Pi.single_apply,
      AxisSign.coefficient,Fin.ext_iff,zm,xp] <;> omega

private theorem terminal_neighbor_prev (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) :
    nbr (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).1 (previousDir p₀ i) = previousPos μ p₀ s b i := by
  cases p₀ <;> fin_cases i <;> ext k <;> fin_cases k <;>
    simp [terminalMove,previousPos,previousDir,terminalCount,
      terminalMoves,rawTerminal,evenTerminal,oddTerminal,patchMove,northShift,nbr,pos,
      storeBridge,storeX,Position.translate,Direction.step,Pi.single_apply,
      AxisSign.coefficient,Fin.ext_iff,ym,zp,xm] <;> omega

private theorem terminal_other_empty (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1)) (d : Direction 3)
    (hout : d ≠ outputDir p₀ i) (hprev : d ≠ previousDir p₀ i) :
    (terminalMove μ p₀ s b ⟨i.val, by
      have h := i.isLt
      omega⟩).2 d = none := by
  cases p₀ <;> fin_cases i <;>
    simp [terminalMove,terminalCount,terminalMoves,rawTerminal,evenTerminal,oddTerminal,
      patchMove,outputDir,receiverDir,previousDir,changedStoreTile,
      tile2,xp,xm,zm,zp,ym,yp,pos,storeX] at hout hprev ⊢
  all_goals split_ifs <;> simp_all <;> omega

theorem terminal_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p₀ - 1))
    (occupied : Finset (Position 3))
    (hprev : previousPos μ p₀ s b i ∈ occupied)
    (hvacant : (terminalMove μ p₀ s b (nextIndex p₀ i)).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨terminalMove μ p₀ s b ⟨i.val, by
          have h := i.isLt
          omega⟩,
        outputDir p₀ i, terminalMove μ p₀ s b (nextIndex p₀ i)⟩ := by
  refine ⟨terminal_neighbor_next μ p₀ s b i,hvacant,?_,?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (terminalMove μ p₀ s b ⟨i.val, by
        have h := i.isLt
        omega⟩).2 (outputDir p₀ i) =
        {(terminalMove μ p₀ s b (nextIndex p₀ i)).2}
    simp only [indexedIncoming,terminal_output,hpositive,↓reduceIte,
      output_opposite]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (receiverDir p₀ i,some (receiverWire μ p₀ s b i)) t]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,terminal_receiver_fibre]
  · intro d hne
    by_cases hp : d = previousDir p₀ i
    · left
      subst d
      rw [terminal_neighbor_prev]
      exact hprev
    · right
      have hnone := terminal_other_empty μ p₀ s b i d hne hp
      simp [indexedIncoming,hnone]


/-- The source cut before the parity-selected terminal placements. -/
def TerminalCut (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  (storeBridge μ p₀ s b).1 ∈ B ∧
    ∀ j : Fin (terminalCount p₀), (terminalMove μ p₀ s b j).1 ∉ B

theorem terminal_positions_injective (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool) :
    Function.Injective (fun j : Fin (terminalCount p₀) =>
      (terminalMove μ p₀ s b j).1) := by
  intro i j h
  cases p₀ <;> fin_cases i <;> fin_cases j <;>
    simp [terminalMove,terminalCount,terminalMoves,evenTerminal,oddTerminal,
      patchMove,northShift,storeX,pos] at h ⊢ <;> omega

private def terminalNat (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (k : Nat) : PhysicalMove 3 Label :=
  terminalMove μ p₀ s b
    ⟨k % terminalCount p₀, Nat.mod_lt _ (by cases p₀ <;> decide : 0 < terminalCount p₀)⟩

private theorem terminalNat_eq (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (k : Nat) (hk : k < terminalCount p₀) :
    terminalNat μ p₀ s b k = terminalMove μ p₀ s b ⟨k,hk⟩ := by
  simp [terminalNat,Nat.mod_eq_of_lt hk]

private def terminalOccupied (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (k : Nat) : Finset (Position 3) :=
  Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B (terminalNat μ p₀ s b) k

private theorem terminalOccupied_succ (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (k : Nat) :
    terminalOccupied μ p₀ s b B (k+1) =
      insert (terminalNat μ p₀ s b k).1 (terminalOccupied μ p₀ s b B k) := by
  exact Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied_succ B (terminalNat μ p₀ s b) k

private theorem terminal_previous_occupied (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) (B : Finset (Position 3))
    (hcut : TerminalCut μ p₀ s b B)
    (i : Fin (terminalCount p₀ - 1)) :
    previousPos μ p₀ s b i ∈ terminalOccupied μ p₀ s b B i.val := by
  by_cases hzero : i.val = 0
  · have hpos : previousPos μ p₀ s b i = (storeBridge μ p₀ s b).1 := by
      cases p₀ <;> fin_cases i <;> simp_all [previousPos,terminalCount]
    rw [hpos]
    exact Finset.mem_union_left _ hcut.1
  · have hpos : previousPos μ p₀ s b i = (terminalNat μ p₀ s b (i.val-1)).1 := by
      cases p₀ <;> fin_cases i <;> simp_all [previousPos,terminalNat,terminalCount]
    rw [hpos]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i.val-1,by simp; omega,rfl⟩

private theorem terminal_next_vacant (μ : Mode) (p₀ : Parity) (s : DState)
    (b : Bool) (B : Finset (Position 3))
    (hcut : TerminalCut μ p₀ s b B)
    (i : Fin (terminalCount p₀ - 1)) :
    (terminalMove μ p₀ s b (nextIndex p₀ i)).1 ∉
      terminalOccupied μ p₀ s b B i.val := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hB | hprior
  · exact hcut.2 (nextIndex p₀ i) hB
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
    have hj' : j < terminalCount p₀ := by
      have hi := i.isLt
      simp only [Finset.mem_range] at hj
      omega
    have he' := terminal_positions_injective μ p₀ s b
      (show (terminalMove μ p₀ s b ⟨j,hj'⟩).1 =
        (terminalMove μ p₀ s b (nextIndex p₀ i)).1 by
        simpa [terminalNat_eq μ p₀ s b j hj'] using he)
    have hidx := congrArg Fin.val he'
    simp [nextIndex] at hidx
    have hjlt : j < i.val := Finset.mem_range.mp hj
    omega

private theorem terminal_range_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (hcut : TerminalCut μ p₀ s b B)
    (n k : Nat) (hbound : k+n ≤ terminalCount p₀) :
    RouteOK S (canonicalIndex S.tileSet)
      (terminalOccupied μ p₀ s b B k)
      ((List.range' k n).map (terminalNat μ p₀ s b)) := by
  apply Tile.Construction.Passes.Delay.IndexedRoute.indexed_range_route
    S (canonicalIndex S.tileSet) (terminalNat μ p₀ s b)
    (terminalOccupied μ p₀ s b B) (terminalCount p₀)
    (terminalOccupied_succ μ p₀ s b B) ?_ n k hbound
  intro k hk
  let i : Fin (terminalCount p₀ - 1) := ⟨k,by omega⟩
  refine ⟨outputDir p₀ i,?_⟩
  have h := terminal_step S hstock hpositive μ p₀ s b i
    (terminalOccupied μ p₀ s b B k)
    (terminal_previous_occupied μ p₀ s b B hcut i)
    (terminal_next_vacant μ p₀ s b B hcut i)
  simpa only [i,terminalNat_eq μ p₀ s b k (by omega),
    terminalNat_eq μ p₀ s b (k+1) (by omega),nextIndex] using h

theorem terminalMoves_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (hcut : TerminalCut μ p₀ s b B) :
    RouteOK S (canonicalIndex S.tileSet) B
      (terminalMoves μ p₀ s b) := by
  have h := terminal_range_route S hstock hpositive μ p₀ s b B hcut
    (terminalCount p₀) 0 (by omega)
  have heq : (List.range' 0 (terminalCount p₀)).map (terminalNat μ p₀ s b) =
      terminalMoves μ p₀ s b := by
    apply List.ext_getElem
    · cases p₀ <;> simp [terminalCount,terminalMoves,evenTerminal,oddTerminal]
    · intro i h₁ h₂
      have hi : i < terminalCount p₀ := by
        simpa [terminalMoves_length] using h₂
      simpa [List.getElem_range',terminalNat_eq μ p₀ s b i hi,
        terminalMove] using
        (show terminalNat μ p₀ s b i = terminalMove μ p₀ s b ⟨i,hi⟩
          from terminalNat_eq μ p₀ s b i hi)
  simpa [heq,terminalOccupied,Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied] using h

#print axioms terminal_receiver_fibre
#print axioms terminal_step
#print axioms terminalMoves_route
end Tile.Construction.Passes.Delay.TerminalIndexed
