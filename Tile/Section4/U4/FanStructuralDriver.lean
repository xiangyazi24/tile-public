/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReceivers
public import Tile.Section4.Round3.PassDriver
public import Tile.Section4.U4.FanStructuralCore
public import Tile.Section4.Round3.R5SelectSiteIndex

@[expose] public section


/-! The native FAN station driver, using source semantic control states and
physical rows. Route, separation and forcing obligations are proved in the
consumer layer; this module supplies their actual driver data. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralDriver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.Round3.PassDriver

def resetHeadTile (p : Parity) : PhysicalTile 3 Label :=
  roleTile p (.tail ⟨0, by decide⟩)

def readGuard (b : Bool) : Position 3 :=
  if b then pos 2 0 0 else pos 2 2 0

def fanDriver (p : Parity) : Driver 3 Label where
  State := FanStructuralCore.State
  step := nextState
  shift := pos (-32) 0 0
  template := stationPiece p
  first := fun s _ => (pos (-1) 1 1, readerTile p s false .lu)
  exit := fun s b final =>
    if final then (pos 31 2 0, resetHeadTile p)
    else (pos 31 1 1, readerTile p (nextState s b) false .lu)
  carried := fun s b final =>
    {readGuard b} ∪
      (if final then {pos 31 1 1}
       else if nextState s b = .done then {pos 31 2 0} else ∅)
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => decide (nextState s b = .done)

theorem template_head (p : Parity) (s : FanStructuralCore.State) (b : Bool) :
    ((fanDriver p).template s b).head? = some ((fanDriver p).first s b) := by
  rfl

theorem template_stock (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ (fanDriver p).template s b) :
    a.2 ∈ FanStructuralCanonicalInventory.canonicalFanFamily.stock :=
  FanStructuralCanonicalInventory.stationPiece_mem p s b a ha

theorem exit_nonfinal (p : Parity) (s : FanStructuralCore.State) (b b' : Bool) :
    (fanDriver p).first ((fanDriver p).step s b) b' =
      translateMove (fanDriver p).shift ((fanDriver p).exit s b false) := by
  apply Prod.ext
  · funext axis
    fin_cases axis <;> simp [fanDriver, translateMove, Position.translate, pos]
  · rfl

/-- The last source fork supplies the parent blocker of the next station.
Its position translates by one pitch to the driver's incoming parent cell. -/
theorem parent_produced (p : Parity) (s : FanStructuralCore.State)
    (b b' final : Bool) (q : Position 3)
    (hq : q ∈ (fanDriver p).parent ((fanDriver p).step s b) b' final) :
    ∃ a ∈ (fanDriver p).template s b,
      q = Position.translate (fanDriver p).shift a.1 := by
  simp only [fanDriver, Finset.mem_singleton] at hq
  subst q
  refine ⟨(pos 31 1 0, forkTile p s b), ?_, ?_⟩
  · simp [fanDriver, stationPiece]
  · funext axis
    fin_cases axis <;> simp [fanDriver, Position.translate, pos]

/-! ## Source geometry consumed by the pass driver -/

/-- The eight fixed reader roles satisfy the station boundary clauses. -/
theorem reader_geometry (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ readerPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

private theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := FanStructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (p : Parity) (next : FanStructuralCore.State)
    (q : PhysicalMove 3 Label) (hq : q ∈ guidePiece p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

private theorem excursionPoint_x_bounds :
    ∀ (w : Output) (i : Fin (excursionPoints w).length),
      2 ≤ (excursionPoint w i).1 ∧ (excursionPoint w i).1 ≤ 4 := by
  decide

theorem excursion_x_bounds (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ excursionPiece p s b) :
    2 ≤ q.1 0 ∧ q.1 0 ≤ 4 := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact excursionPoint_x_bounds (output s b) i

theorem rawStore_x_bounds (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

private theorem rawStore_low_face (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

private theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (output s b).1 := by
    cases (output s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

private theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

theorem nativeReturnPath_x_bounds (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPath p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (output s b).1 i
  by_cases hc : crossesDown p (output s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPiece p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a
      simp [pos]

theorem nativeStation_geometry (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStationPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hpre' | hexcursion
    · rcases List.mem_append.mp hpre' with hreader | hstore
      · exact reader_geometry p s b q hreader
      · have hx := nativeStore_x_bounds p s b q hstore
        refine ⟨hx.1, by omega, ?_, ?_⟩
        · intro hlow
          exact nativeStore_low_face p s b q hstore hlow
        · intro hhigh
          omega
    · have hx := excursion_x_bounds p s b q hexcursion
      refine ⟨by omega, by omega, by omega, by omega⟩
  · have hx := nativeReturn_x_bounds p s b q hreturn
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem template_geometry (p : Parity) (s : FanStructuralCore.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ (fanDriver p).template s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry p s b q hnative
    · exact guide_geometry p (nextState s b) q hguide
  · simp at hfork
    subst q
    simp [pos]

/-- The source station slab gives all cross-station separation obligations. -/
def fanExtent (p : Parity) : (fanDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [fanDriver, pos]
  extent := fun s b q hq => ⟨(template_geometry p s b q hq).1,
    (template_geometry p s b q hq).2.1⟩
  lo_face := fun s b q hq h => (template_geometry p s b q hq).2.2.1 h
  hi_face := fun s b q hq h => (template_geometry p s b q hq).2.2.2 h
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [fanDriver, pos, Position.translate_apply]
    · simp [fanDriver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    simp [fanDriver, pos]
  exit_lo := by
    intro s b _ h
    exfalso
    simp [fanDriver, pos] at h

theorem separated (p : Parity) :
    ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ (fanDriver p).template s b,
      ∀ q' ∈ (fanDriver p).template s' b',
        Position.translate ((fanDriver p).origin j) q.1 ≠ q'.1 :=
  (fanExtent p).separated

theorem exit_separated (p : Parity) :
    ∀ j, 1 ≤ j → ∀ s b s' b', (fanDriver p).live s' b' = true →
      ∀ q ∈ (fanDriver p).template s b,
        Position.translate ((fanDriver p).origin j) q.1 ≠
          ((fanDriver p).exit s' b' true).1 :=
  (fanExtent p).exit_separated

#print axioms parent_produced
#print axioms separated
#print axioms exit_separated

#print axioms template_head
#print axioms template_stock
#print axioms exit_nonfinal

end Tile.Section4.U4.FanStructuralDriver

/-! The source-native FAN machine copies a carried word to its three bays,
changing only the two chain dictionary digits. This is the word effect
needed by the semantic driver consumer; no generated FAN transition or
station table is imported. Symbol proofs reduce the six source bit steps. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralWord

open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Round3.PassDriverSelect (encF)
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_nil bits_cons bits_append)
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine

def fanInit : State := .header

/-! ## The FAN machine on bit rows -/

/-- **FAN on a row**: the triples written (bays `0`, `1`, `3`) and the state
left after reading `w` from `s`. -/
def fanRun : State → List Bool → List (Bool × Bool × Bool) × State
  | s, [] => ([], s)
  | s, b :: w => (output s b :: (fanRun (nextState s b) w).1, (fanRun (nextState s b) w).2)

theorem fanRun_append (s : State) (u v : List Bool) :
    fanRun s (u ++ v) =
      ((fanRun s u).1 ++ (fanRun (fanRun s u).2 v).1, (fanRun (fanRun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp [fanRun, ih]

/-- A bit copied to the three bays. -/
def cp (b : Bool) : Bool × Bool × Bool := (b, b, b)

/-- The bit of bay index `k` (bays `0`, `1`, `3`) in a written triple. -/
def bayBit (k : Fin 3) (x : Bool × Bool × Bool) : Bool :=
  if k.val = 0 then x.1 else if k.val = 1 then x.2.1 else x.2.2

theorem bayBit_cp (k : Fin 3) (b : Bool) : bayBit k (cp b) = b := by
  unfold bayBit cp; split_ifs <;> rfl

/-- **The `D` digits of chain `0`, `1`, `3`** (bay index `k = 0, 1, 2`). -/
def chainDigits (k : Fin 3) : Bool × Bool :=
  if k.val = 0 then (false, false) else if k.val = 1 then (false, true) else (true, true)

/-- The chain of bay index `k`. -/
def chainId (k : Fin 3) : ℕ := if k.val = 0 then 0 else if k.val = 1 then 1 else 3

theorem digVal_chainDigits (k : Fin 3) : digVal (chainDigits k) = chainId k := by
  fin_cases k <;> rfl

/-! ## One symbol, then a word body -/

/-- The body state `(sym, 0, 1)`: at a symbol boundary, no `E` prefix pending. -/
def bodyState : State := .symbol 0 true

/-- **Every symbol but `E` is copied**, returning to the body state. -/
theorem block_copy (x : Sym) (hx : x ≠ Sym.E) :
    fanRun bodyState (encF x) = ((encF x).map cp, bodyState) := by
  cases x with
  | E => exact absurd rfl hx
  | D a => cases a <;> rfl
  | cnt b a => cases b <;> cases a <;> rfl
  | S a => cases a <;> rfl
  | B a b => cases a <;> cases b <;> rfl
  | SEG a => cases a <;> rfl
  | flag m e t => cases m <;> cases e <;> cases t <;> rfl
  | P a => cases a <;> rfl

/-- **`E` is copied and ends the scan** (the semantic done state). -/
theorem block_E : fanRun bodyState (encF Sym.E) = ((encF Sym.E).map cp, .done) := by
  rfl

theorem run_copy : ∀ l : List Sym, Sym.E ∉ l → fanRun bodyState (bits l) = ((bits l).map cp, bodyState)
  | [], _ => rfl
  | x :: l, h => by
      have hx : x ≠ Sym.E := by rintro rfl; exact h (by simp)
      have hl : Sym.E ∉ l := fun hl => h (by simp [hl])
      rw [bits_cons, fanRun_append, block_copy x hx]
      simp only [run_copy l hl, List.map_append]

theorem run_tail (l : List Sym) (h : Sym.E ∉ l) :
    fanRun bodyState (bits (l ++ [Sym.E])) = ((bits (l ++ [Sym.E])).map cp, .done) := by
  rw [bits_append, fanRun_append, run_copy l h]
  simp only [bits_cons, bits_nil, List.append_nil, block_E, List.map_append]

/-- **The header and the two `D` symbols**: from `hdr`, reading `1 · D x · D y`
ends in the body state. -/
theorem head_state : ∀ x y : Bool,
    (fanRun fanInit (true :: (encF (Sym.D x) ++ encF (Sym.D y)))).2 = bodyState := by
  intro x y
  cases x <;> cases y <;> rfl

/-- **The header and the two `D` symbols, per bay**: bay `k` receives
`1 · D d₀ · D d₁` with `(d₀, d₁) = chainDigits k`, whatever the input digits. -/
theorem head_bays : ∀ (x y : Bool) (k : Fin 3),
    (fanRun fanInit (true :: (encF (Sym.D x) ++ encF (Sym.D y)))).1.map (bayBit k) =
      true :: (encF (Sym.D (chainDigits k).1) ++ encF (Sym.D (chainDigits k).2)) := by
  intro x y k
  fin_cases k <;> cases x <;> cases y <;> rfl

/-! ## The carried word -/

/-- The part of a rendered word between the two `D` symbols and the final `E`. -/
def midOf (c : Content) (mk : Marks) : List Sym :=
  cbSyms mk.sstar 0 c.cb ++ [Sym.S false] ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false]))

theorem render_split (c : Content) (mk : Marks) :
    render c mk = Sym.D c.dig.1 :: Sym.D c.dig.2 :: (midOf c mk ++ [Sym.E]) := by
  simp [render, preSyms, postSyms, midOf]

theorem recsFrom_dig (c : Content) (mk : Marks) (d : Bool × Bool) (k : ℕ) :
    ∀ r, recsFrom { c with dig := d } mk r k = recsFrom c mk r k := by
  induction k with
  | zero => intro r; simp [recsFrom]
  | succ k ih => intro r; simp [recsFrom, recSyms, segsOf, segSyms, ih]

theorem midOf_dig (c : Content) (mk : Marks) (d : Bool × Bool) :
    midOf { c with dig := d } mk = midOf c mk := by
  simp only [midOf, recsFrom_dig]

theorem cbSyms_noE (ss : Option ℕ) (cb : List (List (Bool × Bool))) :
    ∀ i, Sym.E ∉ cbSyms ss i cb := by
  induction cb with
  | nil => intro i; simp [cbSyms]
  | cons c cs ih => intro i; simp [cbSyms, ih]

theorem flagSyms_noE (L : Bool) (em t : Option ℕ) (ms : List Mark) :
    ∀ i, Sym.E ∉ flagSyms L em t i ms := by
  induction ms with
  | nil => intro i; simp [flagSyms]
  | cons m ms ih => intro i; simp [flagSyms, ih]

theorem recsFrom_noE (c : Content) (mk : Marks) (k : ℕ) : ∀ r, Sym.E ∉ recsFrom c mk r k := by
  induction k with
  | zero => intro r; simp [recsFrom]
  | succ k ih => intro r; simp [recsFrom, recSyms, segsOf, segSyms, flagSyms_noE, ih]

theorem midOf_noE (c : Content) (mk : Marks) : Sym.E ∉ midOf c mk := by
  simp [midOf, cbSyms_noE, recsFrom_noE]

theorem row_split (c : Content) (mk : Marks) :
    true :: bits (render c mk) =
      true :: (encF (Sym.D c.dig.1) ++ encF (Sym.D c.dig.2)) ++ bits (midOf c mk ++ [Sym.E]) := by
  rw [render_split, bits_cons, bits_cons]
  simp

/-- **The word effect of FAN.**  On the row `1 · bits (render c mk)` of any
carried word, FAN ends in the semantic done state (so the row's last station is live and
the release runs), and the row written to bay index `k` (chain
`chainId k = 0, 1, 3`) is `1 · bits (render { c with dig := chainDigits k } mk)`:
the same content and marks, with the `D` digits of that chain. -/
theorem fan_word (c : Content) (mk : Marks) :
    (fanRun fanInit (true :: bits (render c mk))).2 = .done ∧
      ∀ k : Fin 3, (fanRun fanInit (true :: bits (render c mk))).1.map (bayBit k) =
        true :: bits (render { c with dig := chainDigits k } mk) := by
  have ht := run_tail (midOf c mk) (midOf_noE c mk)
  rw [row_split, fanRun_append, head_state]
  refine ⟨by simp only [ht], fun k => ?_⟩
  rw [row_split]
  have hid : (bayBit k ∘ cp) = id := funext (bayBit_cp k)
  simp only [ht, List.map_append, head_bays, List.map_map, hid, List.map_id, midOf_dig]

#check @fan_word
#print axioms fan_word
#print axioms digVal_chainDigits

end Tile.Section4.U4.FanStructuralWord
