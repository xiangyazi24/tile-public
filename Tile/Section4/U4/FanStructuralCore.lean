/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory
public import Tile.Checker.TreeStock
public import Mathlib.Tactic

@[expose] public section


/-!
Source-native FAN connector core for the frozen `gen_round5_fan_lean.py`
recipe. The generator prefixes native FAN labels with `FAN0`, preserves the
two OUT launch labels under the `BF0` interface, then adds two BF0 launcher
tiles. It sets the bay heights to `0,-21,-42` before importing `fan.py`.

This module covers the repeated thirty-tile west corridor, three fork/gate
connectors, and two BF0 launcher tile types. Station, guide, excursion,
lower, prefix and head families remain to be constructed in this same typed
alphabet before it can replace the generated FAN stock.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralCore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

abbrev Parity := Bool
abbrev Bay := Fin 3

/-- The source `fan_machine` control states. The generated `FAN0.i` names
are a derived rank, not the primary control type. -/
inductive State where
  | data (seen : Bool) (phase : Fin 6)
  | dead
  | done
  | header
  | symbol (phase : Fin 6) (equalSoFar : Bool)
  deriving DecidableEq, Fintype

def stateRank : State → Fin 27
  | .data false phase => ⟨phase.val, by omega⟩
  | .data true phase => ⟨6 + phase.val, by omega⟩
  | .dead => 12
  | .done => 13
  | .header => 14
  | .symbol phase false => ⟨15 + 2 * phase.val, by omega⟩
  | .symbol phase true => ⟨16 + 2 * phase.val, by omega⟩

def stateName (s : State) : String := "FAN0." ++ toString (stateRank s).val

def stateSourceName (p : Parity) (s : State) : String :=
  (if p then "o" else "e") ++ ":k" ++ stateName s

def bitSpell (b : Bool) : String := if b then "1" else "0"

/-- The source transition tuple carried only by labels that spell the whole
transition. Reader labels such as `lo` and `ln` use their smaller keys. -/
structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

inductive StoreEdge where
  | saSa2
  | saSb
  | sbSc
  deriving DecidableEq

/-- Exact key grammar of `row.cell` after north17's base relabel and R1's
private relabel. `lo` uses the state at that face: current at a LU, successor
at the preceding return end. No tile role or occurrence is part of a key. -/
inductive NorthPort where
  | lo (parity : Parity) (state : State) (level : Nat)
  | ln (parity : Parity) (state : State) (edge : Fin 2)
  | bi (parity : Parity) (state : State)
  | cp (parity : Parity) (state : State)
  | branch (parity : Parity) (state : State) (bit : Bool)
  | q (parity : Parity) (state : State) (bit : Bool)
  | d (parity : Parity) (state : State) (bit : Bool)
  | sa (parity : Parity) (state : State) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ExcursionPort where
  | entrance
  | edge (i : Nat)
  | exit
  deriving DecidableEq

inductive ResetKey where
  | live
  | dormant (state : State)
  deriving DecidableEq

/-- The source west chain has one entrance, 29 internal edges and one exit.
The same connectors are reused at every translated station. -/
inductive WestPort where
  | entrance
  | edge (i : Fin 29)
  | arrive
  deriving DecidableEq

/-- Local ports of `release_route`. Edge numbers are local to one tail,
lower phase, or head; translated station occurrences reuse the same port. -/
inductive RoutePort where
  | tailEdge (i : Nat)
  | tailFork
  | lowerStart (first : Bool)
  | upperStart
  | lowerEdge (first : Bool) (i : Nat)
  | headEdge (i : Nat)
  deriving DecidableEq

/-- A label records its source identity, not the occurrence of a tile. The
`bfLaunch` label has no bay tag: all three FAN gates expose the same OUT
launcher type at their translated bay positions. -/
inductive Label where
  | north (port : NorthPort)
  | guide (p : Parity) (next : State) (port : GuidePort)
  | excursion (p : Parity) (state : State) (bit : Bool) (port : ExcursionPort)
  | resetStart (p : Parity) (key : ResetKey)
  | west (p : Parity) (port : WestPort)
  | route (p : Parity) (port : RoutePort)
  | gateWire (p : Parity) (bay : Bay)
  | bfLaunch (receiverParity : Parity)
  | bfReaderStart (receiverParity : Parity)
  deriving DecidableEq

/-- Exact source pre-prefix spelling of the west connector. `pfx` inserts
`FAN0:` after `c43-r1-`, then `fan.release_route` has already appended
`#FAN0.OUT` to all west faces. -/
def paritySpell (p : Parity) : String := if p then "o" else "e"

/-- Exact source spelling for the eight reader roles' north glues. These
labels are `row.lab` inside `north17[base,...]`, then R1 private relabel,
then the frozen FAN0 prefix. Other north labels get their own producer. -/
def northReaderSpell : NorthPort → Option String
  | .lo p s n => some <| "lo[" ++ paritySpell p ++ "," ++ stateSourceName p s ++
      "," ++ toString n ++ "]"
  | .ln p s n => some <| "ln[" ++ paritySpell p ++ "," ++ stateSourceName p s ++
      "," ++ toString n.val ++ "]"
  | .bi p s => some <| "bi[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .cp p s => some <| "cp[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .branch p s b => some <| "branch[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => some <| "q[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => some <| "d[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => some <| "sa[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | _ => none

def northReaderPhysicalSpell (g : NorthPort) : Option String :=
  (northReaderSpell g).map fun raw =>
    "c43-r1-FAN0:north[north17[base," ++ raw ++ "]]"

/-- Source bay names are `0,1,3`, while `Bay` has three indices. -/
def bayName (k : Bay) : Nat :=
  if k.val = 0 then 0 else if k.val = 1 then 1 else 3

def gateWireSpell (p : Parity) (k : Bay) : String :=
  "c43-r1-FAN0:fan-gate[" ++ paritySpell p ++ "," ++
    toString (bayName k) ++ "]#FAN0.OUT"

def westPortSpell (p : Parity) : WestPort → String
  | .entrance => "c43-r1-FAN0:reset-west-in[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .edge i => "c43-r1-FAN0:edge[west," ++ paritySpell p ++ "," ++
      toString i.val ++ "]#FAN0.OUT"
  | .arrive => "c43-r1-FAN0:reset-arrive[" ++ paritySpell p ++ "]#FAN0.OUT"

def westIncoming (i : Fin 30) : WestPort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def westOutgoing (i : Fin 30) : WestPort :=
  if h : i.val + 1 < 30 then .edge ⟨i.val, by omega⟩ else .arrive

/-- The source `west_chain` tile `i`, from east to west. Only its `xp` and
`xm` faces are nonblank. -/
def westTile (p : Parity) (i : Fin 30) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.west p (westIncoming i))
  else if e = xm then some (.west p (westOutgoing i))
  else none

def westFamily : Family Label where
  Index := Parity × Fin 30
  gen := fun x => westTile x.1 x.2

/-- The actual source route piece; station occurrence changes only its
translation, not any face label. The lower path ends at x=30 and the middle
fork is at x=-1, outside this thirty-tile piece. -/
def westPiece (p : Parity) : List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 30).map fun i => (pos (29 - (i.val : Int)) 8 5, westTile p i)

theorem west_edge (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile p i xm = westTile p ⟨i.val + 1, hi⟩ xp := by
  simp [westTile, westIncoming, westOutgoing, hi, xp, xm]

theorem west_receiver (p : Parity) (i : Fin 30) :
    westTile p i ∈ westFamily.fibre xp (some (.west p (westIncoming i))) := by
  refine (Family.mem_fibre (F := westFamily) (e := xp)
    (p := some (.west p (westIncoming i)))).2 ?_
  constructor
  · have h := Family.gen_mem_stock westFamily (p, i)
    simpa [westFamily] using h
  · simp [westTile]

theorem west_next_receiver (p : Parity) (i : Fin 30)
    (hi : i.val + 1 < 30) :
    westTile p ⟨i.val + 1, hi⟩ ∈
      westFamily.fibre xp (westTile p i xm) := by
  rw [west_edge p i hi]
  exact west_receiver p ⟨i.val + 1, hi⟩

/-- Frozen bay offsets from the generator's `geom.Z` override. -/
def bayZ (k : Bay) : Int :=
  if k.val = 0 then 0 else if k.val = 1 then -21 else -42

/-- A FAN gate receives from its same-bay fork and emits the shared BF0
launch for the opposite generation parity. -/
def gateTile (p : Parity) (k : Bay) : PhysicalTile 3 Label := fun e =>
  if e = zm then some (.gateWire p k)
  else if e = zp then some (.bfLaunch (!p))
  else none

def gateFamily : Family Label where
  Index := Parity × Bay
  gen := fun x => gateTile x.1 x.2

/-- The two BF0 launcher tile types explicitly added after the FAN stock
relabel, one for each receiver parity. Their source `R1_LU` has only these
two nonblank faces, independently of its read bit. -/
def bfLauncherTile (q : Parity) : PhysicalTile 3 Label := fun e =>
  if e = zm then some (.bfLaunch q)
  else if e = xp then some (.bfReaderStart q)
  else none

def bfLauncherFamily : Family Label where
  Index := Parity
  gen := bfLauncherTile

theorem gate_launcher_bond (p : Parity) (k : Bay) :
    gateTile p k zp = bfLauncherTile (!p) zm := by
  simp [gateTile, bfLauncherTile, zp, zm]

theorem gate_bond_has_launcher_receiver (p : Parity) (k : Bay) :
    bfLauncherTile (!p) ∈ bfLauncherFamily.fibre zm (gateTile p k zp) := by
  rw [gate_launcher_bond]
  refine (Family.mem_fibre (F := bfLauncherFamily) (e := zm)
    (p := bfLauncherTile (!p) zm)).2 ?_
  constructor
  · have h := Family.gen_mem_stock bfLauncherFamily (!p)
    simpa [bfLauncherFamily] using h
  · rfl

end Tile.Section4.U4.FanStructuralCore

#check @Tile.Section4.U4.FanStructuralCore.west_edge
#check @Tile.Section4.U4.FanStructuralCore.west_receiver
#check @Tile.Section4.U4.FanStructuralCore.west_next_receiver
#check @Tile.Section4.U4.FanStructuralCore.gate_launcher_bond
#check @Tile.Section4.U4.FanStructuralCore.gate_bond_has_launcher_receiver
#print axioms Tile.Section4.U4.FanStructuralCore.west_edge
#print axioms Tile.Section4.U4.FanStructuralCore.west_receiver
#print axioms Tile.Section4.U4.FanStructuralCore.west_next_receiver
#print axioms Tile.Section4.U4.FanStructuralCore.gate_launcher_bond
#print axioms Tile.Section4.U4.FanStructuralCore.gate_bond_has_launcher_receiver

/-!
The source `fan_machine` transition rule, with the three output bits ordered
for bays 0, 1, 3. The first bit is the native station's written bit; the
other two feed the two extra bay stores. The rule is parameterized by the
semantic control state, not by generated `FAN0.i` row numbers.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralMachine

open Tile.Section4.U4.FanStructuralCore

abbrev Output := Bool × Bool × Bool

def copyOutput (b : Bool) : Output := (b, b, b)

/-- `D_HEAD = (0,1,0,1)` in the source; phases beyond three are control
phases and do not use this predicate. -/
def headerDigit (phase : Fin 6) : Bool := decide (phase.val % 2 = 1)

/-- `E_SYM = (0,0,1,0,0,0)` in the source. -/
def symbolDigit (phase : Fin 6) : Bool := decide (phase.val = 2)

def nextPhase (phase : Fin 6) (h : phase.val < 5) : Fin 6 :=
  ⟨phase.val + 1, by omega⟩

/-- Exact word-level FAN transition. `data` stores the first dictionary bit;
its phase four emits `(0,seen,1)`. `symbol` tests the six-bit equality word.
`header`, `done`, and `dead` preserve the read bit in all three bays. -/
def step : State → Bool → Output × State
  | .header, true => (copyOutput true, .data false 0)
  | .header, false => (copyOutput false, .dead)
  | .data seen phase, bit =>
      if h : phase.val < 4 then
        (copyOutput bit,
          if bit = headerDigit phase then
            .data seen (nextPhase phase (by omega)) else .dead)
      else if h4 : phase.val = 4 then
        ((false, seen, true), .data seen (nextPhase phase (by omega)))
      else
        (copyOutput bit,
          if bit = false then
            if seen then .symbol 0 true else .data true 0
          else .dead)
  | .symbol phase equalSoFar, bit =>
      let equalNow := equalSoFar && (bit == symbolDigit phase)
      if h : phase.val < 5 then
        (copyOutput bit, .symbol (nextPhase phase h) equalNow)
      else
        (copyOutput bit, if equalNow then .done else .symbol 0 true)
  | .done, bit => (copyOutput bit, .dead)
  | .dead, bit => (copyOutput bit, .dead)

def output (s : State) (bit : Bool) : Output := (step s bit).1
def nextState (s : State) (bit : Bool) : State := (step s bit).2

def transition (p : Parity) (s : State) (bit : Bool) : Transition where
  parity := p
  current := s
  readBit := bit
  writtenBit := (output s bit).1
  next := nextState s bit

end Tile.Section4.U4.FanStructuralMachine

/-!
The source FAN machine has 27 semantic states. This module relates those
states to the `FAN0.i` rank used by physical labels. The inverse is arithmetic
on the source control fields; it does not enumerate a generated state table.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralStateCode

open Tile.Section4.U4.FanStructuralCore

/-- Decode a source FAN rank: six unseen data phases, six seen data phases,
three terminal/header states, then six symbol phases with their equality bit. -/
def stateOfRank (k : Fin 27) : State :=
  if h₀ : k.val < 6 then
    .data false ⟨k.val, h₀⟩
  else if h₁ : k.val < 12 then
    .data true ⟨k.val - 6, by omega⟩
  else if k.val = 12 then .dead
  else if k.val = 13 then .done
  else if k.val = 14 then .header
  else
    .symbol ⟨(k.val - 15) / 2, by omega⟩
      (decide ((k.val - 15) % 2 = 1))

/-- Decoding the rank of a semantic FAN state recovers that state. This is
the semantic side of the physical `FAN0.i` label correspondence. -/
theorem stateOfRank_stateRank (s : State) : stateOfRank (stateRank s) = s := by
  cases s with
  | data seen phase =>
      cases seen <;> simp [stateOfRank, stateRank] <;> omega
  | dead => simp [stateOfRank, stateRank]
  | done => simp [stateOfRank, stateRank]
  | header => simp [stateOfRank, stateRank]
  | symbol phase equalSoFar =>
      cases equalSoFar with
      | false =>
          have h₀ : ¬ (15 + 2 * phase.val < 6) := by omega
          have h₁ : ¬ (15 + 2 * phase.val < 12) := by omega
          have h₂ : 15 + 2 * phase.val ≠ 12 := by omega
          have h₃ : 15 + 2 * phase.val ≠ 13 := by omega
          have h₄ : 15 + 2 * phase.val ≠ 14 := by omega
          have hd : (15 + 2 * phase.val - 15) / 2 = phase.val := by omega
          have hm : (15 + 2 * phase.val - 15) % 2 ≠ 1 := by omega
          simp [stateOfRank, stateRank, h₀, h₁, h₂, h₃, h₄, hd, hm]
      | true =>
          have h₀ : ¬ (16 + 2 * phase.val < 6) := by omega
          have h₁ : ¬ (16 + 2 * phase.val < 12) := by omega
          have h₂ : 16 + 2 * phase.val ≠ 12 := by omega
          have h₃ : 16 + 2 * phase.val ≠ 13 := by omega
          have h₄ : 16 + 2 * phase.val ≠ 14 := by omega
          have hd : (16 + 2 * phase.val - 15) / 2 = phase.val := by omega
          have hm : (16 + 2 * phase.val - 15) % 2 = 1 := by omega
          simp [stateOfRank, stateRank, h₀, h₁, h₂, h₃, h₄, hd, hm]

/-- Every rank in `Fin 27` is the exact code of its decoded semantic state;
in particular the physical rank has no default or missing state. -/
theorem stateRank_stateOfRank (k : Fin 27) : stateRank (stateOfRank k) = k := by
  apply Fin.ext
  simp only [stateOfRank]
  split_ifs <;> simp [stateRank] <;>
    (first | omega | (by_cases h : (k.val - 15) % 2 = 1 <;> simp [h, stateRank] <;> omega))

/-- The semantic FAN state/rank bijection used by the structural driver. -/
def stateEquivRank : State ≃ Fin 27 where
  toFun := stateRank
  invFun := stateOfRank
  left_inv := stateOfRank_stateRank
  right_inv := stateRank_stateOfRank

theorem stateRank_injective : Function.Injective stateRank :=
  stateEquivRank.injective

#check stateOfRank_stateRank
#check stateRank_stateOfRank
#check stateRank_injective
#print axioms stateOfRank_stateRank
#print axioms stateRank_stateOfRank
#print axioms stateRank_injective

end Tile.Section4.U4.FanStructuralStateCode
