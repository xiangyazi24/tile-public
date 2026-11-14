/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOutgoingSource

@[expose] public section


/-! Direct installed-array certificate types for the remaining paper
C4--C6 statements. No certificate producer or table evaluation is included. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarStaticContracts
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarOutgoingSource

namespace InstalledCbp

/-! The remaining C4--C6 statements concern the literal installed option
and key arrays.  Their graph includes every option, including terminal
copying loops.  In particular it has no productive-key guard.  These are
open paper certificate types, separate from the orientation certificate. -/

abbrev Name := R5CommonSelectSourceDecoder.StateName

/-- The four entries preceding q0 in the common source-name array. -/
inductive Header where
  | align | out | pace | select

def Header.index : Header → Nat
  | .align => 0
  | .out => 1
  | .pace => 2
  | .select => 3

def Header.name : Header → Name
  | .align => .al
  | .out => .out
  | .pace => .pa
  | .select => .sel

/-- Source names are read from the existing common 2904-name array. -/
def name (state : Nat) : Option Name :=
  FamilySelectSpelling.stationStateNames[state]?

/-- The literal unrestricted installed edge, retaining both bits. -/
def Edge (side : Fin 4) (odd : Bool) (state : Nat) (read written : Bool)
    (next : Nat) : Prop :=
  (written,next) ∈ (cbpData side odd).opts state read

/-- Every finite path through the installed arrays, with its entire input
and output.  Terminal rows remain part of this relation. -/
inductive Path (side : Fin 4) (odd : Bool) :
    Nat → List Bool → List Bool → Nat → Prop
  | nil (state : Nat) : Path side odd state [] [] state
  | cons {state next finish : Nat} {read written : Bool} {input output : List Bool}
      (edge : Edge side odd state read written next)
      (tail : Path side odd next input output finish) :
      Path side odd state (read :: input) (written :: output) finish

def Reach (side : Fin 4) (odd : Bool) (header : Header) (state : Nat) : Prop :=
  ∃ input output, Path side odd header.index input output state

/-- The four live meanings; physical FUP is the raw OUT terminal key. -/
inductive LiveKey where
  | align | fup | pace | bterm

def LiveKey.id : LiveKey → Nat
  | .align => 0
  | .fup => 1
  | .pace => 2
  | .bterm => 3

def LiveKey.index : LiveKey → Nat
  | .align => 2852
  | .fup => 2827
  | .pace => 141
  | .bterm => 503

def LiveKey.name : LiveKey → Name
  | .align => .q 952
  | .fup => .q 93
  | .pace => .q 1120
  | .bterm => .q 1448

/-- The physical key-name ABI, distinct from station-state names. -/
def LiveKey.text : LiveKey → String
  | .align => "ALIGN"
  | .fup => "FUP"
  | .pace => "PACE"
  | .bterm => "bterm"

/-- C4 is independent of option-array equality.  The bounds exclude
`Data.keyOf`'s out-of-range default, which is also zero.  Exact names and
their absence at other installed indices are retained explicitly. -/
def LiveKeyTables : Prop :=
  ∀ (side : Fin 4) (odd : Bool),
    (cbpData side odd).n = 2904 ∧
    (cbpData side odd).keyTable.length = 2904 ∧
    (cbpData side odd).keyTable = (cbpData 0 false).keyTable ∧
    (cbpData side odd).liveKeys = [0,1,2,3] ∧
    (∀ (state : Nat), state < (cbpData side odd).n → ∀ key : LiveKey,
      (cbpData side odd).keyOf state = key.id ↔ state = key.index) ∧
    (∀ key : LiveKey, name key.index = some key.name ∧
      ∀ state : Nat, state < (cbpData side odd).n →
        name state = some key.name → state = key.index) ∧
    (∀ key : LiveKey, ∀ index : Nat,
      index < FamilySelectSpelling.keyNames.size →
      (FamilySelectSpelling.keyNames[index]? = some key.text ↔ index = key.id))

/-- Named TAKE pairs that have an actual edge reachable from the given
installed header.  No cardinality or traversal result is built into Reach. -/
def ReachableTake (side : Fin 4) (odd : Bool) (header : Header)
    (source target : Name) : Prop :=
  ∃ state next read written,
    Reach side odd header state ∧ Edge side odd state read written next ∧
    SelectPrefixEffect.namedTakeB state read written next = true ∧
    name state = some source ∧ name next = some target

/-- C5: the SELECT closure contains precisely the four semantic pairs;
the other three header closures contain none. This is a semantic option
annotation on both parities, not a claim about odd physical TAKE tiles. -/
def HeaderClosures : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (header : Header) (source target : Name),
    ReachableTake side odd header source target ↔
      header = .select ∧ R5TakePrime.SemTake source target

/-- Residue is counted from the actual SELECT header at ordinal zero,
including its one-bit transition. -/
def A1 (side : Fin 4) (odd : Bool) (state : Nat) : Prop :=
  ∃ input output, Path side odd Header.select.index input output state ∧
    input.length % 6 = 1

def endBits : List Bool := [false,false,true,false,false,false]

def EState (state : Nat) : Prop :=
  name state = some (.q 518) ∨ name state = some (.q 692) ∨
    name state = some (.q 952)

/-- C6 retains the entire post-image equality and both copying loops of
every named E state. The recorded 67-state A1 count is not a premise of
this contract. It does not claim that all physical growth halts. -/
def ResidueAbsorption : Prop :=
  ∀ (side : Fin 4) (odd : Bool),
    (∀ finish : Nat,
      (∃ state output, A1 side odd state ∧
        Path side odd state endBits output finish) ↔ EState finish) ∧
    (∀ state : Nat, state < (cbpData side odd).n → EState state →
      ∀ read : Bool, (cbpData side odd).opts state read = [(read,state)]) ∧
    (∀ (source target : Name),
      (source = .q 518 ∨ source = .q 692 ∨ source = .q 952) →
      ¬ R5TakePrime.SemTake source target)

end InstalledCbp

end Tile.Section4.Round3.R5StarStaticContracts

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Name
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Name

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header.index
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header.index

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header.name
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Header.name

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.name
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.name

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Edge
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Edge

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Path
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Path

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Reach
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.Reach

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.id
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.id

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.index
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.index

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.name
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.name

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKeyTables
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKeyTables

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.ReachableTake
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.ReachableTake

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.HeaderClosures
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.HeaderClosures

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.A1
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.A1

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.endBits
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.endBits

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.EState
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.EState

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.ResidueAbsorption
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.ResidueAbsorption

#check Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.text
#print axioms Tile.Section4.Round3.R5StarStaticContracts.InstalledCbp.LiveKey.text
