/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Passes.Cbp.RawBase

@[expose] public section


/-! Direct installed-array certificate types for the remaining paper
C4--C6 statements. No certificate producer or table evaluation is included. -/
set_option autoImplicit false
namespace Tile.Construction.Platform.StaticContracts
open Tile.Construction.Passes.Out.OutgoingSource

namespace InstalledCbp

/-! The remaining C4--C6 statements concern the literal installed option
and key arrays.  Their graph includes every option, including terminal
copying loops.  In particular it has no productive-key guard.  These are
open paper certificate types, separate from the orientation certificate. -/

-- `Name`, `Header`, `Header.index`, `Header.name` are in `Tile.Construction.Passes.Cbp.RawBase`.

/-- Source names are read from the existing common 2904-name array. -/
def name (state : Nat) : Option Name :=
  Tile.Construction.Family.SelectSpelling.stationStateNames[state]?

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
      index < Tile.Construction.Family.SelectSpelling.keyNames.size →
      (Tile.Construction.Family.SelectSpelling.keyNames[index]? = some key.text ↔ index = key.id))

/-- Named TAKE pairs that have an actual edge reachable from the given
installed header.  No cardinality or traversal result is built into Reach. -/
def ReachableTake (side : Fin 4) (odd : Bool) (header : Header)
    (source target : Name) : Prop :=
  ∃ state next read written,
    Reach side odd header state ∧ Edge side odd state read written next ∧
    Tile.Construction.Select.PrefixEffect.namedTakeB state read written next = true ∧
    name state = some source ∧ name next = some target

/-- C5: the SELECT closure contains precisely the four semantic pairs;
the other three header closures contain none. This is a semantic option
annotation on both parities, not a claim about odd physical TAKE tiles. -/
def HeaderClosures : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (header : Header) (source target : Name),
    ReachableTake side odd header source target ↔
      header = .select ∧ Tile.Construction.Take.Prime.SemTake source target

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
      ¬ Tile.Construction.Take.Prime.SemTake source target)

end InstalledCbp

end Tile.Construction.Platform.StaticContracts

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Name
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Name

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Header
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Header

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Header.index
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Header.index

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Header.name
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Header.name

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.name
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.name

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Edge
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Edge

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Path
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Path

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.Reach
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.Reach

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.id
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.id

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.index
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.index

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.ReachableTake
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.ReachableTake

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.A1
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.A1

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.endBits
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.endBits

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.EState
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.EState

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption

#check Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.text
#print axioms Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.text
