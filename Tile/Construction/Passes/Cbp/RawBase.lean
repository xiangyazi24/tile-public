/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Select
public import Tile.Construction.Passes.Out.Data
public import Tile.Construction.Take.Prime
public import Tile.Construction.Select.Generated
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.IntervalCases
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated

@[expose] public section


/-! # The installed CB/P machine: the definitions the raw source semantics reads

The stage headers (`Tile.Construction.Platform.StaticContracts.InstalledCbp.Header`), the installed
tables (`Tile.Construction.Passes.Out.OutgoingSource.cbpData`, re-exported from
`Tile.Construction.Passes.Out.Data`), the semantic TAKE annotation
(`Tile.Construction.Select.PrefixEffect.semTakeB`, `namedTakeB`) and the shared key table
(`Tile.Construction.Passes.Cbp.Keys.installed_keyTable`), moved here unchanged (names, statements,
namespaces) from the modules that keep re-exporting them. This module imports no pass scan, so
`Tile.Construction.Passes.Cbp.RawCbp` and the quotient (`PassDriverBFQuotient*`) can be imported by
the scan modules (`docs/refactor/BF-STRUCTURAL.md`, debt D2, step 1). -/

set_option autoImplicit false


namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

abbrev Name := Tile.Construction.Native.CommonSelectSourceDecoder.StateName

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

end Tile.Construction.Platform.StaticContracts.InstalledCbp


namespace Tile.Construction.Select.PrefixEffect

/-- The four semantic pairs are compared by constructor and Nat fields.
No equality instance or replacement table of source names is introduced. -/
def semTakeB : Tile.Construction.Native.CommonSelectSourceDecoder.StateName →
    Tile.Construction.Native.CommonSelectSourceDecoder.StateName → Bool
  | .q s, .q t => decide ((s = 0 ∧ t = 2282) ∨ (s = 1 ∧ t = 1046) ∨
      (s = 1666 ∧ t = 2282) ∨ (s = 2357 ∧ t = 1046))
  | _, _ => false

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

/-- Annotate the installed numeric edge through the existing semantic array.
Read and written bits remain part of the edge; no output-only test is used. -/
def namedTakeB (s : Nat) (b bp : Bool) (t : Nat) : Bool :=
  !b && bp && match Tile.Construction.Family.SelectSpelling.stationStateNames[s]?,
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | some a, some z => semTakeB a z
    | _, _ => false

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- Every installed parity retains the same numerical key table. The odd
elbow changes only station shapes and their geometric site index. -/
theorem installed_keyTable (side : Fin 4) (odd : Bool) :
    (cbpData side odd).keyTable = Tile.Construction.Select.Select.BF.keyTable := by
  fin_cases side <;> cases odd <;>
    exact (show Tile.Construction.Select.Select.BF.keyTable =
        Tile.Construction.Select.Select.BF.keyTable from rfl)

end Tile.Construction.Passes.Cbp.Keys
