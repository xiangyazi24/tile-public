/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4CensusReturn
import all Tile.Construction.Passes.Fup.G4CensusReturn
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4 census, all LIFT_1 station families at once

The pilot (`Tile.Construction.Passes.Fup.G4CensusReturn`) settled the method on the hardest family.
Here the same method gives the census of **every non-shear label family** of the sheared station
`stationL p b b` in one statement per station shape:

  `isShear l = false → (Occ l (stationL p b b) ↔ l ∈ stationLabs p b)`

where `stationLabs p b` is written from the piece definitions, family by family:

* reader (`readerTileL`): `lo false 3`, `ln 0`, `ln 1`, `bi`, `cp`, `branch _`, `q b`, `d b`, `sa
  b`;
* store (`nativeStorePieceL`): `store saSb`, `store sbSc` (odd: `store saSa2`), `northPath n` for
  `n ≤ K` except the shear index `H` (`K = 17, H = 13` for bit `0`; `K = 11, H = 9` for bit `1`: the
  label `northPath (K + 1)` at the store row is replaced by `bridge 0 _`, `changedStoreTileL`), the
  terminal (even: `evenJog 0 1`, `evenDrop 0 1`; odd: `oddRepair 0..4`), `returnPath 0`, `bridge 0
  _`;
* return path (`nativeReturnPathL`): `returnPath n`, `n < N` except the bridge and shear holes
  (G4-a), `bridge 1 _`, `lo true 0`;
* lo tail (`loPieceL`, `changedLoTileL`): even `lo true 0 1 2`, odd `lo true 0`, `guide entrance`;
* guide (`guidePieceL`): `guide entrance`, `guide (edge i)` for `i < 62`, `guide fork`;
* fork (`forkTileL`): `guide fork`, `lo true 3`, `reset`.

The shear itself is symbolic (`shear_occ`, from the pilot).  What is evaluated is the station's
pieces, each parameter-free: one `censusCheck` per station shape.  `#eval` lines (`G4LABS`) print
the label lists for diagnosis.  Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J
open Tile.Construction.Passes.Fup.G4CensusReturn

/-! ## Labels of a list of tiles -/

/-- All labels on the faces of some tiles (with repetition). -/
def labsOf (ts : List (PhysicalTile 3 LL)) : List LL := ts.flatMap fun t => (faces6 t).filterMap id

theorem occT_labs (l : LL) (ts : List (PhysicalTile 3 LL)) : OccT l ts ↔ l ∈ labsOf ts := by
  unfold labsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, e, he⟩
    exact ⟨t, ht, List.mem_filterMap.mpr ⟨t e, faces6_mem t e, he⟩⟩
  · rintro ⟨t, ht, hm⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hm
    obtain ⟨e, rfl⟩ := faces6_exists t o ho
    exact ⟨t, ht, e, hro⟩

/-! ## The station's labels, family by family -/

def readerLabs (b : Bool) : List LL :=
  [.lo false 3, .ln 0, .ln 1, .bi, .cp, .branch false, .branch true, .q b, .d b, .sa b]

/-- Last `northPath` index and the shear index of the north run. -/
def northTop (b : Bool) : ℕ := if b then 11 else 17
def northShear (b : Bool) : ℕ := if b then 9 else 13

def storeLabs (p : Parity) (b : Bool) : List LL :=
  [.store .saSb, .store .sbSc] ++ (if p = .odd then [.store .saSa2] else []) ++
    ((List.range (northTop b + 1)).filter (fun n => n != northShear b)).map
        (fun n => LL.northPath n) ++
    (if p = .odd then (List.range 5).map (fun n => LL.oddRepair n)
      else [.evenJog 0, .evenJog 1, .evenDrop 0, .evenDrop 1]) ++
    [.returnPath 0, .bridge 0 false, .bridge 0 true]

/-- Return edges and the two holes (G4-a), per shape. -/
def returnCount (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 31 else 29) else (if b then 27 else 25)
def returnBridgeHole (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 12 else 8) else (if b then 8 else 4)
def returnShearHole (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 15 else 13) else (if b then 11 else 9)

def returnLabs (p : Parity) (b : Bool) : List LL :=
  ((List.range (returnCount p b)).filter
      (fun n => n != returnBridgeHole p b && n != returnShearHole p b)).map
          (fun n => LL.returnPath n) ++
    [.bridge 1 false, .bridge 1 true, .lo true 0]

def loLabs (p : Parity) : List LL :=
  (if p = .odd then [.lo true 0] else [.lo true 0, .lo true 1, .lo true 2]) ++ [.guide .entrance]

def guideLabs : List LL :=
  [.guide .entrance, .guide .fork] ++ (List.finRange 62).map fun i => .guide (.edge i)

def forkLabs : List LL := [.guide .fork, .lo true 3, .reset]

/-- **The non-shear labels of the station of shape `(p, b)`.** -/
def stationLabs (p : Parity) (b : Bool) : List LL :=
  readerLabs b ++ storeLabs p b ++ returnLabs p b ++ loLabs p ++ guideLabs ++ forkLabs

/-! ## The census, per station shape -/

/-! ## Diagnostics (label lists of the four shapes, for the next round if a check fails) -/

deriving instance Repr for LL

end Tile.Construction.Passes.Fup.G4CensusStation
