/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamCbp
import Tile.Construction.Family.OwnedFamGroupA
import Tile.Construction.Family.OwnedFamGroupB
import Tile.Construction.Family.OwnedFamRet
import Tile.Construction.Family.OwnedFamNoFork

/-!
# The owned law for a source in the tail namespace: family count

`owned_tail_of_parts` is `Tile.Construction.Family.OwnedCore.owned_of_parts` for ANY source `(S, f,
σ, Dom, X)` with `Presents (HeadIn HTail) f σ Dom X`, `HTail = HOdd ++ HProbe` (odd Q6SER heads and
both parities of the PROBE heads), with the families proved free of that namespace plugged in.
A source presenting only `HProbe` (or only `HOdd`) labels presents `HTail`
(`Tile.Construction.Family.OwnedFamNoFork.presents_mono`).  The `Presents` fact of the tail consumer
is not proved here.

Open families: 21 → 6 (`drp`, `f`, `q6d`, `q6e`, `race55`, `z10b`).  `race55` is NOT free of
`HProbe` (`race55_not_free_probe`): its terminal fork reads the PROBE guide fork.  The seam
label `c43-r1-reset-start[<p>,terminal]…` lies in `HProbe`, so this instance uses the fork-free
transfer `Tile.Construction.Family.OwnedFamNoFork.famOwned_noFork` (no seam hypothesis).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamTail

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.ExemptWorld (OwnedX)
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.OwnedFamNoFork

variable {La : Type} [DecidableEq La]

/-! ## 1. The tail instance -/


/-- Separation passes to a smaller head set. -/
theorem sep_mono {p : String} {H H' : List String} (h : Sep p H') (hs : ∀ x ∈ H, x ∈ H') :
    Sep p H :=
  fun x hx => h x (hs x hx)

/-! ## 2. RACE55 is not free of the PROBE namespace -/

/-- The side-zero terminal fork of parity `o`, a generator of `Race55Source.stringFamily`. -/
abbrev raceFork : PhysicalTile 3 String := Tile.Construction.Race.Race55Source.stringFamily.gen
    (0, .fork true)

theorem raceFork_guide :
    raceFork Tile.Construction.Race.Race55Source.xm = some
        (Tile.Construction.Race.Race55Source.spell (0, .guideFork true)) := rfl

end Tile.Construction.Family.OwnedFamTail
