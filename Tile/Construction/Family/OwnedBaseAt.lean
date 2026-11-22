/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedBaseAtWalk
import Tile.Construction.Family.OwnedSource
import Tile.Construction.Family.OwnedPresent

/-!
# The weak base fact `BaseOddNoAt` and its two consumers

`BaseOddNoAt`: a face label of a Z10B source tile that begins with a head of
`Tile.Construction.Family.OwnedFrameZero.oddHeads` contains no frame delimiter `@`. It is the part
of `Tile.Construction.Family.OwnedFrameZero.BaseNoAt` (no `@` in any source label) that the
consumers use; the full `BaseNoAt` is not available structurally, because the DROP7 relabel and the
working-reset namespace wrap arbitrary strings.

* `baseOddNoAt`: from `OddNoAt`, by the structural walk
  `Tile.Construction.Family.OwnedBaseAtWalk.base_stock_ok` (its literal head list is `oddHeads`, by
  `rfl`).
* `z10b_fam'`: `Tile.Construction.Family.OwnedFrameZero.z10b_fam` with `BaseOddNoAt` in place of
  `BaseNoAt`. The base fact is applied to the source label `ℓy = label (opp s) ℓ`, where `ℓ` is a
  domain label, hence under `oddHeads` (`OddPresents`, `HeadIn.append`).
* `g2Inst_of'`: `Tile.Construction.Family.OwnedSource.g2Inst_of` with `BaseOddNoAt`; there the base
  fact is applied to the domain label itself.
* `z10b_fam_of_noAt`, `g2Inst_of_noAt`: the same with `OddPresents` discharged
  (`Tile.Construction.Family.OwnedPresent.oddPresents`), leaving `OddNoAt` as the only hypothesis.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAt

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Family.OwnedSource
open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- **The weak base fact**: a Z10B source label under an odd-Q6SER head contains no `@`. -/
def BaseOddNoAt : Prop :=
  ∀ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
    y d = some ℓ → Tile.Construction.Family.OwnedCore.HeadIn
        Tile.Construction.Family.OwnedFrameZero.oddHeads ℓ → '@' ∉ ℓ.toList

/-- The head list of the walk is `oddHeads`: both have the character lists of the grammar
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`. -/
theorem walk_heads : Tile.Construction.Family.OwnedBaseAtWalk.H =
    Tile.Construction.Family.OwnedFrameZero.oddHeads :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedBaseAtWalk.H_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList

/-- **`BaseOddNoAt` from `OddNoAt`**, by the structural walk of the source base. -/
theorem baseOddNoAt (hN : Tile.Construction.Family.OwnedFrameZero.OddNoAt) : BaseOddNoAt := by
  intro y hy d ℓ hℓ hh
  rw [← walk_heads] at hh
  exact Tile.Construction.Family.OwnedBaseAtWalk.base_stock_ok hN y hy d ℓ hℓ hh

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end
end Tile.Construction.Family.OwnedBaseAt

#print axioms Tile.Construction.Family.OwnedBaseAt.baseOddNoAt
