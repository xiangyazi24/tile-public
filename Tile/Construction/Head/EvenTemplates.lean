/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossSiteExact
public import Tile.Construction.Chain.Templates

@[expose] public section


/-!
# The parity-specific crossing templates, isolated for `Tile.Construction.Model.Witness`

`Tile.Construction.Native.WritersFull.evenTemplates` (the source analysis) is the home map that
`Tile.Construction.Model.Witness.R5Residuals.home_interfaces` must use instead of `passTemplates`
(`R5HomeCollisionParent.anchorCoreExists_of_even`).  `Tile.Construction.Native.WritersFull`
itself transitively imports `Tile.Construction.Model.Witness` (through `Tile.Construction.Native.Writers` /
`Tile.Construction.Native.RegionShallow` → `Tile.Construction.Chain.RegionOwned` → `Tile.Construction.Intake.Lane` → `R5WorldProducer` →
`R5BlockNear` → `Tile.Construction.Model.Witness`), so `Tile.Construction.Model.Witness` cannot import
`Tile.Construction.Native.WritersFull` directly without a cycle.

This file carries exactly the three declarations `evenTemplates` needs
(`IsFinal`, `tdnEven`, `evenTemplates` itself) on the small import path that
avoids that cycle.  `Tile.Construction.Native.WritersFull` imports this file and re-exports
the three names, so every existing qualified reference
(`Tile.Construction.Native.WritersFull.evenTemplates`, etc.) keeps working unchanged.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Head.EvenTemplates

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionHome (Lz Site PassTemplates)

/-- The three final TDN passes. -/
def IsFinal (s : Site) (i : ℤ) : Prop :=
  (s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)

/-- **Even TDN cells**: the leg-local positions of the TDN position schedule at parity
`e` over a word of the R5 length (the cells of every pass `TDN.(j+1)` of parity `e`:
`tdnEven_iff_fullSched`, module `R5TdnNumericBridge`). -/
def tdnEven (n : ℕ) : Set Pt :=
  {v | ∃ (bb : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells false bb w u,
        v = Tile.Construction.Chain.TdnBox.legLocal w u q}

/-- **The parity-specific crossing templates**: `passTemplates n`, except that
the three final TDN passes keep only even (`e`) TDN cells. -/
def evenTemplates (n : ℕ) : PassTemplates n where
  cells s i := {u | u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
    (IsFinal s i → u ∈ tdnEven n)}
  box s i u hu := (Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu.1

end Tile.Construction.Head.EvenTemplates
