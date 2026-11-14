/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossSiteExact
public import Tile.Section4.Round3.R5ChainCrossTdnPhase

@[expose] public section


/-!
# The parity-specific crossing templates, isolated for `R5Witness`

`R5NativeWritersFull.evenTemplates` (the source analysis) is the home map that
`R5Witness.R5Residuals.home_interfaces` must use instead of `passTemplates`
(`R5HomeCollisionParent.anchorCoreExists_of_even`).  `R5NativeWritersFull`
itself transitively imports `R5Witness` (through `R5NativeWriters` /
`P7RegionShallow` → `P7RegionOwned` → `R5LaneR5` → `R5WorldProducer` →
`R5BlockNear` → `R5Witness`), so `R5Witness` cannot import
`R5NativeWritersFull` directly without a cycle.

This file carries exactly the three declarations `evenTemplates` needs
(`IsFinal`, `tdnEven`, `evenTemplates` itself) on the small import path that
avoids that cycle.  `R5NativeWritersFull` imports this file and re-exports
the three names, so every existing qualified reference
(`R5NativeWritersFull.evenTemplates`, etc.) keeps working unchanged.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5EvenTemplates

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Home (Lz Site PassTemplates)

/-- The three final TDN passes. -/
def IsFinal (s : Site) (i : ℤ) : Prop :=
  (s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)

/-- **Even TDN cells**: the leg-local cells of every `TDN.(j+1)` pass of parity
`e` over a word of the R5 length. -/
def tdnEven (n : ℕ) : Set Pt :=
  {v | ∃ (j : Fin 12) (S : System 3 Tile.Section4.Round3.PassDriverTDNPieceGenerated.Label)
    (bb : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ pl ∈ Tile.Section4.Round3.PassDriverTdnKPass.fullSched j S false bb w u,
        v = Tile.Section4.Round3.R5ChainTdnBox.legLocal w u pl.position}

/-- **The parity-specific crossing templates**: `passTemplates n`, except that
the three final TDN passes keep only even (`e`) TDN cells. -/
def evenTemplates (n : ℕ) : PassTemplates n where
  cells s i := {u | u ∈ (Tile.Section4.Round3.R5ChainCrossSplit.passTemplates n).cells s i ∧
    (IsFinal s i → u ∈ tdnEven n)}
  box s i u hu := (Tile.Section4.Round3.R5ChainCrossSplit.passTemplates n).box s i u hu.1

end Tile.Section4.Round3.R5EvenTemplates
