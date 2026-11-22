/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.External.Schoenflies.JordanClosed

/-!
# MRW20 Theorem 2.2 (Jordan separation), as an adapter to the vendored development

Printed sentence (Meunier–Regnault–Woods, arXiv:2002.04012v1, Theorem 2.2):

> "Let `c` be a simple closed curve, then `c` cuts `ℝ²` into two connected components."

The printed sentence is not literally true, and has two repairs (the source analysis,
"Theorem 2.2"):

1. **What is cut.** `ℝ²` itself is connected.  The coherent reading is that the *complement of the
   image* of `c` has exactly two connected components.  The statement used here,
   `Schoenflies.IsSeparating C`, says that: `Schoenflies.inside C` and `Schoenflies.outside C`
   are connected, and the curve is the frontier of both (so they are the bounded and the
   unbounded complementary region, and the curve separates them).
2. **Simple closed.** Earlier MRW20 defines "simple" as injective on the whole interval; combined
   with "closed" (`c 0 = c 1`) that is impossible for a nondegenerate curve.  The correct predicate
   is *injective on `[0,1)` together with `c 0 = c 1`*, i.e. `Schoenflies.IsLoop`, and the curve
   set `C` is the image of such a loop (`Schoenflies.IsJordanCurve C`).

The proof is the vendored development `Tile/External/Schoenflies/` (alonamaloh/schoenflies-lean at
`05a43d29`, ported to Lean 4.33; see its `NOTICE`).  `Schoenflies.Plane` is
`EuclideanSpace ℝ (Fin 2)`, which is *not* the `ℝ × ℝ` carrier of
`Tile.Geometry.RealPlane.PolyPath`; no bridge between the two carriers is made in this module.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Tile.MRW20.RealPlane

/-- The plane of the vendored Jordan development, `EuclideanSpace ℝ (Fin 2)`. -/
abbrev JordanPlane := Schoenflies.Plane

/-- **MRW20 Theorem 2.2.** If `C` is the image of a simple closed curve (a loop injective on
`[0,1)` with `c 0 = c 1`), then the complement of `C` consists of two connected regions
(inside, outside), each with frontier `C`. -/
theorem theorem_2_2 {C : Set JordanPlane} (hC : Schoenflies.IsJordanCurve C) :
    Schoenflies.IsSeparating C :=
  Schoenflies.jordan_curve_theorem hC

end Tile.MRW20.RealPlane
