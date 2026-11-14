/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.PrintedCurves
import Tile.Geometry.RealPlane.JordanBridge

/-!
# Closed simple curves of MW17 Section 2.3.1 and the Jordan curve theorem

MW17 (arXiv:1702.00353) repeatedly argues "By Observation 2.10, `c` is a finite closed simple
curve and thus defines a bounded connected component" (ext. 935, 998, 1073, 1130, 1738). This module
connects the literal Section 2.3.1 layer (`PrintedCurves.lean`: `IsClosedSimpleCurve`,
`observation_2_10`) with the Jordan curve theorem in `ℝ × ℝ` (`JordanBridge.lean`,
`jordan_curve_theorem_plane`, through the vendored Jordan-Schoenflies development).
-/

namespace Tile
namespace Geometry
namespace RealPlane
namespace Printed

open Set

/-- **Jordan curve theorem for MW17 closed simple curves** (MW17 Section 2.3.1, ext. 676-678): the
complement of the image of a closed simple curve is the disjoint union of two open connected sets,
one bounded and one unbounded, each with the curve as frontier, and every connected component of
the complement is one of them. -/
theorem closedSimpleCurve_jordan {f : ℝ → Plane} (hf : IsClosedSimpleCurve f) :
    ∃ U V : Set Plane,
      (f '' Icc 0 1)ᶜ = U ∪ V ∧ Disjoint U V ∧ IsOpen U ∧ IsOpen V ∧
      IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      frontier U = f '' Icc 0 1 ∧ frontier V = f '' Icc 0 1 ∧
      ∀ x ∈ (f '' Icc 0 1)ᶜ,
        connectedComponentIn (f '' Icc 0 1)ᶜ x = U ∨
          connectedComponentIn (f '' Icc 0 1)ᶜ x = V :=
  jordan_curve_theorem_plane f ⟨hf.1, hf.2.1, hf.2.2⟩

/-- **MW17 Observation 2.10 with the Jordan conclusion** used throughout MW17 Section 5: the
concatenation of finite-length simple curves meeting only at their consecutive (cyclic) endpoints
is a finite-length closed simple curve, and so it has a bounded and an unbounded complementary
component as in `closedSimpleCurve_jordan`. -/
theorem observation_2_10_jordan
    {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ → Plane)
    (hsimple : ∀ i, IsSimpleCurve (f i))
    (hfinite : ∀ i, FiniteLength (f i))
    (hmatch : EndpointMatched f)
    (hclose : f (lastIndex k hk) 1 = f ⟨0, hk⟩ 0)
    (hinter : OnlyCyclicIntersections f) :
    FiniteLength (printedConcat k f) ∧
    ∃ U V : Set Plane,
      (printedConcat k f '' Icc 0 1)ᶜ = U ∪ V ∧ Disjoint U V ∧ IsOpen U ∧ IsOpen V ∧
      IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      frontier U = printedConcat k f '' Icc 0 1 ∧ frontier V = printedConcat k f '' Icc 0 1 ∧
      ∀ x ∈ (printedConcat k f '' Icc 0 1)ᶜ,
        connectedComponentIn (printedConcat k f '' Icc 0 1)ᶜ x = U ∨
          connectedComponentIn (printedConcat k f '' Icc 0 1)ᶜ x = V := by
  obtain ⟨hclosed, hlen⟩ :=
    observation_2_10 hk f hsimple hfinite hmatch hclose hinter
  exact ⟨hlen, closedSimpleCurve_jordan hclosed⟩

end Printed
end RealPlane
end Geometry
end Tile
