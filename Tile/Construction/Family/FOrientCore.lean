/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.TrvComponentOrient

/-!
# Orientation of F tiles with respect to a receiving-direction relation

`OrientedBy R T i`: the input face `i` of `T` carries a label `R`-received on `i`, and every other
labelled face `e` carries a label `R`-received on `e.opposite`.  For the TRAVEL relation
`Tile.Construction.Travel.TrvLabelDir.RecvDir` this is
`Tile.Construction.Travel.TrvComponentOrient.Oriented` (`of_trv`).

* `mono`: orientation is monotone in the relation (the per-component relations embed into the
  field-level one).
* `pair`: if `R` is functional, a bond between two oriented tiles off the first input face is on
  the second input face.
* `framed`: if moreover every `R` label is frame-safe, the same holds between frozen-frame images,
  and the frames agree.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvStationOrient (rot rot_symm_opposite)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

/-- `T` is oriented on `i` with respect to the receiving-direction relation `R`. -/
def OrientedBy (R : String → Direction 3 → Prop) (T : PhysicalTile 3 String) (i : Direction 3) :
    Prop :=
  (∀ L, T i = some L → R L i) ∧ ∀ e L, T e = some L → e ≠ i → R L e.opposite

/-- `R` gives at most one receiving direction per label. -/
def Functional (R : String → Direction 3 → Prop) : Prop :=
  ∀ L d d', R L d → R L d' → d = d'

/-- Every `R` label is frame-safe. -/
def Safe (R : String → Direction 3 → Prop) : Prop :=
  ∀ L d, R L d → FrameSafe L

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

theorem of_trv {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Tile.Construction.Travel.TrvLabelDir.RecvDir T i := h

theorem trv_functional : Functional Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h'

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

/-- **A bond between two oriented tiles off the first input face is on the second input face.** -/
theorem pair {R : String → Direction 3 → Prop} (hR : Functional R) {T U : PhysicalTile 3 String}
    {i i' : Direction 3} (hT : OrientedBy R T i) (hU : OrientedBy R U i') (e : Direction 3)
    (L : String) (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' := by
  by_contra hne
  have r1 := hT.2 e L h1 he
  have r2 := hU.2 e.opposite L h2 hne
  rw [Direction.opposite_opposite] at r2
  exact Direction.opposite_ne_self e (hR _ _ _ r1 r2)

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

/-- **Every bond between two framed oriented tiles off the first input face is on the second
input face, and the frames agree.** -/
theorem framed {R : String → Direction 3 → Prop} (hR : Functional R) (hS : Safe R)
    {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy R T i) (hU : OrientedBy R U i') (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : Tile.Construction.Frames.Frozen.tile j T e = some L)
        (h2 : Tile.Construction.Frames.Frozen.tile j' U e.opposite = some L)
    (he : e ≠ rot j i) : j = j' ∧ e.opposite = rot j' i' := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h1 h2
  obtain ⟨a, ha, haL⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨c, hc, hcL⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl⟩ := frame_eq (oriented_fs hS hT _ a ha) (oriented_fs hS hU _ c hc)
    (haL.trans hcL.symm)
  refine ⟨rfl, ?_⟩
  rw [rot_symm_opposite] at hc
  have he' : (FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e ≠ i := by
    intro hx
    apply he
    rw [← hx]
    exact (Equiv.apply_symm_apply _ e).symm
  have hk := pair hR hT hU _ a ha hc he'
  rw [← rot_symm_opposite] at hk
  rw [← hk]
  exact (Equiv.apply_symm_apply _ e.opposite).symm

end Tile.Construction.Family.FOrientCore

#print axioms Tile.Construction.Family.FOrientCore.pair
#print axioms Tile.Construction.Family.FOrientCore.framed
#print axioms Tile.Construction.Family.FOrientCore.trv_safe
