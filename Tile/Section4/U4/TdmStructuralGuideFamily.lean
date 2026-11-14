/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdmStructuralCore
public import Tile.Section4.U4.FanStructuralStation
public import Tile.ATAM.GlueLift

@[expose] public section


/-!
The 63 interior guide tiles of each TDM station, from
`c43_r1_r2_seam.py:313-329` and
`c43_r1_restart_concrete.py:128-153`. The geometric path reuses
`FanStructuralGuide.guidePoints`, not a physical tile table. The source
uses one incoming connector, 62 indexed serial connectors, and one fork
connector, with no dependence on the read bit.

This is the pre-shear guide subfamily. The full TDM family must compose it
with native cells, fork, return route, and the source shear operation.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TdmStructuralGuideFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.TdmStructuralCore
open Tile.Section4.U4.FanStructuralGuide (toward prevPoint thisPoint nextPoint)

def inputPort (k : Fin 63) : GuidePort :=
  if k.val = 0 then .entrance else .edge ⟨k.val - 1, by omega⟩

def outputPort (k : Fin 63) : GuidePort :=
  if h : k.val + 1 < 63 then .edge ⟨k.val, by omega⟩ else .fork

/-- The source `serial_tiles` constructor on the guide's 63 interior points.
Only the two path faces are nonblank. -/
def baseTile (k : Fin 63) : PhysicalTile 3 GuidePort := fun e =>
  if e = toward (thisPoint k) (prevPoint k) then some (inputPort k)
  else if e = toward (thisPoint k) (nextPoint k) then some (outputPort k)
  else none

def baseFamily : Family GuidePort where
  Index := Fin 63
  fintype := inferInstance
  gen := baseTile

abbrev Params := Pass × Mode × Parity

def relabel (p : Params) : GuidePort → Label := fun g =>
  .guide p.1 p.2.1 p.2.2 g

/-- The product of the three passes, two modes and two parities over the one
source guide path. Repeated physical tiles are naturally deduplicated by
`Family.stock`; no product-cardinality claim is made. -/
def guideFamily : Family Label :=
  baseFamily.product Params (fun p t => GlueLift.liftTile (relabel p) t)

theorem guideFamily_stock :
    guideFamily.stock = Finset.univ.biUnion fun p : Params =>
      baseFamily.stock.image (GlueLift.liftTile (relabel p)) := by
  exact Family.stock_product Params (fun p t => GlueLift.liftTile (relabel p) t) baseFamily

theorem relabel_injective (p : Params) : Function.Injective (relabel p) := by
  intro a b h
  cases p with
  | mk j tail =>
    cases tail with
    | mk mu pi =>
      cases h
      rfl

def inputPortIndex : GuidePort → Nat
  | .entrance => 0
  | .edge k => k.val + 1
  | .fork => 63

theorem inputPortIndex_inputPort (i : Fin 63) :
    inputPortIndex (inputPort i) = i.val := by
  by_cases h : i.val = 0
  · simp [inputPortIndex, inputPort, h]
  · have hi : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr h
    simp [inputPortIndex, inputPort, h, Nat.sub_add_cancel hi]

/-- The incoming serial port determines the source guide index. -/
theorem inputPort_injective : Function.Injective inputPort := by
  intro i j h
  have hval := congrArg inputPortIndex h
  rw [inputPortIndex_inputPort, inputPortIndex_inputPort] at hval
  exact Fin.ext hval

/-- An incoming port can equal an outgoing port only at consecutive source
indices. This is the only possible ambiguity between the two nonblank faces. -/
theorem inputPort_eq_outputPort_iff (i j : Fin 63) :
    inputPort i = outputPort j ↔ i.val = j.val + 1 := by
  simp only [inputPort, outputPort]
  split_ifs <;> simp_all
  all_goals omega

/-- Every nonblank face of a source guide tile carries one of its two serial
ports. -/
theorem baseTile_some_cases {k : Fin 63} {d : Direction 3} {g : GuidePort}
    (h : baseTile k d = some g) :
    g = inputPort k ∨ g = outputPort k := by
  by_cases hin : d = toward (thisPoint k) (prevPoint k)
  · left
    simpa [baseTile, hin] using h.symm
  · by_cases hout : d = toward (thisPoint k) (nextPoint k)
    · right
      simpa [baseTile, hin, hout,
        (Tile.Section4.U4.FanStructuralGuide.guide_no_reverse k).symm] using h.symm
    · simp [baseTile, hin, hout] at h

/-- The two labelled faces determine the source guide index. The proof uses
only serial-port arithmetic; it does not enumerate the 63 tiles. -/
theorem baseTile_injective : Function.Injective baseTile := by
  intro i j hij
  let di := toward (thisPoint i) (prevPoint i)
  let dj := toward (thisPoint j) (prevPoint j)
  have hii : baseTile i di = some (inputPort i) := by
    simp [di, baseTile]
  have hj_at_i : baseTile j di = some (inputPort i) := by
    rw [← hij]
    exact hii
  have h1 := baseTile_some_cases hj_at_i
  have hjj : baseTile j dj = some (inputPort j) := by
    simp [dj, baseTile]
  have hi_at_j : baseTile i dj = some (inputPort j) := by
    rw [hij]
    exact hjj
  have h2 := baseTile_some_cases hi_at_j
  rcases h1 with h1 | h1
  · exact inputPort_injective h1
  · have hji : i.val = j.val + 1 :=
      (inputPort_eq_outputPort_iff i j).mp h1
    rcases h2 with h2 | h2
    · have hijv : j.val = i.val := congrArg Fin.val (inputPort_injective h2)
      omega
    · have hijv : j.val = i.val + 1 :=
        (inputPort_eq_outputPort_iff j i).mp h2
      omega

#print axioms guideFamily_stock
#print axioms relabel_injective
#print axioms inputPortIndex_inputPort
#print axioms inputPort_injective
#print axioms inputPort_eq_outputPort_iff
#print axioms baseTile_some_cases
#print axioms baseTile_injective

end Tile.Section4.U4.TdmStructuralGuideFamily
