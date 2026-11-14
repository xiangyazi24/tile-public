/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ConstraintGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Finite negative control for the p. 20 west bypass

The printed condition (1) waits for a finger-to-finger positive-bond path
through the keystone supertile.  The following six-vertex graph is the scale-1
instance of the counterconfiguration documented in
`docs/errata/p20-critical-region.md`: three legal west-column fuzz cells join
the two represented finger cells, while the represented keystone cell is an
isolated vertex of this local positive-bond graph.

This module proves the hidden visual facts rather than trusting the rendering:
every declared bond is a grid edge; every fuzz cell is face-adjacent to a
represented cell; the west chain connects the complete region's two port
families; it does not pass through the keystone; and therefore no
component-constant separator can assign opposite shores to the endpoints.
The result is a negative control for the source implication, not an axiom and
not a premise of the repaired capstone.
-/

namespace Tile
namespace Negative
namespace Counterexamples
namespace WestBypass

/-- The five vertices of the west-only route plus the isolated keystone cell.
At scale one, vertices are simultaneously physical cells and macroblocks. -/
inductive Vertex where
  | topFinger
  | westTop
  | westMiddle
  | westBottom
  | bottomFinger
  | keystone
  deriving DecidableEq

instance : Fintype Vertex where
  elems := {.topFinger, .westTop, .westMiddle, .westBottom, .bottomFinger,
    .keystone}
  complete vertex := by cases vertex <;> simp

/-- Exact coordinates used by the manifest family at scale one. -/
def coordinate : Vertex → Geometry.Position 2
  | .topFinger => ![1, 1]
  | .westTop => ![0, 1]
  | .westMiddle => ![0, 0]
  | .westBottom => ![0, -1]
  | .bottomFinger => ![1, -1]
  | .keystone => ![1, 0]

/-- Undirected positive-bond edges.  No edge is incident to `keystone`; the
represented keystone block may be internally stable without joining its north
and south ports in this local graph. -/
inductive Edge : Vertex → Vertex → Prop
  | top_to_west : Edge .topFinger .westTop
  | west_to_top : Edge .westTop .topFinger
  | westTop_to_middle : Edge .westTop .westMiddle
  | middle_to_westTop : Edge .westMiddle .westTop
  | middle_to_westBottom : Edge .westMiddle .westBottom
  | westBottom_to_middle : Edge .westBottom .westMiddle
  | west_to_bottom : Edge .westBottom .bottomFinger
  | bottom_to_west : Edge .bottomFinger .westBottom

theorem edge_symmetric {first second : Vertex} (edge : Edge first second) :
    Edge second first := by
  cases edge with
  | top_to_west => exact .west_to_top
  | west_to_top => exact .top_to_west
  | westTop_to_middle => exact .middle_to_westTop
  | middle_to_westTop => exact .westTop_to_middle
  | middle_to_westBottom => exact .westBottom_to_middle
  | westBottom_to_middle => exact .middle_to_westBottom
  | west_to_bottom => exact .bottom_to_west
  | bottom_to_west => exact .west_to_bottom

/-- Every abstract positive bond is an actual unit grid contact at the stated
coordinates.  This is the geometric part that the diagram merely displays. -/
theorem edge_adjacent {first second : Vertex} (edge : Edge first second) :
    Geometry.Adjacent (coordinate first) (coordinate second) := by
  cases edge with
  | top_to_west =>
      refine ⟨⟨0, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | west_to_top =>
      refine ⟨⟨0, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | westTop_to_middle =>
      refine ⟨⟨1, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | middle_to_westTop =>
      refine ⟨⟨1, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | middle_to_westBottom =>
      refine ⟨⟨1, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | westBottom_to_middle =>
      refine ⟨⟨1, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | west_to_bottom =>
      refine ⟨⟨0, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
  | bottom_to_west =>
      refine ⟨⟨0, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- The three west-column cells are the clean-fuzz part of the route. -/
def IsFuzz : Vertex → Prop
  | .westTop | .westMiddle | .westBottom => True
  | _ => False

/-- The source target has represented finger and keystone blocks. -/
def IsRepresented : Vertex → Prop
  | .topFinger | .bottomFinger | .keystone => True
  | _ => False

/-- Each fuzz vertex is face-adjacent to a represented block: upper finger,
keystone, or lower finger respectively.  No diagonal-fuzz permission is used. -/
theorem fuzz_faceAdjacent_represented (fuzz : Vertex) (hfuzz : IsFuzz fuzz) :
    ∃ represented,
      IsRepresented represented ∧
        Geometry.Adjacent (coordinate fuzz) (coordinate represented) := by
  cases fuzz <;> simp [IsFuzz] at hfuzz
  · exact ⟨.topFinger, trivial, edge_adjacent Edge.west_to_top⟩
  · exact ⟨.keystone, trivial, by
      refine ⟨⟨0, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [coordinate, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]⟩
  · exact ⟨.bottomFinger, trivial, edge_adjacent Edge.west_to_bottom⟩

/-- The full two-column port event already holds: the positive-bond component
goes from the upper finger to the lower finger through the west column. -/
theorem westBypassPath :
    Relation.ReflTransGen Edge .topFinger .bottomFinger :=
  (((Relation.ReflTransGen.single Edge.top_to_west).tail
    Edge.westTop_to_middle).tail Edge.middle_to_westBottom).tail
      Edge.west_to_bottom

/-- Color only the keystone `true`.  Since it has no incident local bond, this
color is constant on every bond edge. -/
def keystoneComponent : Vertex → Bool
  | .keystone => true
  | _ => false

theorem keystoneComponent_edgeConstant :
    ConstraintGraph.EdgeConstant Edge keystoneComponent := by
  intro first second edge
  cases edge <;> rfl

/-- Scale-one transcription of the literal “through the keystone” condition:
the finger component must reach the keystone and continue to the other finger. -/
def PrintedKeystoneCondition : Prop :=
  Relation.ReflTransGen Edge .topFinger .keystone ∧
    Relation.ReflTransGen Edge .keystone .bottomFinger

/-- The west connection never makes the literal keystone condition true. -/
theorem not_printedKeystoneCondition : ¬PrintedKeystoneCondition := by
  rintro ⟨htopKey, _hkeyBottom⟩
  have heq := keystoneComponent_edgeConstant.reflTransGen htopKey
  contradiction

/-- The abstract certificate that the repaired construction needs: bond edges
preserve sides, while the north and south endpoints have opposite sides. -/
def HasSeparator : Prop :=
  ∃ color : Vertex → Bool,
    ConstraintGraph.EdgeConstant Edge color ∧
      color .topFinger = false ∧ color .bottomFinger = true

/-- No such separator exists once the west bypass connects its forced
endpoints.  This is graph consistency, not a trusted planar rendering. -/
theorem not_hasSeparator : ¬HasSeparator := by
  rintro ⟨color, hconstant, hnorth, hsouth⟩
  have heq := hconstant.reflTransGen westBypassPath
  rw [hnorth, hsouth] at heq
  contradiction

/-- The exact source-level implication is refuted by the finite instance:
the printed event has not occurred, yet the separator conclusion is false. -/
theorem printed_inference_false :
    ¬(¬PrintedKeystoneCondition → HasSeparator) := by
  intro himp
  exact not_hasSeparator (himp not_printedKeystoneCondition)

end WestBypass
end Counterexamples
end Negative
end Tile
