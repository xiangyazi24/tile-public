/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.SharedGatewaySelector.Alphabet

/-!
# The selector footprint, and why its ports are not vacuous

All coordinates here are proof data. The two-cell core is the hub together with
the **shared gateway**; the entrance and the two branch outputs live in the
one-cell collar.

## Why the outputs are in the collar and not the core

`Footprint.outwardFaces` collects faces whose far side lies outside
`owned = core ∪ collar`. Every face of a core cell has its far side in the core
or in the collar — `neighbor_core_mem_owned` below — so *no face of a core cell
is ever outward*. Had the two output tiles been placed in the core, the
certificate's `port_declared` clause and its `port_safety` projection would have
been vacuously true and would have audited nothing.

With the outputs at `(1,0,±1)` their `+x` faces cross into `(2,0,±1)`, outside
`owned`, so the declared output ports really are outward. Likewise the entrance
at `(-1,0,0)` faces `(-2,0,0)`. That is proved below, not asserted.

## The environment is empty, on purpose

The gadget declares `EnvironmentMode.free`. There is no immutable fact
anywhere, and in particular none at the gateway: the branch is *not* chosen by
the environment before the run starts, which is the whole point of this
primitive and the difference between it and the bit reader. Every state below
is reached by ordinary attachment from one seed.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM

/-! ## 1. Adjacency, by explicit steps -/

/-- The gateway is one `+x` step east of the hub. This single step is what
makes the two selectors competitors: both bond westward through `G`, so both
can sit only here. -/
theorem step_hub_gate : gateCell = Geometry.Position.translate xp.step hubCell := by
  funext i; fin_cases i <;>
    simp [gateCell, hubCell, pt, xp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- The branch-0 output cell is one `-z` step from the gateway. -/
theorem step_gate_out0 :
    out0Cell = Geometry.Position.translate zm.step gateCell := by
  funext i; fin_cases i <;>
    simp [out0Cell, gateCell, pt, zm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- The branch-1 output cell is one `+z` step from the gateway. -/
theorem step_gate_out1 :
    out1Cell = Geometry.Position.translate zp.step gateCell := by
  funext i; fin_cases i <;>
    simp [out1Cell, gateCell, pt, zp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-! ## 2. The footprint -/

/-- The designed body: the hub and the shared gateway. -/
def footprint : Footprint 3 where
  core := {hubCell, gateCell}

@[simp] theorem footprint_core : footprint.core = {hubCell, gateCell} := rfl

theorem hubCell_mem_core : hubCell ∈ footprint.core := by simp
theorem gateCell_mem_core : gateCell ∈ footprint.core := by simp

theorem card_core : footprint.core.card = 2 := by
  simp [footprint_core, Finset.card_insert_of_notMem,
    (gateCell_ne_hubCell).symm]

/-- The coordinates a core cell can have: `x` is `0` or `1`, and the other two
are zero. Every exclusion argument below is a consequence of this one fact. -/
theorem core_coords {p : Geometry.Position 3} (hp : p ∈ footprint.core) :
    (p 0 = 0 ∨ p 0 = 1) ∧ p 1 = 0 ∧ p 2 = 0 := by
  simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨Or.inl (by simp [hubCell, pt]), by simp [hubCell, pt],
      by simp [hubCell, pt]⟩
  · exact ⟨Or.inr (by simp [gateCell, pt]), by simp [gateCell, pt],
      by simp [gateCell, pt]⟩

/-- **No face of a core cell is outward.** The far side of any of the six faces
of a core cell is the cell itself's neighbour, hence in the core or in its rim,
hence owned. This is the fact that would have made the port audit vacuous had
the outputs been placed in the core. -/
theorem neighbor_core_mem_owned {p : Geometry.Position 3}
    (hp : p ∈ footprint.core) (e : Geometry.Direction 3) :
    Geometry.Position.translate e.step p ∈ footprint.owned := by
  by_cases h : Geometry.Position.translate e.step p ∈ footprint.core
  · exact (footprint.mem_owned_iff _).mpr (Or.inl h)
  · exact (footprint.mem_owned_iff _).mpr (Or.inr
      ((footprint.mem_collar_iff _).mpr ⟨⟨p, hp, ⟨e, rfl⟩⟩, h⟩))

/-- The same statement at the level of faces. -/
theorem core_face_not_outward {p : Geometry.Position 3}
    (hp : p ∈ footprint.core) (e : Geometry.Direction 3) :
    Geometry.Face.mk p e ∉ footprint.outwardFaces := fun hf =>
  ((footprint.mem_outwardFaces_iff _).mp hf).2 (neighbor_core_mem_owned hp e)

/-! ### The three collar cells the gadget actually uses -/

private theorem mem_collar_of_step {q p : Geometry.Position 3}
    (hp : p ∈ footprint.core) (e : Geometry.Direction 3)
    (hstep : q = Geometry.Position.translate e.step p)
    (hne : q ∉ footprint.core) : q ∈ footprint.collar :=
  (footprint.mem_collar_iff q).mpr
    ⟨⟨p, hp, hstep ▸ Geometry.Adjacent.of_step p e⟩, hne⟩

private theorem notMem_core_of_z {q : Geometry.Position 3} (hz : q 2 ≠ 0) :
    q ∉ footprint.core := fun hq => hz (core_coords hq).2.2

private theorem notMem_core_of_x {q : Geometry.Position 3}
    (hx : q 0 ≠ 0 ∧ q 0 ≠ 1) : q ∉ footprint.core := by
  intro hq
  rcases (core_coords hq).1 with h | h
  · exact hx.1 h
  · exact hx.2 h

theorem entranceCell_mem_collar : entranceCell ∈ footprint.collar :=
  mem_collar_of_step hubCell_mem_core xm step_hub_entrance
    (notMem_core_of_x ⟨by simp [entranceCell, pt], by simp [entranceCell, pt]⟩)

theorem out0Cell_mem_collar : out0Cell ∈ footprint.collar :=
  mem_collar_of_step gateCell_mem_core zm step_gate_out0
    (notMem_core_of_z (by simp [out0Cell, pt]))

theorem out1Cell_mem_collar : out1Cell ∈ footprint.collar :=
  mem_collar_of_step gateCell_mem_core zp step_gate_out1
    (notMem_core_of_z (by simp [out1Cell, pt]))

theorem hubCell_mem_owned : hubCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inl hubCell_mem_core)
theorem gateCell_mem_owned : gateCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inl gateCell_mem_core)
theorem entranceCell_mem_owned : entranceCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr entranceCell_mem_collar)
theorem out0Cell_mem_owned : out0Cell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr out0Cell_mem_collar)
theorem out1Cell_mem_owned : out1Cell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr out1Cell_mem_collar)

/-! ### The three port targets are outside the owned region

This is what makes the declared ports genuinely outward, and it is the only
place where a coordinate computation is unavoidable: a cell is unowned exactly
when it is neither a core cell nor one grid step from one, and `core_coords`
pins the core to `x ∈ {0,1}`, `y = z = 0`. -/

private theorem notMem_owned_of_core_gap {q : Geometry.Position 3}
    (h : ∀ p : Geometry.Position 3, (p 0 = 0 ∨ p 0 = 1) → p 1 = 0 → p 2 = 0 →
      q ≠ p ∧ ∀ e : Geometry.Direction 3,
        q ≠ Geometry.Position.translate e.step p) :
    q ∉ footprint.owned := by
  rw [footprint.mem_owned_iff]
  rintro (hq | hq)
  · obtain ⟨h0, h1, h2⟩ := core_coords hq
    exact (h q h0 h1 h2).1 rfl
  · obtain ⟨⟨p, hp, e, hstep⟩, -⟩ := (footprint.mem_collar_iff q).mp hq
    obtain ⟨h0, h1, h2⟩ := core_coords hp
    exact (h p h0 h1 h2).2 e hstep

/-- Two steps west of the hub is outside the owned region. -/
theorem entranceOutCell_notMem_owned : entranceOutCell ∉ footprint.owned := by
  refine notMem_owned_of_core_gap ?_
  intro p h0 _ _
  constructor
  · intro heq
    have := congrFun heq 0
    simp only [entranceOutCell, pt, Matrix.cons_val_zero] at this
    omega
  · intro e heq
    have hc := congrFun heq 0
    simp only [entranceOutCell, pt, Matrix.cons_val_zero,
      Geometry.Position.translate_apply] at hc
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Geometry.Direction.step, Geometry.AxisSign.coefficient] at hc <;>
      omega

/-- The branch-0 output target lies outside the owned region: its `z` is
nonzero, so it is not a core cell, and reaching `x = 2` from a core cell would
need a `+x` step, which cannot also change `z`. -/
theorem out0OutCell_notMem_owned : out0OutCell ∉ footprint.owned := by
  refine notMem_owned_of_core_gap ?_
  intro p h0 _ h2
  constructor
  · intro heq
    have := congrFun heq 2
    simp only [out0OutCell, pt, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    omega
  · intro e heq
    have hx := congrFun heq 0
    have hz := congrFun heq 2
    simp only [out0OutCell, pt, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      Geometry.Position.translate_apply] at hx hz
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Geometry.Direction.step, Geometry.AxisSign.coefficient] at hx hz <;>
      omega

/-- The branch-1 mirror. -/
theorem out1OutCell_notMem_owned : out1OutCell ∉ footprint.owned := by
  refine notMem_owned_of_core_gap ?_
  intro p h0 _ h2
  constructor
  · intro heq
    have := congrFun heq 2
    simp only [out1OutCell, pt, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    omega
  · intro e heq
    have hx := congrFun heq 0
    have hz := congrFun heq 2
    simp only [out1OutCell, pt, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      Geometry.Position.translate_apply] at hx hz
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Geometry.Direction.step, Geometry.AxisSign.coefficient] at hx hz <;>
      omega

/-! ## 3. The declared ports, and their well-formedness -/

/-- The entrance face, oriented `-x` out of the entrance cell. -/
def entrancePort : Geometry.Face 3 := Geometry.Face.mk entranceCell xm
/-- The branch-0 output face, oriented `+x`. -/
def out0Port : Geometry.Face 3 := Geometry.Face.mk out0Cell xp
/-- The branch-1 output face, oriented `+x`. -/
def out1Port : Geometry.Face 3 := Geometry.Face.mk out1Cell xp

/-- The declared oriented port faces. -/
def ports : Finset (Geometry.Face 3) := {entrancePort, out0Port, out1Port}

theorem card_ports : ports.card = 3 := by decide

theorem entrancePort_neighbor : entrancePort.neighbor = entranceOutCell := by
  funext i; fin_cases i <;>
    simp [entrancePort, entranceCell, entranceOutCell, pt, xm,
      Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem out0Port_neighbor : out0Port.neighbor = out0OutCell := by
  funext i; fin_cases i <;>
    simp [out0Port, out0Cell, out0OutCell, pt, xp, Geometry.Face.neighbor,
      Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]

theorem out1Port_neighbor : out1Port.neighbor = out1OutCell := by
  funext i; fin_cases i <;>
    simp [out1Port, out1Cell, out1OutCell, pt, xp, Geometry.Face.neighbor,
      Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]

theorem entrancePort_mem_outwardFaces : entrancePort ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨entranceCell_mem_owned, ?_⟩
  rw [entrancePort_neighbor]
  exact entranceOutCell_notMem_owned

theorem out0Port_mem_outwardFaces : out0Port ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨out0Cell_mem_owned, ?_⟩
  rw [out0Port_neighbor]
  exact out0OutCell_notMem_owned

theorem out1Port_mem_outwardFaces : out1Port ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨out1Cell_mem_owned, ?_⟩
  rw [out1Port_neighbor]
  exact out1OutCell_notMem_owned

/-! ## 4. The specification

The environment is `EnvironmentMode.free`: no cell is fixed in advance, so the
branch cannot be decided by modeling data. -/

/-- The specification consumed by the the source analysis checker. -/
def selSpec : Checker.GadgetSpec 3 Glue where
  footprint := footprint
  env := EnvironmentMode.free
  ports := ports

@[simp] theorem selSpec_footprint : selSpec.footprint = footprint := rfl
@[simp] theorem selSpec_ports : selSpec.ports = ports := rfl
@[simp] theorem selSpec_env :
    selSpec.env = (EnvironmentMode.free : EnvironmentMode 3 Glue) := rfl

/-- **The declared ports really leave the owned region.** Proved, not assumed:
without it a bogus declaration could relabel an internal step as a port
action. -/
theorem selSpec_portsWellFormed : selSpec.PortsWellFormed := by
  intro f hf
  simp only [selSpec_ports, ports, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact entrancePort_mem_outwardFaces
  · exact out0Port_mem_outwardFaces
  · exact out1Port_mem_outwardFaces

/-- Every cell the gadget can ever occupy is owned, and every candidate the
scan has to visit is scanned. -/
theorem gateCell_mem_scanned : gateCell ∈ selSpec.scanned :=
  footprint.owned_subset_scanned gateCell_mem_owned
theorem out0Cell_mem_scanned : out0Cell ∈ selSpec.scanned :=
  footprint.owned_subset_scanned out0Cell_mem_owned
theorem out1Cell_mem_scanned : out1Cell ∈ selSpec.scanned :=
  footprint.owned_subset_scanned out1Cell_mem_owned

/-! ## 5. Recorded finite data -/

theorem card_collar : footprint.collar.card = 10 := by decide
theorem card_owned : footprint.owned.card = 12 := by decide

end SharedGatewaySelector
end Gadgets
end Tile
