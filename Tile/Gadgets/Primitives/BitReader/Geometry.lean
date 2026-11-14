/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Alphabet
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The bit-reader footprint, and why its ports are not vacuous

All coordinates here are proof data. The two-cell core is the arm cell together
with the selector cell; the branch cells and the mode-specific supports live in
the one-cell collar.

## Why the branch cells are in the collar and not the core

`Footprint.outwardFaces` collects faces whose neighbour lies **outside**
`owned = core ∪ collar`. Every face of a core cell lands in the core or in the
collar, so *no face of a core cell is ever outward*. Had the two output tiles
been placed in the core, the certificate's `port_declared` clause and its
`port_safety` projection would have been vacuously true and would have audited
nothing — the same shape of trap that made `ATAM.PositiveBond` useless as a
boundary predicate in the foundation.

With the branches at `(0,0,±1)`, their `+x` faces cross into `(1,0,±1)`, which
is outside `owned`, so the declared ports really are outward and the port
discipline has content. That is proved below, not asserted.
-/

namespace Tile
namespace Gadgets
namespace BitReader

open Tile.ATAM

/-! ## 1. Coordinates -/

/-- A lattice point of `ℤ³`, written in Cartesian order. -/
def pt (a b c : ℤ) : Geometry.Position 3 := ![a, b, c]

@[simp] theorem pt_zero (i : Fin 3) : pt 0 0 0 i = 0 := by fin_cases i <;> rfl

theorem origin_eq : (Geometry.Position.origin : Geometry.Position 3) = pt 0 0 0 := by
  funext i; fin_cases i <;> rfl

/-- The arm cell, and the system seed. -/ def armCell : Geometry.Position 3 := pt 0 0 0
/-- The selector cell, occupied in both modes. -/ def selCell : Geometry.Position 3 := pt 0 1 0
/-- The up branch cell. -/ def upCell : Geometry.Position 3 := pt 0 0 1
/-- The down branch cell. -/ def downCell : Geometry.Position 3 := pt 0 0 (-1)
/-- The mode-0 support cell. -/ def supp0Cell : Geometry.Position 3 := pt 0 1 1
/-- The mode-1 support cell. -/ def supp1Cell : Geometry.Position 3 := pt 0 1 (-1)
/-- The entrance cell, in the collar west of the arm. -/
def entranceCell : Geometry.Position 3 := pt (-1) 0 0
/-- Where the entrance glue points, outside the owned region. -/
def entranceOutCell : Geometry.Position 3 := pt (-2) 0 0
/-- Where the up output points. -/ def upOutCell : Geometry.Position 3 := pt 1 0 1
/-- Where the down output points. -/ def downOutCell : Geometry.Position 3 := pt 1 0 (-1)

/-! ## 2. Adjacency, by explicit steps -/

theorem step_arm_up : upCell = Geometry.Position.translate zp.step armCell := by
  funext i; fin_cases i <;>
    simp [upCell, armCell, pt, zp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem step_arm_down : downCell = Geometry.Position.translate zm.step armCell := by
  funext i; fin_cases i <;>
    simp [downCell, armCell, pt, zm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem step_arm_sel : selCell = Geometry.Position.translate yp.step armCell := by
  funext i; fin_cases i <;>
    simp [selCell, armCell, pt, yp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem step_arm_entrance :
    entranceCell = Geometry.Position.translate xm.step armCell := by
  funext i; fin_cases i <;>
    simp [entranceCell, armCell, pt, xm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem step_sel_supp0 : supp0Cell = Geometry.Position.translate zp.step selCell := by
  funext i; fin_cases i <;>
    simp [supp0Cell, selCell, pt, zp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem step_sel_supp1 : supp1Cell = Geometry.Position.translate zm.step selCell := by
  funext i; fin_cases i <;>
    simp [supp1Cell, selCell, pt, zm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-! ## 3. The footprint -/

/-- The designed body: the arm cell and the selector cell. -/
def footprint : Footprint 3 where
  core := {armCell, selCell}

@[simp] theorem footprint_core : footprint.core = {armCell, selCell} := rfl

theorem card_core : footprint.core.card = 2 := by
  have hne : armCell ≠ selCell := by
    intro h
    have := congrFun h 1
    simp [armCell, selCell, pt] at this
  simp [footprint_core, Finset.card_insert_of_notMem, hne]

theorem armCell_mem_core : armCell ∈ footprint.core := by simp
theorem selCell_mem_core : selCell ∈ footprint.core := by simp

/-! ### The four collar cells the gadget actually uses -/

private theorem mem_collar_of_step {q : Geometry.Position 3}
    {p : Geometry.Position 3} (hp : p ∈ footprint.core)
    (e : Geometry.Direction 3) (hstep : q = Geometry.Position.translate e.step p)
    (hne : q ∉ footprint.core) : q ∈ footprint.collar :=
  (footprint.mem_collar_iff q).mpr ⟨⟨p, hp, hstep ▸ Geometry.Adjacent.of_step p e⟩, hne⟩

private theorem notMem_core_of_z {q : Geometry.Position 3} (hz : q 2 ≠ 0) :
    q ∉ footprint.core := by
  simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl) <;> exact hz (by simp [armCell, selCell, pt])

theorem upCell_mem_collar : upCell ∈ footprint.collar :=
  mem_collar_of_step armCell_mem_core zp step_arm_up
    (notMem_core_of_z (by simp [upCell, pt]))

theorem downCell_mem_collar : downCell ∈ footprint.collar :=
  mem_collar_of_step armCell_mem_core zm step_arm_down
    (notMem_core_of_z (by simp [downCell, pt]))

theorem supp0Cell_mem_collar : supp0Cell ∈ footprint.collar :=
  mem_collar_of_step selCell_mem_core zp step_sel_supp0
    (notMem_core_of_z (by simp [supp0Cell, pt]))

theorem supp1Cell_mem_collar : supp1Cell ∈ footprint.collar :=
  mem_collar_of_step selCell_mem_core zm step_sel_supp1
    (notMem_core_of_z (by simp [supp1Cell, pt]))

theorem entranceCell_mem_collar : entranceCell ∈ footprint.collar := by
  exact mem_collar_of_step armCell_mem_core xm step_arm_entrance
    (by
      simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;>
        · have := congrFun h 0
          simp [entranceCell, armCell, selCell, pt] at this)

theorem entranceCell_mem_owned : entranceCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr entranceCell_mem_collar)

theorem upCell_mem_owned : upCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr upCell_mem_collar)
theorem downCell_mem_owned : downCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr downCell_mem_collar)
theorem supp0Cell_mem_owned : supp0Cell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr supp0Cell_mem_collar)
theorem supp1Cell_mem_owned : supp1Cell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inr supp1Cell_mem_collar)
theorem armCell_mem_owned : armCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inl armCell_mem_core)
theorem selCell_mem_owned : selCell ∈ footprint.owned :=
  (footprint.mem_owned_iff _).mpr (Or.inl selCell_mem_core)

/-! ### The two output targets are outside the owned region

This is what makes the declared ports genuinely outward. Both proofs are the
same: a cell with `x = 1` is not in the core, and is not one grid step from
either core cell, because both core cells have `x = 0` and a single step that
changes `x` cannot also change `z`. -/

private theorem notMem_owned_of_x_one_z_ne {q : Geometry.Position 3}
    (hx : q 0 = 1) (hz : q 2 ≠ 0) : q ∉ footprint.owned := by
  rw [footprint.mem_owned_iff]
  push Not
  refine ⟨notMem_core_of_z hz, ?_⟩
  rw [footprint.mem_collar_iff]
  push Not
  intro hadj
  obtain ⟨p, hp, e, hstep⟩ := hadj
  have hpx : p 0 = 0 := by
    simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [armCell, selCell, pt]
  have hpz : p 2 = 0 := by
    simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [armCell, selCell, pt]
  have h0 := congrFun hstep 0
  have h2 := congrFun hstep 2
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient] at h0 h2 <;> omega

/-- A cell two steps west of the `x = 0` plane is outside the owned region: it
is not a core cell, and one grid step from a core cell reaches only
`x` in `{-1, 0, 1}`. -/
theorem entranceOutCell_notMem_owned : entranceOutCell ∉ footprint.owned := by
  rw [footprint.mem_owned_iff]
  push Not
  constructor
  · simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      · have := congrFun h 0
        simp [entranceOutCell, armCell, selCell, pt] at this
  · rw [footprint.mem_collar_iff]
    push Not
    intro hadj
    obtain ⟨p, hp, e, hstep⟩ := hadj
    have hpx : p 0 = 0 := by
      simp only [footprint_core, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [armCell, selCell, pt]
    have h0 := congrFun hstep 0
    have hval : entranceOutCell 0 = -2 := by simp [entranceOutCell, pt]
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Geometry.Position.translate, Geometry.Direction.step,
        Geometry.AxisSign.coefficient] at h0 <;> omega

theorem upOutCell_notMem_owned : upOutCell ∉ footprint.owned :=
  notMem_owned_of_x_one_z_ne (by simp [upOutCell, pt]) (by simp [upOutCell, pt])

theorem downOutCell_notMem_owned : downOutCell ∉ footprint.owned :=
  notMem_owned_of_x_one_z_ne (by simp [downOutCell, pt]) (by simp [downOutCell, pt])

/-! ## 4. The declared ports, and their well-formedness -/

/-- The entrance face, oriented `-x` out of the entrance cell. -/
def entrancePort : Geometry.Face 3 := Geometry.Face.mk entranceCell xm

/-- The up output face and the down output face, both oriented `+x`. -/
def upPort : Geometry.Face 3 := ⟨upCell, xp⟩
/-- The down output face. -/
def downPort : Geometry.Face 3 := ⟨downCell, xp⟩

/-- The declared oriented port faces. -/
def ports : Finset (Geometry.Face 3) := {entrancePort, upPort, downPort}

theorem entrancePort_neighbor : entrancePort.neighbor = entranceOutCell := by
  funext i; fin_cases i <;>
    simp [entrancePort, entranceCell, entranceOutCell, pt, xm,
      Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem entrancePort_mem_outwardFaces :
    entrancePort ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨entranceCell_mem_owned, ?_⟩
  rw [entrancePort_neighbor]
  exact entranceOutCell_notMem_owned

theorem upPort_neighbor : upPort.neighbor = upOutCell := by
  funext i; fin_cases i <;>
    simp [upPort, upCell, upOutCell, pt, xp, Geometry.Face.neighbor,
      Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]

theorem downPort_neighbor : downPort.neighbor = downOutCell := by
  funext i; fin_cases i <;>
    simp [downPort, downCell, downOutCell, pt, xp, Geometry.Face.neighbor,
      Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]

theorem upPort_mem_outwardFaces : upPort ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨upCell_mem_owned, ?_⟩
  rw [upPort_neighbor]
  exact upOutCell_notMem_owned

theorem downPort_mem_outwardFaces : downPort ∈ footprint.outwardFaces := by
  rw [footprint.mem_outwardFaces_iff]
  refine ⟨downCell_mem_owned, ?_⟩
  rw [downPort_neighbor]
  exact downOutCell_notMem_owned

/-- The specification consumed by the the source analysis checker, once an environment mode
is supplied. -/
def spec (E : EnvironmentMode 3 Glue) : Checker.GadgetSpec 3 Glue where
  footprint := footprint
  env := E
  ports := ports

@[simp] theorem spec_footprint (E : EnvironmentMode 3 Glue) :
    (spec E).footprint = footprint := rfl
@[simp] theorem spec_ports (E : EnvironmentMode 3 Glue) :
    (spec E).ports = ports := rfl

/-- **The declared ports really leave the owned region.** Proved, not assumed:
without it a bogus declaration could relabel an internal step as a port
action. -/
theorem spec_portsWellFormed (E : EnvironmentMode 3 Glue) :
    (spec E).PortsWellFormed := by
  intro f hf
  simp only [spec_ports, ports, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact entrancePort_mem_outwardFaces
  · exact upPort_mem_outwardFaces
  · exact downPort_mem_outwardFaces

/-! ## 5. Recorded finite data -/

theorem card_collar : footprint.collar.card = 10 := by decide
theorem card_owned : footprint.owned.card = 12 := by decide
theorem card_escapeRing : footprint.escapeRing.card = 26 := by decide
theorem card_ports : ports.card = 3 := by decide

/-- Cells the mode-0 winner path still needs after its initial state. -/
def reservedWinnerFuture0 : Finset (Geometry.Position 3) := {downCell}

/-- Cells the mode-1 winner path still needs. -/
def reservedWinnerFuture1 : Finset (Geometry.Position 3) := {upCell}

/-- The forbidden region: the first shell outside the owned footprint, which is
what `Footprint.mem_scanned_of_canAttach` makes finite to check.

Port *neighbours* are deliberately **not** excluded from it. `entranceOutCell`,
`upOutCell` and `downOutCell` all lie outside `owned` and are therefore
forbidden to occupy: the primitive exposes glue toward those cells but must
never fill them itself. -/
def forbiddenCells : Finset (Geometry.Position 3) := footprint.escapeRing

end BitReader
end Gadgets
end Tile
