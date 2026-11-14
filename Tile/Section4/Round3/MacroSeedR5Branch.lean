/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.Round3.SeedColumnsTdnGenerated

@[expose] public section


/-!
# P13: the branch-head column templates of the R5 macroseed

In the R5 macroseed (`macroseed.py`, `build`) each residue branch is the column seed
`SeedColumns.seedManifest` of `seed_tdn12.build` (templates `SeedColumnsTdn.templates`,
the even TDN_12 residue), except that its residue-local `SEEDC` at column coordinates
`(-41, -39, 7)` is demoted to an ordinary seed node, the **branch head**, whose parent is
the riser cell below it.  The only change to the
committed templates is therefore one face: the head gains `zm = SEED:zp` (face code `6`,
label `5`), matching the riser's `zp = SEED:zp`.  (`P13-SEED-PLAN.md` §c.2.)

* `branchTemplates`: the committed `templates` with that one face added (`headFix`).
* `branchTemplates_checks : checksB branchTemplates = true`: the eight template checks
  still hold, so every generic `SeedColumns.seedManifest_*` theorem applies (connectivity,
  position `Nodup`, stability).  One `decide +kernel` on the eight constant templates.
* `branchTemplates_bounds`: the coordinate facts the whole-seed disjointness proof uses:
  `-41 ≤ x ≤ 32`, `-39 ≤ y ≤ 25`, `-1 ≤ z ≤ 18`, `z ≠ -14`, and the only cell at
  `(x, y) = (-41, -39)` is the head at `z = 7`.  One `decide +kernel`.
* `head_mem`: the head entry is in every first-column template.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Branch

open Tile.Section4.Round3.SeedColumns

/-- The TDN_12 column templates. -/
abbrev tdnTemplates : Templates := SeedColumnsTdn.templates

/-- Add the branch head's incoming `zm = SEED:zp` face (code `6`). -/
def headFix (e : Entry) : Entry :=
  if e.x = -41 ∧ e.y = -39 ∧ e.z = 7 then { e with c4 := 6 } else e

/-- **The branch-head templates**: the committed templates with the head face added. -/
def branchTemplates : Templates := fun b f l => (tdnTemplates b f l).map headFix

/-- The eight template checks hold for the branch-head templates. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_of_fast (W := SeedColumnsTdn.bridgeWit) (by decide +kernel)

/-- The branch head entry. -/
def headEntry : Entry := ⟨-41, -39, 7, 0, 0, 0, 4, 6, 0, false, 3, false⟩

/-- The root stays at `z = 7`. -/
theorem branchTemplates_rootZ : rootZ branchTemplates = 7 := by decide +kernel

/-- The head is in every first-column template. -/
theorem head_mem : ∀ b l : Bool, headEntry ∈ branchTemplates b true l := by decide +kernel

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- Non-first columns start at `x ≥ -1` (from the checks). -/
theorem branchTemplates_lo : ∀ b l : Bool, ∀ e ∈ branchTemplates b false l, -1 ≤ e.x := by
  decide +kernel

#print axioms branchTemplates_checks
#print axioms head_mem
#print axioms branchTemplates_rootZ
#print axioms branchTemplates_bounds
#print axioms branchTemplates_lo

end Tile.Section4.Round3.MacroSeedR5Branch
