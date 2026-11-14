/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.SharedCenter
import Tile.Gadgets.Primitives.SharedGatewaySelector.Geometry

/-!
# The five states, the same-cell race, and permanent exclusion

The declared start is the system seed itself: hub and entrance, joined by one
`E` bond. From it the run branches, and this module fixes the five states the
certificate will table:

```
                     start
                   /       \
            (g,select0)   (g,select1)      ← the SAME cell g
                 /             \
              sel0             sel1
                |                |
        (out0Cell,out0)   (out1Cell,out1)
                |                |
             done0            done1
```

## What is proved here, and why it is semantics rather than bookkeeping

* Both selectors are legal at the gateway in the *same* state
  (`both_selectors_canAttach_at_gateway`). They are different tile types
  (`select0Tile_ne_select1Tile`), so this is a genuine race and not one tile
  listed twice.
* Placing either one makes the other illegal **forever**
  (`select1_not_canAttach_after_select0` and its mirror). The proof is the
  vacancy clause of `System.CanAttach` together with monotonicity of a
  `PlacementRun`: no aTAM step ever empties a cell, so the gateway stays
  occupied by the winner in every later state of every schedule. No mutex
  predicate is added to the model.
* The converse, `canAttach_attach_of_ne`, records why sharing the gateway is
  the *only* reason the two choices exclude each other: two placements enabled
  at **distinct** cells never exclude each other, because the bond that
  justified the second one survives and its cell stays vacant. This is the
  lemma the split-gateway negative control of `Controls.lean` runs on.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM
open Tile.Checker

/-! ## 1. Distinct cells do not compete

The fact that two placements at *distinct* cells never exclude each other is
about the attachment rule, not about this gadget, so it no longer lives here.
It is `Tile.Gadgets.Competition.canAttach_attach_of_ne` in the parametric
shared-center kernel, and is re-exported below so that the one declaration —
not a wrapper around it — is what `Controls.lean` and everything downstream
use. -/

export Tile.Gadgets.Competition (canAttach_attach_of_ne)

/-! ## 2. The declared start -/

/-- **The declared start**: the seed of the fixed system, and the only state
the certificate declares initial. -/
def startState : selSystem.State := selSystem.seedState

@[simp] theorem startState_val :
    (startState : RawAssembly 3 (GluePort Glue)) = rawSeed := rfl

/-- The declared start uses only the fixed inventory. -/
theorem start_usesOnly :
    UsesOnly selSystem.tileSet (startState : RawAssembly 3 (GluePort Glue)) :=
  rawSeed_usesOnly

/-- The declared start is an assembly. -/
theorem start_isAssembly :
    IsAssembly (startState : RawAssembly 3 (GluePort Glue)) := rawSeed_isAssembly

/-- **The declared start is stable** at the system temperature. -/
theorem start_stable :
    Stable selSystem.temperature selSystem.glue.interactionLaw
      (startState : RawAssembly 3 (GluePort Glue)) := rawSeed_stable

/-- The occupied cells of the start are owned. -/
theorem start_confined :
    ∀ q ∈ (startState : RawAssembly 3 (GluePort Glue)).support,
      q ∈ selSpec.footprint.owned := by
  intro q hq
  rw [startState_val, rawSeed_support] at hq
  simp only [seedCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · exact hubCell_mem_owned
  · exact entranceCell_mem_owned

/-- **The declared start is admissible** for the specification: confined, and
trivially in agreement with the empty environment. -/
theorem admissibleStart :
    AdmissibleInitial selSystem selSpec.footprint selSpec.env startState where
  confined := start_confined
  agrees := EnvironmentMode.free_agrees _

/-! ## 3. The same-cell race -/

/-- Branch 0 may take the gateway. A single-cell, single-tile threshold test:
six directional lookups, not a scan over the inventory or the region. -/
theorem canAttach_select0_start :
    selSystem.CanAttach startState gateCell select0Tile := by decide

/-- Branch 1 may take the **same** gateway, in the **same** state. -/
theorem canAttach_select1_start :
    selSystem.CanAttach startState gateCell select1Tile := by decide

/-- **The non-vacuous same-cell competition.** Two *different* tile types are
simultaneously legal at one vacant cell of one state. Everything the
conflict-classification interface is for is instantiated by this fact. -/
theorem both_selectors_canAttach_at_gateway :
    selSystem.CanAttach startState gateCell select0Tile ∧
      selSystem.CanAttach startState gateCell select1Tile ∧
        select0Tile ≠ select1Tile :=
  ⟨canAttach_select0_start, canAttach_select1_start, select0Tile_ne_select1Tile⟩

/-! ## 4. The four successor states -/

/-- The raw configuration after branch 0 takes the gateway. -/
def sel0Raw : RawAssembly 3 (GluePort Glue) := rawSeed.place gateCell select0Tile
/-- The raw configuration after branch 1 takes the gateway. -/
def sel1Raw : RawAssembly 3 (GluePort Glue) := rawSeed.place gateCell select1Tile
/-- The completed branch-0 configuration. -/
def done0Raw : RawAssembly 3 (GluePort Glue) := sel0Raw.place out0Cell out0Tile
/-- The completed branch-1 configuration. -/
def done1Raw : RawAssembly 3 (GluePort Glue) := sel1Raw.place out1Cell out1Tile

/-- The state in which branch 0 has won the gateway. -/
def sel0State : selSystem.State :=
  ⟨sel0Raw, by
    simpa only [selSystem.attachState_val, startState_val, sel0Raw] using
      (selSystem.attachState startState gateCell select0Tile
        canAttach_select0_start).2⟩

/-- The state in which branch 1 has won the gateway. -/
def sel1State : selSystem.State :=
  ⟨sel1Raw, by
    simpa only [selSystem.attachState_val, startState_val, sel1Raw] using
      (selSystem.attachState startState gateCell select1Tile
        canAttach_select1_start).2⟩

@[simp] theorem sel0State_val :
    (sel0State : RawAssembly 3 (GluePort Glue)) = sel0Raw := rfl
@[simp] theorem sel1State_val :
    (sel1State : RawAssembly 3 (GluePort Glue)) = sel1Raw := rfl

theorem attach_eq_sel0 (h : selSystem.CanAttach startState gateCell select0Tile) :
    selSystem.attachState startState gateCell select0Tile h = sel0State := by
  apply Subtype.ext
  rw [selSystem.attachState_val, startState_val]
  rfl

theorem attach_eq_sel1 (h : selSystem.CanAttach startState gateCell select1Tile) :
    selSystem.attachState startState gateCell select1Tile h = sel1State := by
  apply Subtype.ext
  rw [selSystem.attachState_val, startState_val]
  rfl

/-- Branch 0's continuation is legal once branch 0 holds the gateway. -/
theorem canAttach_out0_sel0 :
    selSystem.CanAttach sel0State out0Cell out0Tile := by decide

/-- Branch 1's continuation. -/
theorem canAttach_out1_sel1 :
    selSystem.CanAttach sel1State out1Cell out1Tile := by decide

/-- The completed branch-0 state. -/
def done0State : selSystem.State :=
  ⟨done0Raw, by
    simpa only [selSystem.attachState_val, sel0State_val, done0Raw] using
      (selSystem.attachState sel0State out0Cell out0Tile canAttach_out0_sel0).2⟩

/-- The completed branch-1 state. -/
def done1State : selSystem.State :=
  ⟨done1Raw, by
    simpa only [selSystem.attachState_val, sel1State_val, done1Raw] using
      (selSystem.attachState sel1State out1Cell out1Tile canAttach_out1_sel1).2⟩

@[simp] theorem done0State_val :
    (done0State : RawAssembly 3 (GluePort Glue)) = done0Raw := rfl
@[simp] theorem done1State_val :
    (done1State : RawAssembly 3 (GluePort Glue)) = done1Raw := rfl

theorem attach_eq_done0 (h : selSystem.CanAttach sel0State out0Cell out0Tile) :
    selSystem.attachState sel0State out0Cell out0Tile h = done0State := by
  apply Subtype.ext
  rw [selSystem.attachState_val, sel0State_val]
  rfl

theorem attach_eq_done1 (h : selSystem.CanAttach sel1State out1Cell out1Tile) :
    selSystem.attachState sel1State out1Cell out1Tile h = done1State := by
  apply Subtype.ext
  rw [selSystem.attachState_val, sel1State_val]
  rfl

/-! ## 5. Occupancy of the five states

Each lemma reads a configuration in the only direction the structural candidate
arguments need: *if a cell is occupied, here is the finite list of what it can
be*. Everything in `Candidates.lean` is a consequence of these five together
with the glue table. -/

theorem rawSeed_eq_some {q : Geometry.Position 3}
    {nb : TileType 3 (GluePort Glue)} (h : rawSeed q = some nb) :
    (q = hubCell ∧ nb = hubTile) ∨ (q = entranceCell ∧ nb = entranceTile) := by
  unfold rawSeed at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem sel0Raw_eq_some {q : Geometry.Position 3}
    {nb : TileType 3 (GluePort Glue)} (h : sel0Raw q = some nb) :
    (q = gateCell ∧ nb = select0Tile) ∨ (q = hubCell ∧ nb = hubTile) ∨
      (q = entranceCell ∧ nb = entranceTile) := by
  unfold sel0Raw Configuration.place at h
  split_ifs at h with hg
  · exact Or.inl ⟨hg, (Option.some.inj h).symm⟩
  · exact Or.inr (rawSeed_eq_some h)

theorem sel1Raw_eq_some {q : Geometry.Position 3}
    {nb : TileType 3 (GluePort Glue)} (h : sel1Raw q = some nb) :
    (q = gateCell ∧ nb = select1Tile) ∨ (q = hubCell ∧ nb = hubTile) ∨
      (q = entranceCell ∧ nb = entranceTile) := by
  unfold sel1Raw Configuration.place at h
  split_ifs at h with hg
  · exact Or.inl ⟨hg, (Option.some.inj h).symm⟩
  · exact Or.inr (rawSeed_eq_some h)

theorem done0Raw_eq_some {q : Geometry.Position 3}
    {nb : TileType 3 (GluePort Glue)} (h : done0Raw q = some nb) :
    (q = out0Cell ∧ nb = out0Tile) ∨ (q = gateCell ∧ nb = select0Tile) ∨
      (q = hubCell ∧ nb = hubTile) ∨ (q = entranceCell ∧ nb = entranceTile) := by
  unfold done0Raw Configuration.place at h
  split_ifs at h with ho
  · exact Or.inl ⟨ho, (Option.some.inj h).symm⟩
  · exact Or.inr (sel0Raw_eq_some h)

theorem done1Raw_eq_some {q : Geometry.Position 3}
    {nb : TileType 3 (GluePort Glue)} (h : done1Raw q = some nb) :
    (q = out1Cell ∧ nb = out1Tile) ∨ (q = gateCell ∧ nb = select1Tile) ∨
      (q = hubCell ∧ nb = hubTile) ∨ (q = entranceCell ∧ nb = entranceTile) := by
  unfold done1Raw Configuration.place at h
  split_ifs at h with ho
  · exact Or.inl ⟨ho, (Option.some.inj h).symm⟩
  · exact Or.inr (sel1Raw_eq_some h)

/-! ### The occupancy values the abstraction reads -/

@[simp] theorem rawSeed_gate : rawSeed gateCell = none := by
  simp [rawSeed]
@[simp] theorem rawSeed_out0 : rawSeed out0Cell = none := by
  simp [rawSeed]
@[simp] theorem rawSeed_out1 : rawSeed out1Cell = none := by
  simp [rawSeed]

@[simp] theorem sel0Raw_gate : sel0Raw gateCell = some select0Tile := by
  simp [sel0Raw, Configuration.place]
@[simp] theorem sel0Raw_out0 : sel0Raw out0Cell = none := by
  simp [sel0Raw, Configuration.place]
@[simp] theorem sel0Raw_out1 : sel0Raw out1Cell = none := by
  simp [sel0Raw, Configuration.place]

@[simp] theorem sel1Raw_gate : sel1Raw gateCell = some select1Tile := by
  simp [sel1Raw, Configuration.place]
@[simp] theorem sel1Raw_out0 : sel1Raw out0Cell = none := by
  simp [sel1Raw, Configuration.place]
@[simp] theorem sel1Raw_out1 : sel1Raw out1Cell = none := by
  simp [sel1Raw, Configuration.place]

@[simp] theorem done0Raw_gate : done0Raw gateCell = some select0Tile := by
  simp [done0Raw, Configuration.place, out0Cell_ne_gateCell.symm]
@[simp] theorem done0Raw_out0 : done0Raw out0Cell = some out0Tile := by
  simp [done0Raw, Configuration.place]
@[simp] theorem done0Raw_out1 : done0Raw out1Cell = none := by
  simp [done0Raw, Configuration.place]

@[simp] theorem done1Raw_gate : done1Raw gateCell = some select1Tile := by
  simp [done1Raw, Configuration.place, out1Cell_ne_gateCell.symm]
@[simp] theorem done1Raw_out0 : done1Raw out0Cell = none := by
  simp [done1Raw, Configuration.place, out1Cell_ne_out0Cell.symm]
@[simp] theorem done1Raw_out1 : done1Raw out1Cell = some out1Tile := by
  simp [done1Raw, Configuration.place]

/-! ### The two seed cells stay occupied in every state

Every later state is a `place` extension of the seed, so the hub and the
entrance keep their tiles. These are the facts that kill, by vacancy, the
spurious face matches at already-filled cells. -/

@[simp] theorem sel0Raw_hub : sel0Raw hubCell = some hubTile := by
  simp [sel0Raw, Configuration.place, gateCell_ne_hubCell.symm]
@[simp] theorem sel0Raw_entrance : sel0Raw entranceCell = some entranceTile := by
  simp [sel0Raw, Configuration.place, gateCell_ne_entranceCell.symm]
@[simp] theorem sel1Raw_hub : sel1Raw hubCell = some hubTile := by
  simp [sel1Raw, Configuration.place, gateCell_ne_hubCell.symm]
@[simp] theorem sel1Raw_entrance : sel1Raw entranceCell = some entranceTile := by
  simp [sel1Raw, Configuration.place, gateCell_ne_entranceCell.symm]
@[simp] theorem done0Raw_hub : done0Raw hubCell = some hubTile := by
  simp [done0Raw, Configuration.place, out0Cell_ne_hubCell.symm]
@[simp] theorem done0Raw_entrance :
    done0Raw entranceCell = some entranceTile := by
  simp [done0Raw, Configuration.place, out0Cell_ne_entranceCell.symm]
@[simp] theorem done1Raw_hub : done1Raw hubCell = some hubTile := by
  simp [done1Raw, Configuration.place, out1Cell_ne_hubCell.symm]
@[simp] theorem done1Raw_entrance :
    done1Raw entranceCell = some entranceTile := by
  simp [done1Raw, Configuration.place, out1Cell_ne_entranceCell.symm]

/-! ## 6. Permanent exclusion of the loser

`System.CanAttach` demands `Configuration.Vacant`, and a `PlacementRun` only
ever adds cells. So the winner's occupancy of the gateway is not merely
inconvenient for the loser at the next state — it is fatal at every state of
every schedule. -/

/-- The winner's tile is still at the gateway after any finite run. -/
theorem gate_value_of_run {st : selSystem.State}
    {t : TileType 3 (GluePort Glue)}
    (hst : (st : RawAssembly 3 (GluePort Glue)) gateCell = some t)
    {finish : selSystem.State} {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun st ps finish) :
    (finish : RawAssembly 3 (GluePort Glue)) gateCell = some t :=
  System.PlacementRun.isSubconfiguration selSystem run gateCell t hst

/-- No tile at all can be attached at an occupied gateway. -/
theorem not_canAttach_gate_of_occupied {st : selSystem.State}
    {t u : TileType 3 (GluePort Glue)}
    (hst : (st : RawAssembly 3 (GluePort Glue)) gateCell = some t) :
    ¬ selSystem.CanAttach st gateCell u := by
  rintro ⟨-, hvac, -⟩
  unfold Configuration.Vacant at hvac
  rw [hst] at hvac
  exact absurd hvac (by simp)

/-- **Branch 1 has permanently lost, once branch 0 holds the gateway.** Not at
the next state only: at the end of every finite schedule out of `sel0State`. -/
theorem select1_not_canAttach_after_select0 {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun sel0State ps finish) :
    ¬ selSystem.CanAttach finish gateCell select1Tile :=
  not_canAttach_gate_of_occupied
    (gate_value_of_run (t := select0Tile) (by simp) run)

/-- **The mirror: branch 0 has permanently lost once branch 1 holds the
gateway.** -/
theorem select0_not_canAttach_after_select1 {finish : selSystem.State}
    {ps : List selSystem.Placement}
    (run : selSystem.PlacementRun sel1State ps finish) :
    ¬ selSystem.CanAttach finish gateCell select0Tile :=
  not_canAttach_gate_of_occupied
    (gate_value_of_run (t := select1Tile) (by simp) run)

/-- The immediate one-step form, for readers who want the exclusion without a
run: nothing can be placed at the gateway of `sel0State`. -/
theorem nothing_canAttach_gate_sel0 (u : TileType 3 (GluePort Glue)) :
    ¬ selSystem.CanAttach sel0State gateCell u :=
  not_canAttach_gate_of_occupied (t := select0Tile) (by simp)

/-- The mirror. -/
theorem nothing_canAttach_gate_sel1 (u : TileType 3 (GluePort Glue)) :
    ¬ selSystem.CanAttach sel1State gateCell u :=
  not_canAttach_gate_of_occupied (t := select1Tile) (by simp)

end SharedGatewaySelector
end Gadgets
end Tile
