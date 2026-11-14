/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.AmbientReplay

@[expose] public section


/-!
# A chronology from its steps

Every chronology interface in the Section 4 construction now asks for the same
thing: a list of positions and tiles, and a proof that the list is a
`PlacementRun`.  The list is written down once, statically; the run is what has
to be proved.  `PlacementRun` is an inductive whose `cons` carries the state
*after* the step, so proving one by hand means naming every intermediate state.

This file removes that.  `PlacementRun.exists_of_steps` asks only for the
attachment at each cut of the list, against whatever state the prefix reached;
it never asks for the state to be named.  `final_unique` is what makes that
sound -- the prefix determines its endpoint -- so quantifying over the endpoint
costs nothing.

`PlacementRun.exists_of_localSteps` is the form a concrete chronology uses.  At
each cut it hands over exactly two facts about the prefix state, and they are
the only two there are: the earlier placements are present with their tiles
(`value_of_mem`), and every other cell still reads as it did at the start
(`eq_of_not_placed`).  So a chronology is checked one cell at a time against a
description of the assembly that the placement list alone determines.

`System.canAttach_of_singleSide` is the last step of each such check.  At the
paper's temperature one neighbour is the whole threshold, so a growth front only
ever has to name the cell it is growing from.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

namespace System

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **One neighbour is enough.**  Inventory, vacancy, and a single side that
already reaches the temperature. -/
theorem canAttach_of_singleSide (S : System d Label) (before : S.State)
    (p : Position d) (tile : TileType d (GluePort Label))
    (hmem : tile ∈ S.tileSet)
    (hvacant : Configuration.Vacant before.1 p)
    (hside : SingleSideSufficient S.temperature S.glue.interactionLaw
      before.1 p tile) :
    S.CanAttach before p tile :=
  ⟨hmem, enabledAt_of_singleSideSufficient hvacant hside⟩

namespace PlacementRun

variable {S : System d Label}

/-- **A run from its cuts.**  Each placement is justified against whatever state
the placements before it reached; no intermediate state is ever named. -/
theorem exists_of_steps (start : S.State) (placements : List S.Placement)
    (h : ∀ (pre : List S.Placement) (pl : S.Placement) (post : List S.Placement),
      placements = pre ++ pl :: post →
      ∀ st : S.State, S.PlacementRun start pre st →
        S.CanAttach st pl.position pl.tile) :
    ∃ finish : S.State, S.PlacementRun start placements finish := by
  induction placements generalizing start with
  | nil => exact ⟨start, .nil _⟩
  | cons pl rest ih =>
      have hattach : S.CanAttach start pl.position pl.tile :=
        h [] pl rest rfl start (.nil _)
      obtain ⟨finish, run⟩ :=
        ih (S.attachState start pl.position pl.tile hattach)
          (fun pre pl' post hsplit st run' =>
            h (pl :: pre) pl' post (by rw [hsplit]; rfl) st
              (PlacementRun.cons hattach run'))
      exact ⟨finish, PlacementRun.cons hattach run⟩

/-- **A run from its cuts, described cell by cell.**  The prefix state is given
by the two facts the placement list determines: the earlier cells hold their
tiles, every other cell is untouched. -/
theorem exists_of_localSteps (start : S.State) (placements : List S.Placement)
    (h : ∀ (pre : List S.Placement) (pl : S.Placement) (post : List S.Placement),
      placements = pre ++ pl :: post →
      ∀ st : S.State,
        (∀ earlier ∈ pre, st.1 earlier.position = some earlier.tile) →
        (∀ q : Position d, (∀ earlier ∈ pre, earlier.position ≠ q) →
          st.1 q = start.1 q) →
        S.CanAttach st pl.position pl.tile) :
    ∃ finish : S.State, S.PlacementRun start placements finish :=
  exists_of_steps start placements fun pre pl post hsplit st run =>
    h pre pl post hsplit st
      (fun _ hearlier => run.value_of_mem hearlier)
      (fun _ hq => run.eq_of_not_placed hq)

end PlacementRun

end System

end ATAM
end Tile

namespace Tile.ATAM.System
#check canAttach_of_singleSide
#check PlacementRun.exists_of_steps
#check PlacementRun.exists_of_localSteps
end Tile.ATAM.System
