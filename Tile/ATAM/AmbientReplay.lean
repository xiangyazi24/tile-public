/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.AttachmentMonotone
public import Tile.ATAM.InventoryReplay

@[expose] public section


/-!
# A chronology replays inside a bigger assembly

`AttachmentMonotone.enabledAt_mono` is the one-step fact: nothing can wait, so a
tile that could go in can still go in for as long as its cell is free.  Only
vacancy is lost by growing, never strength.

This file is the chronological consequence, and it is the shape a construction
needs.  Every finite run the tree builds is a `PlacementRun`: an explicit list of
positions and tiles.  Those runs are always built in the smallest system that
carries them -- a fixture with its own seed -- and then have to be exhibited
inside the compiled system, where the same cells sit in a much larger assembly
that is occupied all around them.

The existing transport routes do not do that.  `System.extendInventory` adds
tile types but keeps the seed; `SystemRelabeling` requires the target's seed to
be exactly the relabelled source seed.  Both transport a run from a seed to a
seed.  What is needed is a run replayed from an arbitrary already-reached state.

`PlacementRun.replay` is that, and its hypothesis is as small as the one-step
fact allows: the ambient assembly contains the one the run starts from, and
every cell the run writes is still free in it.  Nothing is asked about what the
ambient assembly holds anywhere else, because nothing needs to be: extra
neighbours can only add bond strength.

The vacancy hypothesis is stated at the *initial* ambient state, not at each
intermediate one, which is what makes it checkable against a static placement
list.  `PlacementRun.vacant_of_mem` is what lets the induction get away with it:
a run's own cells are free when it starts, so the cells it writes are pairwise
distinct and the ones still ahead are untouched by the ones behind.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System
namespace PlacementRun

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label}

/-- **A run's own cells are free when it starts.** -/
theorem vacant_of_mem {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    Configuration.Vacant before.1 placement.position := by
  induction run with
  | nil st => exact absurd hmem (List.not_mem_nil)
  | @cons b f pl rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact enabled.2.1
      · have hafter : Configuration.place b.1 pl.position pl.tile
            placement.position = none := by
          have h := ih hrest
          rw [S.attachState_val] at h
          exact h
        by_cases hEq : placement.position = pl.position
        · rw [hEq, Configuration.place_same b.1 pl.position pl.tile] at hafter
          exact absurd hafter (Option.some_ne_none _)
        · show b.1 placement.position = none
          rwa [Configuration.place_of_ne b.1 pl.tile hEq] at hafter

/-- **A run leaves alone every cell it does not write.** -/
theorem eq_of_not_placed {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Position d}
    (hp : ∀ placement ∈ placements, placement.position ≠ p) :
    finish.1 p = before.1 p := by
  induction run with
  | nil st => rfl
  | @cons b f pl rest enabled tail ih =>
      have hhead : pl.position ≠ p := hp pl (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ placement ∈ rest, placement.position ≠ p :=
        fun placement hplacement =>
          hp placement (List.mem_cons.mpr (Or.inr hplacement))
      rw [ih htail, S.attachState_val,
        Configuration.place_of_ne b.1 pl.tile (Ne.symm hhead)]

/-- **A run's own cells hold exactly what it put there.**  A `PlacementRun`
cannot overwrite: every placement needs a vacant cell, so a cell written once is
never written again, and the value survives to the end. -/
theorem value_of_mem {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    finish.1 placement.position = some placement.tile := by
  induction run with
  | nil st => exact absurd hmem (List.not_mem_nil)
  | @cons b f pl rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hne : ∀ later ∈ rest, later.position ≠ placement.position := by
          intro later hlater hEq
          have hv : Configuration.place b.1 placement.position placement.tile
              later.position = none := by
            have h := tail.vacant_of_mem hlater
            rw [S.attachState_val] at h
            exact h
          rw [hEq, Configuration.place_same b.1 placement.position
            placement.tile] at hv
          exact Option.some_ne_none _ hv
        rw [tail.eq_of_not_placed hne, S.attachState_val,
          Configuration.place_same b.1 placement.position placement.tile]
      · exact ih hrest

/-- **A chronology replays inside a bigger assembly.**  The ambient state
contains the one the run starts from, and every cell the run writes is still
free in it; then the same list of placements is a genuine run there, and its
endpoint still contains the original endpoint.

Nothing is asked about the rest of the ambient assembly.  By
`AttachmentMonotone.enabledAt_mono` extra neighbours can only add strength, so
the only thing growth can cost is vacancy, and vacancy is exactly what the
hypothesis supplies. -/
theorem replay {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (ambient : S.State)
    (hsub : Configuration.IsSubconfiguration before.1 ambient.1)
    (hvac : ∀ placement ∈ placements,
      Configuration.Vacant ambient.1 placement.position) :
    ∃ ambientFinish : S.State,
      S.PlacementRun ambient placements ambientFinish ∧
        Configuration.IsSubconfiguration finish.1 ambientFinish.1 := by
  induction run generalizing ambient with
  | nil st => exact ⟨ambient, PlacementRun.nil ambient, hsub⟩
  | @cons b f pl rest enabled tail ih =>
      have hhead : Configuration.Vacant ambient.1 pl.position :=
        hvac pl (List.mem_cons.mpr (Or.inl rfl))
      have hattach : S.CanAttach ambient pl.position pl.tile :=
        ⟨enabled.1, enabledAt_mono hsub hhead enabled.2⟩
      have hsub' : Configuration.IsSubconfiguration
          (S.attachState b pl.position pl.tile enabled).1
          (S.attachState ambient pl.position pl.tile hattach).1 := by
        rw [S.attachState_val, S.attachState_val]
        intro q a hq
        by_cases hEq : q = pl.position
        · subst hEq
          rw [Configuration.place_same b.1 pl.position pl.tile] at hq
          rw [Configuration.place_same ambient.1 pl.position pl.tile]
          exact hq
        · rw [Configuration.place_of_ne b.1 pl.tile hEq] at hq
          rw [Configuration.place_of_ne ambient.1 pl.tile hEq]
          exact hsub q a hq
      have hvac' : ∀ placement ∈ rest,
          Configuration.Vacant
            (S.attachState ambient pl.position pl.tile hattach).1
            placement.position := by
        intro placement hplacement
        have hne : placement.position ≠ pl.position := by
          intro hEq
          have hv : Configuration.place b.1 pl.position pl.tile
              placement.position = none := by
            have h := tail.vacant_of_mem hplacement
            rw [S.attachState_val] at h
            exact h
          rw [hEq, Configuration.place_same b.1 pl.position pl.tile] at hv
          exact Option.some_ne_none _ hv
        have hgoal : Configuration.Vacant
            (Configuration.place ambient.1 pl.position pl.tile)
            placement.position := by
          show Configuration.place ambient.1 pl.position pl.tile
            placement.position = none
          rw [Configuration.place_of_ne ambient.1 pl.tile hne]
          exact hvac placement (List.mem_cons.mpr (Or.inr hplacement))
        rw [S.attachState_val]
        exact hgoal
      obtain ⟨ambientFinish, hrun, hfinal⟩ := ih _ hsub' hvac'
      exact ⟨ambientFinish, PlacementRun.cons hattach hrun, hfinal⟩

/-- **The same, read as a finite production.** -/
theorem exists_finiteProduces_of_replay {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (ambient : S.State)
    (hsub : Configuration.IsSubconfiguration before.1 ambient.1)
    (hvac : ∀ placement ∈ placements,
      Configuration.Vacant ambient.1 placement.position) :
    ∃ ambientFinish : S.State,
      S.FiniteProduces ambient ambientFinish ∧
        Configuration.IsSubconfiguration finish.1 ambientFinish.1 := by
  obtain ⟨ambientFinish, hrun, hfinal⟩ := run.replay ambient hsub hvac
  exact ⟨ambientFinish, System.PlacementRun.toFiniteProduces S hrun, hfinal⟩

/-- **A chronology replays inside a bigger assembly of a different system.**
The cross-system form.  `InventoryReplay.replay_same_raw` already transports an
exact placement list between systems, but only from a state whose raw assembly
is *equal* to the source's.  This is the same transport from a state that merely
*contains* it, which is the situation a fixture run faces when it is exhibited
inside a compiled system.

The three physical hypotheses are the usual ones -- the interaction law agrees,
the temperature agrees, and the target stocks every tile the list uses -- and
the two geometric ones are those of the same-system form. -/
theorem replayAcross {S T : System d Label}
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (ambient : T.State)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hstock : ∀ placement ∈ placements, placement.tile ∈ T.tileSet)
    (hsub : Configuration.IsSubconfiguration before.1 ambient.1)
    (hvac : ∀ placement ∈ placements,
      Configuration.Vacant ambient.1 placement.position) :
    ∃ ambientFinish : T.State,
      T.PlacementRun ambient (placements.map (replayPlacement T)) ambientFinish ∧
        Configuration.IsSubconfiguration finish.1 ambientFinish.1 := by
  induction run generalizing ambient with
  | nil st => exact ⟨ambient, by simpa using PlacementRun.nil ambient, hsub⟩
  | @cons b f pl rest enabled tail ih =>
      have hhead : Configuration.Vacant ambient.1 pl.position :=
        hvac pl (List.mem_cons.mpr (Or.inl rfl))
      have henabled : EnabledAt T.temperature T.glue.interactionLaw
          ambient.1 pl.position pl.tile := by
        rw [hlaw, htemperature]
        exact enabledAt_mono hsub hhead enabled.2
      have hattach : T.CanAttach ambient pl.position pl.tile :=
        ⟨hstock pl (List.mem_cons.mpr (Or.inl rfl)), henabled⟩
      have hsub' : Configuration.IsSubconfiguration
          (S.attachState b pl.position pl.tile enabled).1
          (T.attachState ambient pl.position pl.tile hattach).1 := by
        rw [S.attachState_val, T.attachState_val]
        intro q a hq
        by_cases hEq : q = pl.position
        · subst hEq
          rw [Configuration.place_same b.1 pl.position pl.tile] at hq
          rw [Configuration.place_same ambient.1 pl.position pl.tile]
          exact hq
        · rw [Configuration.place_of_ne b.1 pl.tile hEq] at hq
          rw [Configuration.place_of_ne ambient.1 pl.tile hEq]
          exact hsub q a hq
      have hvac' : ∀ placement ∈ rest,
          Configuration.Vacant
            (T.attachState ambient pl.position pl.tile hattach).1
            placement.position := by
        intro placement hplacement
        have hne : placement.position ≠ pl.position := by
          intro hEq
          have hv : Configuration.place b.1 pl.position pl.tile
              placement.position = none := by
            have h := tail.vacant_of_mem hplacement
            rw [S.attachState_val] at h
            exact h
          rw [hEq, Configuration.place_same b.1 pl.position pl.tile] at hv
          exact Option.some_ne_none _ hv
        have hgoal : Configuration.Vacant
            (Configuration.place ambient.1 pl.position pl.tile)
            placement.position := by
          show Configuration.place ambient.1 pl.position pl.tile
            placement.position = none
          rw [Configuration.place_of_ne ambient.1 pl.tile hne]
          exact hvac placement (List.mem_cons.mpr (Or.inr hplacement))
        rw [T.attachState_val]
        exact hgoal
      obtain ⟨ambientFinish, hrun, hfinal⟩ :=
        ih _ (fun placement hplacement =>
          hstock placement (List.mem_cons.mpr (Or.inr hplacement)))
          hsub' hvac'
      exact ⟨ambientFinish, by
        simpa using PlacementRun.cons (S := T) hattach hrun, hfinal⟩

end PlacementRun
end System
end ATAM
end Tile

namespace Tile.ATAM.System.PlacementRun
#check vacant_of_mem
#check replay
#check exists_finiteProduces_of_replay
#check eq_of_not_placed
#check value_of_mem
#check replayAcross
end Tile.ATAM.System.PlacementRun
