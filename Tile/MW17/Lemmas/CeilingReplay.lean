/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.M2Core
import Tile.MW17.Definitions.Def_Tile_ATAM_FiniteRun_r3
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
the source analysis: compatible merge of an arbitrary genuine finite placement history.

No temperature-one assumption is needed for this mechanical lemma: attachment
strength is monotone under immutable extension at any positive temperature.
This does NOT prove the historical MW17 blocker or any decoder statement.
-/

namespace MW17

open Tile Tile.ATAM

universe u

variable {d : ℕ} {Label : Type u} [DecidableEq Label]

/--
Replay every genuine event of a branching finite PlacementRun into a larger
legal ambient state, using a fixed raw ceiling containing the whole source
history. An ambient resident holding the prescribed complete tile is SKIPPED;
only an ambient vacancy produces a genuine CanAttach/OneStep.

The output is both below the fixed ceiling and above the source-history
finish. The ceiling is not required to be a legal state.
-/
theorem finite_history_replay_below
    (S : System d Label)
    (ceiling : RawAssembly d (GluePort Label))
    {start finish : S.State}
    {placements : List S.Placement}
    (history : S.PlacementRun start placements finish) :
    ∀ (ambient : S.State),
      Configuration.IsSubconfiguration start.1 ambient.1 →
      Configuration.IsSubconfiguration ambient.1 ceiling →
      Configuration.IsSubconfiguration finish.1 ceiling →
      ∃ delta : S.State,
        S.FiniteProduces ambient delta ∧
        Configuration.IsSubconfiguration finish.1 delta.1 ∧
        Configuration.IsSubconfiguration delta.1 ceiling := by
  induction history with
  | nil =>
      intro ambient hstart hambient _hfinish
      exact ⟨ambient, Relation.ReflTransGen.refl, hstart, hambient⟩
  | @cons before finish placement rest enabled tail ih =>
      intro ambient hbeforeAmbient hambientCeiling hfinishCeiling

      -- The actual next source state is contained in the actual final
      -- source state, hence in the fixed raw ceiling.
      have hnextFinish :
          Configuration.IsSubconfiguration
            (S.attachState before placement.position placement.tile enabled).1
            finish.1 :=
        tail.isSubconfiguration S
      have hnextCeiling :
          Configuration.IsSubconfiguration
            (S.attachState before placement.position placement.tile enabled).1
            ceiling :=
        hnextFinish.trans hfinishCeiling
      have hnextCell :
          (S.attachState before placement.position placement.tile enabled).1
              placement.position = some placement.tile := by
        rw [S.attachState_val]
        exact Configuration.place_same before.1
          placement.position placement.tile
      have hceilingCell :
          ceiling placement.position = some placement.tile :=
        hnextCeiling placement.position placement.tile hnextCell

      -- Inspect the complete physical resident, not just a glue or type
      -- projection. Both cases are exhaustive for Option full tile types.
      cases hcell : ambient.1 placement.position with
      | none =>
          -- VACANT: the original enabled placement remains enabled, since
          -- the full original source state survives in ambient.
          have htransport :
              S.CanAttach ambient placement.position placement.tile := by
            exact ⟨enabled.1,
              EnabledAt.mono enabled.2 hbeforeAmbient hcell⟩

          have hnextAmbient :
              Configuration.IsSubconfiguration
                (S.attachState before placement.position
                  placement.tile enabled).1
                (S.attachState ambient placement.position
                  placement.tile htransport).1 := by
            rw [S.attachState_val, S.attachState_val]
            exact Configuration.IsSubconfiguration.place
              hbeforeAmbient placement.position placement.tile

          have hnewCeiling :
              Configuration.IsSubconfiguration
                (S.attachState ambient placement.position
                  placement.tile htransport).1 ceiling := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hambientCeiling placement.position placement.tile hceilingCell

          obtain ⟨delta, hremaining, hfinishDelta, hdeltaCeiling⟩ :=
            ih (S.attachState ambient placement.position
                  placement.tile htransport)
              hnextAmbient hnewCeiling hfinishCeiling
          refine ⟨delta, ?_, hfinishDelta, hdeltaCeiling⟩
          exact
            (Relation.ReflTransGen.single
              (S.canAttach_oneStep ambient placement.position
                placement.tile htransport)).trans hremaining

      | some old =>
          -- OCCUPIED: the ceiling fixes the complete tile identity. A
          -- different resident is impossible, so this event is a SKIP,
          -- never an overwritten tile and never a fictitious OneStep.
          have holdCeiling :
              ceiling placement.position = some old :=
            hambientCeiling placement.position old hcell
          have hsameType : old = placement.tile :=
            Configuration.value_unique holdCeiling hceilingCell
          have hcurrentTile :
              ambient.1 placement.position = some placement.tile := by
            simpa only [hsameType] using hcell

          have hnextAmbient :
              Configuration.IsSubconfiguration
                (S.attachState before placement.position
                  placement.tile enabled).1 ambient.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hbeforeAmbient placement.position placement.tile hcurrentTile

          -- No step is charged for this equal-resident skip.
          exact ih ambient hnextAmbient
            hambientCeiling hfinishCeiling


end MW17

#print axioms MW17.finite_history_replay_below
