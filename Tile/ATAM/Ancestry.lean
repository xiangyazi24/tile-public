/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Connectivity
public import Tile.ATAM.System

@[expose] public section


/-!
# Temperature-one birth parents and seed-rooted paths

Every standard aTAM step adds one tile.  At temperature one, the local
attachment theorem selects a positive side, so the neighbor on that side was
already occupied before the step.  Iterating this strictly earlier-parent fact
gives every produced tile a finite positive-bond path back to the fixed seed.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every occupied cell is connected by positive bonds to some cell of the
fixed seed.  The restricted relation records that every intermediate vertex is
actually occupied in the final assembly. -/
def SeedBondReachable (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ ⦃p⦄, p ∈ assembly.support →
    ∃ root, root ∈ S.seed.support ∧
      Relation.ReflTransGen
        (Geometry.RestrictedEdge
          (Bonded S.glue.interactionLaw assembly) assembly.support)
        root p

/-- The path form of `SeedBondReachable`, using Mathlib's loop-erased graph
paths.  This is the formal counterpart of drawing a simple path from a tile
back to the seed. -/
def SeedBondPath (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ ⦃p⦄, p ∈ assembly.support →
    ∃ root, root ∈ S.seed.support ∧
      Nonempty ((bindingGraph S.glue.interactionLaw assembly).Path root p)

/-- One temperature-one step has an earlier positive-bond parent.  The child
is fresh, the parent belongs to the predecessor, and the successor support is
exactly the predecessor support plus that child. -/
theorem OneStep.exists_earlier_positive_parent (S : System d Label)
    (htemperature : S.TemperatureOne) {before after : S.State}
    (hstep : S.OneStep before after) :
    ∃ child parent,
      Configuration.Vacant before.1 child ∧
        parent ∈ before.1.support ∧
          after.1.support = Set.insert child before.1.support ∧
            Bonded S.glue.interactionLaw after.1 parent child := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hstep with
    ⟨child, tile, hattach, rfl⟩
  have henabled :
      EnabledAt 1 S.glue.interactionLaw before.1 child tile := by
    change S.temperature = 1 at htemperature
    simpa only [htemperature] using hattach.2
  rcases (enabledAt_one_iff S.glue.interactionLaw before.1 child tile).mp
      henabled with ⟨hfree, direction, hpositive⟩
  rcases exists_neighbor_of_contribution_pos hpositive with
    ⟨parentTile, hparentTile⟩
  let parent := Geometry.Position.translate direction.step child
  have hparent : parent ∈ before.1.support := by
    simp [parent, Configuration.support, hparentTile]
  have hface : PositiveBond S.glue.interactionLaw
      (before.1.place child tile) (Geometry.Face.based child direction) := by
    unfold PositiveBond
    rw [faceStrength_place_at]
    exact hpositive
  have hbonded : Bonded S.glue.interactionLaw
      (before.1.place child tile) parent child := by
    apply Bonded.symm
    exact ⟨Geometry.Face.based child direction, rfl, rfl, hface⟩
  refine ⟨child, parent, hfree, hparent, ?_, ?_⟩
  · rw [S.attachState_val]
    exact Configuration.support_place before.1 child tile
  · rw [S.attachState_val]
    exact hbonded

/-- Seed reachability is preserved by a temperature-one step.  Old paths
embed by configuration monotonicity; the new child appends its earlier-parent
edge to the parent's old path. -/
theorem SeedBondReachable.oneStep (S : System d Label)
    (htemperature : S.TemperatureOne) {before after : S.State}
    (hrooted : S.SeedBondReachable before.1)
    (hstep : S.OneStep before after) :
    S.SeedBondReachable after.1 := by
  rcases hstep.exists_earlier_positive_parent S htemperature with
    ⟨child, parent, _, hparent, hsupport, hbonded⟩
  have hsub : Configuration.IsSubconfiguration before.1 after.1 :=
    hstep.isSubconfiguration S
  have hedgeMono := restrictedBonded_mono
    (law := S.glue.interactionLaw) hsub
  intro p hp
  rw [hsupport] at hp
  rcases hp with rfl | hp
  · rcases hrooted hparent with ⟨root, hrootSeed, hpath⟩
    refine ⟨root, hrootSeed,
      (Relation.ReflTransGen.mono hedgeMono root parent hpath).tail ?_⟩
    exact ⟨hsub.support_mono hparent, by
      rw [hsupport]
      exact Set.mem_insert p before.1.support,
      hbonded⟩
  · rcases hrooted hp with ⟨root, hrootSeed, hpath⟩
    exact ⟨root, hrootSeed,
      Relation.ReflTransGen.mono hedgeMono root p hpath⟩

/-- Every finite assembly produced from a temperature-one seed has a
seed-rooted positive-bond path to each occupied cell.  The induction uses the
actual one-step order, so the parent chosen for each newly born tile is
strictly earlier. -/
theorem FiniteProduces.seedBondReachable (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) :
    S.SeedBondReachable after.1 := by
  change Relation.ReflTransGen S.OneStep S.seedState after at hproduces
  induction hproduces with
  | refl =>
      intro p hp
      exact ⟨p, hp, Relation.ReflTransGen.refl⟩
  | tail hprefix hstep ih =>
      exact ih.oneStep S htemperature hstep

/-- A seed-rooted relation walk can be loop-erased to a simple binding-graph
path without changing its endpoints. -/
theorem SeedBondReachable.seedBondPath (S : System d Label)
    {assembly : RawAssembly d (GluePort Label)}
    (hrooted : S.SeedBondReachable assembly) :
    S.SeedBondPath assembly := by
  intro p hp
  rcases hrooted hp with ⟨root, hrootSeed, hpath⟩
  have hbondPath : Relation.ReflTransGen
      (Bonded S.glue.interactionLaw assembly) root p :=
    Relation.ReflTransGen.mono
      (fun _ _ (hedge : Geometry.RestrictedEdge
        (Bonded S.glue.interactionLaw assembly) assembly.support _ _) =>
        hedge.2.2)
      root p hpath
  have hreachable :
      (bindingGraph S.glue.interactionLaw assembly).Reachable root p :=
    ((bindingGraph S.glue.interactionLaw assembly).reachable_iff_reflTransGen
      root p).mpr hbondPath
  rcases hreachable.exists_isPath with ⟨walk, hwalk⟩
  exact ⟨root, hrootSeed, ⟨⟨walk, hwalk⟩⟩⟩

/-- Paper-facing finite path consequence of temperature-one production. -/
theorem FiniteProduces.seedBondPath (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) :
    S.SeedBondPath after.1 :=
  (hproduces.seedBondReachable S htemperature).seedBondPath S

end System
end ATAM
end Tile
