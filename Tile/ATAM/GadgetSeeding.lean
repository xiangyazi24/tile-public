/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.GadgetStock
import Tile.ATAM.GlueLift
import Tile.ATAM.SingletonRoot

/-!
# A gadget's substrate costs one cell

`PlacementRun.land` puts a gadget's run into an ambient assembly, and asks in
return that the gadget's *whole* seed already be there.  For a gadget whose
seed is a literal manifest of dozens of cells that is a heavy debt, and it is
the debt that stands between the selection row and the compiled block.

It is not the real debt.  A finite stable temperature-one system's seed is
binding-connected, and `SingletonRoot.finiteProduces_seed` grows the entire
seed from any single one of its cells by legal attachments of stocked tiles.
So an ambient system that stocks the gadget and has room for it does not need
the manifest delivered: it needs one cell of it, and the rest builds itself.

That is what this file records.  The condition left on the ambient is: the
renamed root tile is present at the offset, and every other cell of the
gadget's seed is free.  Nothing about the gadget's interior, and nothing about
how the ambient got there.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System
namespace PlacementRun

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A run never places on a cell that was occupied when it started. -/
theorem position_ne_of_occupied {S : System d Label} {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    (q : Position d) (t : TileType d (GluePort Label)) :
    before.1 q = some t →
      ∀ placement ∈ placements, placement.position ≠ q := by
  induction run with
  | nil st => intro _ _ hmem; simp at hmem
  | @cons b f head rest enabled tail ih =>
      intro hq placement hmem
      have hvacant : b.1 head.position = none := enabled.2.1
      have hhead : head.position ≠ q := by
        intro hpos
        rw [hpos, hq] at hvacant
        exact absurd hvacant (by simp)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hhead
      · refine ih ?_ placement hrest
        rw [S.attachState_val]
        show (b.1.place head.position head.tile) q = some t
        simp [Configuration.place, Ne.symm hhead, hq]

/-- Translating back the displacement recovers the point. -/
theorem translate_sub_self (v q : Position d) :
    Position.translate v (q - v) = q := by
  ext i
  show v i + (q - v) i = q i
  simp

omit [DecidableEq Label] in
/-- **One cell is the whole condition.**  A translated singleton sits inside an
assembly exactly when that assembly holds its tile at the translated cell. -/
theorem isSubconfiguration_translate_raw_iff (v root : Position d)
    (tile : TileType d (GluePort Label))
    (ambient : RawAssembly d (GluePort Label)) :
    Configuration.IsSubconfiguration
        (Configuration.translate v (SingletonRoot.raw root tile)) ambient
      ↔ ambient (Position.translate v root) = some tile := by
  constructor
  · intro h
    refine h _ tile ?_
    rw [Configuration.translate_apply]
    exact SingletonRoot.raw_root root tile
  · intro h q t hq
    have hq' : SingletonRoot.raw root tile (q - v) = some t := hq
    by_cases hcell : q - v = root
    · have hqv : q = Position.translate v root := by
        rw [← hcell, translate_sub_self]
      rw [hcell, SingletonRoot.raw_root] at hq'
      obtain rfl : t = tile := (Option.some.inj hq').symm
      rw [hqv]
      exact h
    · rw [SingletonRoot.raw_of_ne tile hcell] at hq'
      exact absurd hq' (by simp)

variable {LabelA LabelB : Type*} [DecidableEq LabelA] [DecidableEq LabelB]

omit [DecidableEq LabelA] [DecidableEq LabelB] in
/-- A renamed singleton is the singleton of the renamed tile. -/
theorem liftAssembly_raw (iota : LabelA → LabelB) (root : Position d)
    (tile : TileType d (GluePort LabelA)) :
    GlueLift.liftAssembly iota (SingletonRoot.raw root tile)
      = SingletonRoot.raw root (GlueLift.liftTile iota tile) := by
  funext p
  by_cases hcell : p = root
  · subst hcell
    rw [GlueLift.liftAssembly_some iota (SingletonRoot.raw_root p tile),
      SingletonRoot.raw_root]
  · rw [GlueLift.liftAssembly_none iota (SingletonRoot.raw_of_ne tile hcell),
      SingletonRoot.raw_of_ne _ hcell]

omit [DecidableEq LabelA] [DecidableEq LabelB] in
/-- **The substrate hypothesis is one cell equation.**  The renamed singleton
root sits inside the ambient assembly exactly when the ambient assembly holds
the renamed root tile at the offset root cell. -/
theorem isSubconfiguration_translate_liftAssembly_raw_iff
    (iota : LabelA → LabelB) (v root : Position d)
    (tile : TileType d (GluePort LabelA))
    (ambient : RawAssembly d (GluePort LabelB)) :
    Configuration.IsSubconfiguration
        (Configuration.translate v
          (GlueLift.liftAssembly iota (SingletonRoot.raw root tile))) ambient
      ↔ ambient (Position.translate v root)
          = some (GlueLift.liftTile iota tile) := by
  rw [liftAssembly_raw iota root tile]
  exact isSubconfiguration_translate_raw_iff v root _ ambient

/-- **A gadget builds its own substrate from one cell.**  The ambient system
stocks the renamed gadget, sits at its temperature under its law, holds the
renamed root tile at the offset, and has every other cell of the gadget's seed
free.  Then it produces the whole renamed seed. -/
theorem land_seed_of_root {S : System d LabelA} {T : System d LabelB}
    (rho : SystemRelabeling S T) (v : Position d)
    (htemperatureOne : S.TemperatureOne)
    {root : Position d} {rootTile : TileType d (GluePort LabelA)}
    (hroot : S.seed root = some rootTile)
    {U : System d LabelB} (ambient : U.State)
    (hlaw : U.glue.interactionLaw = T.glue.interactionLaw)
    (htemperature : U.temperature = T.temperature)
    (hstock : T.tileSet ⊆ U.tileSet)
    (hsub : Configuration.IsSubconfiguration
      (Configuration.translate v
        (rho.relabelState (SingletonRoot.state S htemperatureOne hroot)).1)
      ambient.1)
    (hvac : ∀ p : Position d, p ≠ root → S.seed p ≠ none →
      Configuration.Vacant ambient.1 (Position.translate v p)) :
    ∃ ambientFinish : U.State,
      U.FiniteProduces ambient ambientFinish ∧
        Configuration.IsSubconfiguration
          (Configuration.translate v (rho.relabelState S.seedState).1)
          ambientFinish.1 ∧
        ∀ q : Position d,
          (∀ p : Position d, S.seed p ≠ none → Position.translate v p ≠ q) →
            ambientFinish.1 q = ambient.1 q := by
  obtain ⟨placements, run⟩ :=
    exists_of_finiteProduces S
      (SingletonRoot.finiteProduces_seed S htemperatureOne hroot)
  have hrootOccupied :
      (SingletonRoot.state S htemperatureOne hroot).1 root = some rootTile := by
    rw [SingletonRoot.state_val]
    exact SingletonRoot.raw_root root rootTile
  have hseedPos : ∀ placement ∈ placements, S.seed placement.position ≠ none := by
    intro placement hplacement
    rw [show S.seed = S.seedState.1 from rfl, run.value_of_mem hplacement]
    exact Option.some_ne_none _
  obtain ⟨ambientFinish, hlanded, hfinal⟩ :=
    land_of_stock_subset rho v run ambient hlaw htemperature hstock hsub
      (fun placement hplacement =>
        hvac placement.position
          (position_ne_of_occupied run root rootTile hrootOccupied placement
            hplacement)
          (hseedPos placement hplacement))
  refine ⟨ambientFinish, toFiniteProduces U hlanded, hfinal, ?_⟩
  intro q hq
  refine hlanded.eq_of_not_placed ?_
  intro landed hlandedMem
  obtain ⟨placement, hplacement, rfl⟩ := List.mem_map.mp hlandedMem
  exact hq placement.position (hseedPos placement hplacement)

end PlacementRun
end System
end ATAM
end Tile
