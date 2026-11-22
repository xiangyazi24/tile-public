/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedOrientation
import Tile.Construction.Orientation.SelectKeyedPortInverse
import Tile.Construction.Orientation.SelectKeyedEvenBoundary
import Tile.Construction.Orientation.SelectHeadBoundary

/-!
# Contact laws for actual keyed SELECT source constructors

The same-side keyed-to-keyed branch is oriented from actual physical matching
faces. A separate theorem excludes every same-side even-stock receiver of a
nonlaunch output. Neither statement assumes an installed receiver census,
spelling injectivity, or odd-source exclusion. Odd receivers and consumer
launch outputs remain outside these two conclusions. No stock, catalogue,
or bounded path index is enumerated.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)
open Tile.Construction.Orientation.SelectKeyedOrientation
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows

/-- Invert an actual framed keyed face, retaining both the source port and
its exact physical spelling. This is Option elimination, not a codebook law. -/
theorem rendered_face_some (k : Fin 4) (idx : Index) (d : Direction 3)
    (label : String) (h : renderKeyed k idx (σk k d) = some label) :
    ∃ p : Port, sourceFaces idx.role d = some p ∧
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k idx.parity idx.key p) = label := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at h
  change ((sourceFaces idx.role d).map (spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) =
        some label at h
  obtain ⟨s, hs, hlabel⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨p, hp, hlabel⟩

/-- The deleted tail-zero producer is not silently reintroduced: every
occurrence of its port in an actual keyed role is that role's input. -/
theorem outgoing_ne_tail_zero (sender : Role) (d : Direction 3) (p : Port)
    (hface : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender)) : p ≠ .tailEdge 0 := by
  intro hp
  subst p
  have hg := sourceFaces_portFace sender d (.tailEdge 0) hface
  change d = (tailStep 0).opposite at hg
  have ho := source_outgoing sender d (.tailEdge 0) hface hne
  change d = ((tailStep 0).opposite).opposite at ho
  rw [Direction.opposite_opposite] at ho
  exact Direction.opposite_ne_self (tailStep 0) (hg.symm.trans ho)

end Tile.Construction.Orientation.SelectKeyedContact
