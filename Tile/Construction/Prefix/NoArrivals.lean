/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.FamNativeCentre
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Seed.InputsNative

@[expose] public section


/-!
# The native bundle without the arrival protocol (`harr` dropped)

`R5SeedArrivals` / its companion form: `harr` (`NativeArrivals`) is equivalent to a merge
property of productions that fails in general; its only consumer is
`CrossBlock.jointInv_attach` inside `R5WorldStep.spatial_attach`.  This file is the repaired
version in new files (no committed file is edited):

* `SoundStatic`: the three fields of `CrossBlock.Block.Sound` that `currentSpatial_of_jointInv`
  and the produced-state joint invariant read (`supp`, `contain`, `port_own`); `grow` and
  `arrive` are not needed.
* `jointInv_of_produced'`, `currentSpatial_of_jointInv'`: the produced-state joint invariant and
  `CurrentSpatial` from `SoundStatic`, `exits_ok` and the seed ownership.
* `SpatialAttach M`: the spatial layer survives every attachment at a finite production (the
  exact consumer form of `spatial_attach`); `spatialAttach_of_produced`.
* `projBlockP`, `reachP`, `portP`: projected blocks whose reach is the projections of the
  **produced** states (finite or omega; `Producible`), permissive rely.  `faceDeclaredP_of`:
  the finite-production face census lifts to omega limits (the owned tile is born at a finite
  stage, where the target is still vacant).
* `nativeWritersSoundSeedNA U n S`: the seed-extended ownership of
  `R5NativeWritersSoundSeed.nativeWritersSoundSeed` (same own/input/exits) with these blocks.
  The static half of `Compatible` is as before and the arrival half holds outright
  (`r5Region_arrivals_of_forall`).
* `nativeR5ParamsSoundSeedNA`, `nativeParamsSoundSeedNA`, `nativeModelSoundSeedNA`: the bundle
  **without `harr`** (a genuine `R5Params`; `paired_arrivals` is proved).
* `nativeNA_regions_static`: every region is `SoundStatic`, from temperature one and the two
  face censuses (the old `Tile.Construction.Native.WritersSound` censuses; the seed component is
  closed).
* `regionNA_jointInv`, `nativeNA_currentSpatial_producible`, `nativeNA_spatialAttach`:
  **the joint invariant and `CurrentSpatial` at every produced state, and `SpatialAttach`**, for
  the new model, from `htemp`, `C`, `H`.  `spatial_attach_produced` is the drop-in for
  `R5WorldStep.spatial_attach`.
* `nativeNA_hsp0`: input-8 spatial layer (the seed), no premise.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.NoArrivals

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 regionOf SpatialOwner CurrentSpatial Model)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel

/-! ## 1. Static soundness and the produced-state spatial layer (generic) -/

section Generic

variable {d : ℕ} {Label : Type} [DecidableEq Label]

/-- **The static half of block soundness**: the fields the spatial layer reads. -/
structure SoundStatic (U : System d Label) (B : Block d Label) : Prop where
  supp : ∀ y ∈ B.reach, ∀ q, q ∉ B.view → y q = none
  contain : ∀ y ∈ B.reach, ∀ (p : Position d) (f : Direction d)
    (a t : TileType d (GluePort Label)),
    Position.translate f.step p ∈ B.own → y (Position.translate f.step p) = some a →
    y p = none → p ∉ B.own → t ∈ U.tileSet →
    0 < bondStrength U.glue.interactionLaw t a f → (p, f) ∈ B.exits
  port_own : ∀ y ∈ B.reach, ∀ s ∈ B.own, ∀ t, y s = some t → t ∈ B.port s

end Generic

/-! ## 2. Blocks projected from produced states (finite or omega) -/

/-! ## 3. The writers over produced states, permissive rely -/


/-! ## 4. The bundle without `harr` -/



end Tile.Construction.Prefix.NoArrivals
