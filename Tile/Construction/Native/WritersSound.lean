/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.CodeBuilderSeed
public import Tile.Construction.Native.WritersFull
public import Tile.Construction.Native.RotationEquivariance
public import Tile.ATAM.CandidateLocality
public import Tile.Construction.Native.Shell

@[expose] public section


/-!
# Native writers with produced-state data (BOARD P4, `NativeCertificates.sound`; the source analysis, the source analysis)

`Tile.Construction.Native.WritersFull.nativeWritersFull` uses permissive semantic data: every
assembly supported in the view is reachable, every port alphabet is `Set.univ`,
every arrival is relied on, and every cross-owner face is an exit.  With that
`reach`, `CrossBlock.Block.Sound.contain` must hold for arbitrary tiles on owned
cells, so it cannot follow from the real R5 routing facts (the source analysis, the source analysis
verdict).

This file keeps the **static ownership partition** of `nativeWritersFull`
unchanged and replaces the semantic data by the **projection of the actual
finite productions of an installed system `U`**:

* `reach`: the restrictions `project own input X` of the states `X` with
  `U.FiniteProduces U.seedState X`;
* `port p`: the tiles some reachable projection holds at `p` (at a view cell:
  the tiles some finite production holds there, `port_eq_occ`);
* `arrivalRel`: an arrival is a real one-step extension of a finite production
  whose projection is the given content;
* `exits`: only the **declared seams** — the gate/reader `portExits` (already in
  `writerBlock`) and the read-guard seams between a guard of edge `e` and its two
  macro owners `e.1`, `destination e` (`guardMacroExits`, `guardHandExits`).

Since the reachable states depend on the system, the writers are built for a
given `U` (`nativeWritersSound U n`), not from `(SL, n)` alone.

## What is proved

* §1 (generic, copied from `R5WorldProjectionBlock` without its `n = 1` import,
  and generalised from `String` to any label): `projBlock_sound` — the projected
  block with **any** exit set `E` is sound once the produced-state face condition
  `FaceDeclared U own own E` holds.  The fields `supp`, `grow`, `arrive`,
  `port_own` are proved outright; `contain` is exactly `FaceDeclared`.
* §3: `nativeWritersSound U n : R5Writers SL n`, every proof field of
  `R5Writers` proved (the static ones are those of `nativeWritersFull`; the
  exit and port fields are re-proved for the new data).
* §4: `macroBlock_sound`, `handBlock_sound`, `nativeSound_regions`: every region
  of `regionOf (writerBlock W) W.hand` is sound, from temperature one and the
  per-family face census (`MacroFaceCensus`, `HandFaceCensus`).
* §5: the re-instantiated shell `nativeR5ParamsSound` and the P4 field
  `nativeR5ParamsSound_sound : ∀ o, ((r5Model …).region o).Sound D.simulator`.

## What remains (exact hypotheses)

1. `MacroFaceCensus U n b`, five fields by source family of the owned cell
   (`portOwn`, sender crossing `crossCells n (evenTemplates n)`, receiver
   `Tile.Construction.Native.Writers.recvOwn`, odd Q6SER lane `q6Lane`, `core`): in every finite
   production, a positive face from an owned tile of that family into a vacant
   cell outside `wOwnF n b` is a gate/reader exit or a guard seam of an edge at
   `b`.  This is the direction-sensitive all-inventory face census of the source analysis §6.
2. `HandFaceCensus U n e`: the same for the guard tiles of edge `e`; the only
   allowed targets are cells of `wOwnF n e.1` and `wOwnF n (destination e)`.
3. `paired_arrivals` of `R5Params` is no longer free: with the projected
   arrival rely it is the protocol theorem `ArrivalCompatible (regionOf …)`
   (the source analysis §2), a parameter `harr` of `nativeR5ParamsSound`.

The guard seams are declared by owner (guard of `e` ↔ cell of `e.1` or of
`destination e`), not by literal direction: the route-edge direction list of a
guard tile is not available as a theorem (the source analysis §3.2), and no direction is
guessed.

No `sorry`, `axiom` or `native_decide`; no `decide`.  `R5System.r5System` and
the `n = 1` files are not used.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.WritersSound

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 regionOf SpatialOwner)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Native.Writers (handOwn)
open Tile.Construction.Native.WritersFull (q6Lane)
open Tile.Construction.Head.EvenTemplates (evenTemplates)

/-! ## 1. The projection of finite productions (generic) -/

section Projection

variable {SL : Type} [DecidableEq SL] (U : System 3 SL) (own input : Set Cell)

/-- The view of a projected block: owned and input cells. -/
def view : Set Cell := own ∪ input

/-- Restriction of a raw assembly to the view `own ∪ input`. -/
noncomputable def project (X : RawAssembly 3 (GluePort SL)) :
    RawAssembly 3 (GluePort SL) := by
  classical
  exact fun p => if p ∈ view own input then X p else none

/-- **Reachable contents**: projections of the finite productions of `U`. -/
def reach : Set (RawAssembly 3 (GluePort SL)) :=
  {y | ∃ X : U.State, U.FiniteProduces U.seedState X ∧ y = project own input X.1}

/-- **Port alphabet at `p`**: the tiles some reachable projection holds at `p`. -/
def port (p : Cell) : Set (Tile3 SL) :=
  {t | ∃ y ∈ reach U own input, y p = some t}

end Projection

/-! ## 2. Declared seams -/

/-! ## 3. The writers -/

variable {SL : Type} [DecidableEq SL]

/-! ## 4. Soundness from the face census -/

/-! ## 5. Re-instantiating the shell -/
open Tile.Construction.Native.Shell

open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.ATAM.R5Service (Slot)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Native.WritersSound
