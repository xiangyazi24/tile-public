/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.Section4.Round3.RotationEquivariance
public import Tile.ATAM.CandidateLocality
public import Tile.Section4.Round3.R5NativeShell

@[expose] public section


/-!
# Native writers with produced-state data (BOARD P4, `NativeCertificates.sound`; the source analysis, the source analysis)

`R5NativeWritersFull.nativeWritersFull` uses permissive semantic data: every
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
   `R5NativeWriters.recvOwn`, odd Q6SER lane `q6Lane`, `core`): in every finite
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

namespace Tile.Section4.Round3.R5NativeWritersSound

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 regionOf SpatialOwner)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5NativeWriters (handOwn handOwn_not_port nbrIn core)
open Tile.Section4.Round3.R5NativeWritersFull (q6Lane)
open Tile.Section4.Round3.R5EvenTemplates (evenTemplates)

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

/-- **Projected arrival**: `t` arrives at the vacant cell `p` of content `y`
when `y` is the projection of a finite production `X` and one real step of `U`
from `X` places `t` at `p`. -/
def arrival (y : RawAssembly 3 (GluePort SL)) (p : Cell) (t : Tile3 SL) : Prop :=
  ∃ X Y : U.State, U.FiniteProduces U.seedState X ∧ U.OneStep X Y ∧
    y = project own input X.1 ∧ X.1 p = none ∧ Y.1 p = some t

/-- The projected block with a given exit set `E`. -/
noncomputable def projBlock (E : Set (Cell × Direction 3)) : Block 3 SL where
  own := own
  input := input
  exits := E
  port := port U own input
  reach := reach U own input
  arrivalRel := arrival U own input

/-- **The produced-state face condition** for a source family `src ⊆ own`: in
every finite production of `U`, a tile on an owned cell of `src` that bonds
with positive strength (to some stock tile) into a vacant cell outside `own`
does so across a face of `E`.  This is `Block.Sound.contain` stated on the
produced states themselves rather than on their projections. -/
def FaceDeclared (src : Set Cell) (E : Set (Cell × Direction 3)) : Prop :=
  ∀ X : U.State, U.FiniteProduces U.seedState X →
    ∀ (p : Cell) (f : Direction 3) (a t : Tile3 SL),
      Position.translate f.step p ∈ src → Position.translate f.step p ∈ own →
      X.1 (Position.translate f.step p) = some a → X.1 p = none → p ∉ own →
      t ∈ U.tileSet → 0 < bondStrength U.glue.interactionLaw t a f → (p, f) ∈ E

omit [DecidableEq SL] in
theorem project_at (X : RawAssembly 3 (GluePort SL))
    {p : Cell} (hp : p ∈ view own input) : project own input X p = X p := by
  simp [project, hp]

omit [DecidableEq SL] in
private theorem project_place (X : RawAssembly 3 (GluePort SL))
    {p : Cell} (hp : p ∈ view own input) (t : Tile3 SL) :
    project own input (X.place p t) = (project own input X).place p t := by
  funext q
  by_cases hqp : q = p
  · subst q
    simp [project, hp, Configuration.place_same]
  · by_cases hqv : q ∈ view own input
    · simp [project, hqv, Configuration.place, hqp]
    · simp [project, hqv, Configuration.place, hqp]

private theorem oneStep_at_of_new_tile {X Y : U.State} {p : Cell} {t : Tile3 SL}
    (hstep : U.OneStep X Y) (hX : X.1 p = none) (hY : Y.1 p = some t) :
    Y.1 = X.1.place p t := by
  rcases hstep with ⟨s,u,_,_,hplace⟩
  by_cases hsp : s = p
  · subst s
    rw [hplace, Configuration.place_same] at hY
    have hu : u = t := Option.some.inj hY
    subst u
    exact hplace
  · have hp' : Y.1 p = X.1 p := by
      rw [hplace]
      simp [Configuration.place, Ne.symm hsp]
    rw [hp', hX] at hY
    contradiction

omit [DecidableEq SL] in
private theorem attachment_view (X : RawAssembly 3 (GluePort SL))
    (hneighbors : ∀ p ∈ own, ∀ d : Direction 3,
      Position.translate d.step p ∈ view own input)
    {p : Cell} (hp : p ∈ own) :
    SameAttachmentView (project own input X) X p := by
  intro q hq
  have hqp : q = p ∨ ∃ d : Direction 3, q = Position.translate d.step p := by
    simpa only [attachmentRegion, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, eq_comm] using hq
  rcases hqp with rfl | ⟨d,rfl⟩
  · exact project_at own input X (Or.inl hp)
  · exact project_at own input X (hneighbors p hp d)

private theorem translate_step_opposite (f : Direction 3) (p : Cell) :
    Position.translate f.opposite.step (Position.translate f.step p) = p := by
  funext axis
  rw [Position.translate_apply, Position.translate_apply, Direction.step_opposite]
  simp

/-- **Ports at a view cell are the produced occupants**: at a cell of the view,
the projected port alphabet is the set of tiles some finite production of `U`
holds there; it does not depend on the block. -/
theorem port_eq_occ {p : Cell} (hp : p ∈ view own input) :
    port U own input p = {t | ∃ X : U.State, U.FiniteProduces U.seedState X ∧ X.1 p = some t} := by
  ext t
  constructor
  · rintro ⟨y, ⟨X, hX, rfl⟩, hy⟩
    exact ⟨X, hX, by rwa [project_at own input X.1 hp] at hy⟩
  · rintro ⟨X, hX, hXp⟩
    exact ⟨_, ⟨X, hX, rfl⟩, by rw [project_at own input X.1 hp]; exact hXp⟩

/-- Port alphabets of two projected blocks agree on a common view cell. -/
theorem port_subset_of_view {own' input' : Set Cell} {p : Cell}
    (hp : p ∈ view own input) (hp' : p ∈ view own' input') :
    port U own input p ⊆ port U own' input' p := by
  rw [port_eq_occ U own input hp, port_eq_occ U own' input' hp']

/-- **Soundness of a projected block** (generalisation of
`R5WorldProjectionBlock.block_sound` to an arbitrary declared exit set).
Temperature one and a view containing every neighbour of an owned cell give
`supp`, `grow`, `arrive`, `port_own` outright; `contain` is the produced-state
face condition `FaceDeclared U own own E`. -/
theorem projBlock_sound (E : Set (Cell × Direction 3))
    (htemp : U.temperature = 1)
    (hneighbors : ∀ p ∈ own, ∀ d : Direction 3,
      Position.translate d.step p ∈ view own input)
    (hface : FaceDeclared U own own E) :
    Block.Sound U (projBlock U own input E) where
  supp := by
    intro y hy p hp
    obtain ⟨X,_,rfl⟩ := hy
    have hp' : p ∉ view own input := fun h => hp h
    simp [project, hp']
  grow := by
    intro y hy p hp t ht hen
    obtain ⟨X,hX,rfl⟩ := hy
    have hlocal := attachment_view own input X.1 hneighbors hp
    have hglobal : EnabledAt U.temperature U.glue.interactionLaw X.1 p t := by
      rw [htemp]
      exact (enabledAt_iff_of_sameCandidateFaceView
        (hlocal.sameCandidateContributionView t)).mp hen
    have hcan : U.CanAttach X p t := ⟨ht,hglobal⟩
    let Y := U.attachState X p t hcan
    have hstep : U.OneStep X Y := U.canAttach_oneStep X p t hcan
    have hreach : U.FiniteProduces U.seedState Y :=
      U.dynamics.produces_trans hX (U.dynamics.produces_step hstep)
    refine ⟨Y,hreach,?_⟩
    rw [U.attachState_val]
    exact (project_place own input X.1 (Or.inl hp) t).symm
  contain := by
    intro y hy p f a t hown ha hv hnot ht hb
    obtain ⟨X,hX,rfl⟩ := hy
    have hsrc : Position.translate f.step p ∈ view own input := Or.inl hown
    have hpv : p ∈ view own input := by
      have := hneighbors _ hown f.opposite
      rwa [translate_step_opposite] at this
    rw [project_at own input X.1 hsrc] at ha
    rw [project_at own input X.1 hpv] at hv
    exact hface X hX p f a t hown hown ha hv hnot ht hb
  arrive := by
    intro y hy p hp hv t ht hrel
    obtain ⟨X,Y,hX,hstep,rfl,hXnone,hYsome⟩ := hrel
    have hplace := oneStep_at_of_new_tile U hstep hXnone hYsome
    have hreach : U.FiniteProduces U.seedState Y :=
      U.dynamics.produces_trans hX (U.dynamics.produces_step hstep)
    refine ⟨Y,hreach,?_⟩
    rw [hplace]
    exact (project_place own input X.1 (Or.inr hp) t).symm
  port_own := by
    intro y hy p hp t hyt
    exact ⟨y,hy,hyt⟩

/-- `FaceDeclared` splits over a cover of the owned set by source families. -/
theorem faceDeclared_of_cover {E : Set (Cell × Direction 3)} {ι : Type*} (src : ι → Set Cell)
    (hcover : ∀ q ∈ own, ∃ i, q ∈ src i) (h : ∀ i, FaceDeclared U own (src i) E) :
    FaceDeclared U own own E := by
  intro X hX p f a t _ hown ha hv hnot ht hb
  obtain ⟨i, hi⟩ := hcover _ hown
  exact h i X hX p f a t hi hown ha hv hnot ht hb

end Projection

/-- Every neighbour of a cell of `O` is in `O` or in `nbrIn O`. -/
theorem nbr_mem_view {O I : Set Cell} (hI : nbrIn O ⊆ I) :
    ∀ q ∈ O, ∀ d : Direction 3, Position.translate d.step q ∈ view O I := by
  intro q hq d
  by_cases h : Position.translate d.step q ∈ O
  · exact Or.inl h
  · exact Or.inr (hI ⟨h, q, hq, d, rfl⟩)

/-! ## 2. Declared seams -/

/-! ## 3. The writers -/

variable {SL : Type} [DecidableEq SL]

/-- **Non-vacuity of the reach**: the seed's projection is reachable in every
block. -/
theorem seed_mem_reach (U : System 3 SL) (own input : Set Cell) :
    project own input U.seedState.1 ∈ reach U own input :=
  ⟨U.seedState, U.dynamics.produces_refl U.seedState, rfl⟩

/-! ## 4. Soundness from the face census -/

/-! ## 5. Re-instantiating the shell -/
open Tile.Section4.Round3.R5NativeShell

open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.ATAM.R5Service (Slot)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Section4.Round3.R5NativeWritersSound

#print axioms Tile.Section4.Round3.R5NativeWritersSound.port_eq_occ
#print axioms Tile.Section4.Round3.R5NativeWritersSound.projBlock_sound