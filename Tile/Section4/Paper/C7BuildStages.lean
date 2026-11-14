/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Paper.CompilerC7SeedAnchor
import Tile.Section4.Paper.PaperCommitResidual
import Tile.Simulation.SidedBuild

/-!
# The C7 build-stage interface

`AnchorBuildStages` is the paper-level residual, but C7 exposes a more useful
physical seam: a child block is launched from one named side.  This file keeps
that orientation in `LaunchedFrom`, records the two missing dynamic facts as
named propositions, and packages them into the existing `AnchorBuildStages`
interface.  No race or selection dynamics are proved here.

The launch predicate only reads existing C7 data.  Its parent is required to
decode through `CompilerC7.readers`, and the child input superside is the
occupancy of the already named `GridLayout.sCell` family.  The target tile is
still required to have a positive represented contribution from the winning
side; thus neither the predicate nor its witnesses collapse to a shell.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace C7BuildStages

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Section4.Paper.GridLayout
open Tile.Section4.Paper.TileSetEncoder
open Tile.Section4.Paper.SideEncoder
open Tile.Section4.Paper.TraceDecoder

/-! ## 1. The compiled pair and the physical seam -/

variable (P : PlatformSpec) (code : CanonicalTargetCode 2)

/-- The raw block read by the compiled C7 decoder at target coordinate `y`. -/
abbrev c7BlockAt (st : (PaperCommitResidual.simulator P code).State)
    (y : Position 2) :
    CompilerC7.Blk P code :=
  Blocks.extract (CompilerC7.compile P code).scale st.1
    (GridLayout.slice.embed y)

/-- The child-side occupancy profile at the existing `sCell` input family.
This is deliberately a cell-level predicate: the tile meanings and the
selection semantics remain the existing compiler readers and target
contribution, rather than a second invented word decoder. -/
def inputSupersidePresent (y : Position 2) (s : Side4)
    (st : (PaperCommitResidual.simulator P code).State) : Prop :=
  ∀ j : Fin (CompilerC7.nT code),
    c7BlockAt P code st y
        (Blocks.offset (CompilerC7.compile P code).scale
          (GridLayout.sCell (CompilerC7.nT code) s j)) ≠ none

/-- A parent block has a nonempty compiled trace reading. -/
def parentDecoded (y : Position 2)
    (st : (PaperCommitResidual.simulator P code).State) : Prop :=
  traceDecode (CompilerC7.readers P code) (c7BlockAt P code st y) ≠ none

/-- `LaunchedFrom e y st`: the parent in direction `e` already decodes, and
its oriented output side has made the facing input superside of `y` present.
The equality records the compass convention: `e` points from the child to the
parent, while `s` is the parent's outward side. -/
def launchedFrom (e : Direction 2) (y : Position 2)
    (st : (PaperCommitResidual.simulator P code).State) : Prop :=
  ∃ s : Side4,
    e = (Side4.dir s).opposite ∧
      parentDecoded P code (Position.translate e.step y) st ∧
        inputSupersidePresent P code y s.opp st

/-- The AnchorBuildStages seam for C7: a side has launched the child and the
represented target tile is still admitted by that side's positive bond. -/
def launched (hcode : code.Valid) (y : Position 2)
    (t : TileType 2 (GluePort code.Label))
    (st : (PaperCommitResidual.simulator P code).State) : Prop :=
  ∃ e : Direction 2,
    launchedFrom P code e y st ∧
      0 < contribution (code.system hcode).glue.interactionLaw
        ((PaperCommitResidual.representation P code).represented
          GridLayout.slice st.1) y t e

/-- The same seam under the capitalized field name used by
`AnchorBuildStages`. -/
abbrev Launched (hcode : code.Valid) (y : Position 2)
    (t : TileType 2 (GluePort code.Label))
    (st : (PaperCommitResidual.simulator P code).State) : Prop :=
  launched P code hcode y t st

/-! ## 2. The two attackable dynamic propositions -/

/-- **C7 race completeness** (§4.2.3–§4.2.6): after a decoded parent has a
positive supporting side toward a vacant target cell, finite C7 dynamics can
finish the parent's output and expose the child's input superside without
changing the represented image. -/
def raceCompleteness (hcode : code.Valid) : Prop :=
  ∀ (alpha : (code.system hcode).State),
    (code.system hcode).Producible alpha →
    ∀ (y : Position 2) (e : Direction 2)
      (neighbourTile : TileType 2 (GluePort code.Label)),
      alpha.1 (Position.translate e.step y) = some neighbourTile →
      alpha.1 y = none →
      ∀ source : (PaperCommitResidual.simulator P code).State,
        (PaperCommitResidual.simulator P code).Producible source →
        (PaperCommitResidual.representation P code).AnchorDecoded
          GridLayout.slice (CompilerC7.c7Anchor P code) source.1 →
        (PaperCommitResidual.representation P code).represented
            GridLayout.slice source.1 = alpha.1 →
          ∃ launchedState : (PaperCommitResidual.simulator P code).State,
            (PaperCommitResidual.simulator P code).FiniteProduces
                source launchedState ∧
              (PaperCommitResidual.representation P code).AnchorDecoded
                GridLayout.slice (CompilerC7.c7Anchor P code)
                launchedState.1 ∧
              (PaperCommitResidual.representation P code).represented
                  GridLayout.slice launchedState.1 = alpha.1 ∧
              launchedFrom P code e y launchedState

/-- **C7 selection completeness** (§4.2.3, printed p. 29; §4.2.5, printed
pp. 31-34): once a side has launched,
the probe/competition/return/selection-row chain can finish at the requested
target tile and restore the anchor-decoded invariant. -/
def selectionCompleteness (hcode : code.Valid) : Prop :=
  ∀ (alpha : (code.system hcode).State),
    ∀ (y : Position 2) (t : TileType 2 (GluePort code.Label))
      (e : Direction 2),
      (code.system hcode).CanAttach alpha y t →
      0 < contribution (code.system hcode).glue.interactionLaw alpha.1 y t e →
      ∀ launchedState : (PaperCommitResidual.simulator P code).State,
        (PaperCommitResidual.simulator P code).Producible launchedState →
        (PaperCommitResidual.representation P code).AnchorDecoded
          GridLayout.slice (CompilerC7.c7Anchor P code) launchedState.1 →
        (PaperCommitResidual.representation P code).represented
            GridLayout.slice launchedState.1 = alpha.1 →
        launchedFrom P code e y launchedState →
          ∃ finish : (PaperCommitResidual.simulator P code).State,
            (PaperCommitResidual.simulator P code).FiniteProduces
                launchedState finish ∧
              (PaperCommitResidual.representation P code).AnchorDecoded
                GridLayout.slice (CompilerC7.c7Anchor P code) finish.1 ∧
              (PaperCommitResidual.representation P code).represented
                  GridLayout.slice finish.1 = alpha.1.place y t

/-- The side-indexed instance whose two fields are exactly the two C7
attackable propositions above. -/
def sidedStages (hcode : code.Valid)
    (hrace : raceCompleteness P code hcode)
    (hselect : selectionCompleteness P code hcode) :
    SidedBuildStages
      (PaperCommitResidual.representation P code) GridLayout.slice
      (CompilerC7.c7Anchor P code)
      (PaperCommitResidual.simulator P code) (code.system hcode) where
  LaunchedFrom := launchedFrom P code
  race := by simpa only [raceCompleteness] using hrace
  select := by simpa only [selectionCompleteness] using hselect

/-- The same C7 side-indexed instance viewed through the paper's free seam. -/
def anchorStages (hcode : code.Valid)
    (hrace : raceCompleteness P code hcode)
    (hselect : selectionCompleteness P code hcode) :
    AnchorBuildStages
      (PaperCommitResidual.representation P code) GridLayout.slice
      (CompilerC7.c7Anchor P code)
      (PaperCommitResidual.simulator P code) (code.system hcode) := by
  have htemperature : 1 ≤ (code.system hcode).temperature := by
    change 1 ≤ code.temperature
    have hpos := hcode.temperature_pos
    omega
  exact
    { Launched := Launched P code hcode
      handoff := by
        intro alpha halpha y t hattach source hsource hQ hdecode
        obtain ⟨e, neighbourTile, hpositive, hneighbour⟩ :=
          exists_supportingSide_of_canAttach htemperature hattach
        obtain ⟨launchedState, hreach, hlaunchedQ, hlaunchedDecode,
          hrest⟩ :=
          hrace alpha halpha y e neighbourTile hneighbour hattach.2.1
            source hsource hQ hdecode
        refine ⟨launchedState, hreach, hlaunchedQ, hlaunchedDecode, ?_⟩
        refine ⟨e, hrest, ?_⟩
        rw [hlaunchedDecode]
        exact hpositive
      commit := by
        intro alpha halpha y t hattach launchedState hlaunchedQ hQ hdecode hmark
        obtain ⟨e, hlaunched, hpositive⟩ := hmark
        rw [hdecode] at hpositive
        exact hselect alpha y t e hattach hpositive launchedState
          hlaunchedQ hQ hdecode hlaunched }

/-- Conditional C7 instantiation of the build obligation.  The two hypotheses
remain separate: the first is the parent/output race and the second is the
child/probe/selection commit. -/
theorem c7_anchorBuildOneBlock (hcode : code.Valid)
    (hrace : raceCompleteness P code hcode)
    (hselect : selectionCompleteness P code hcode) :
    AnchorBuildOneBlock
      (PaperCommitResidual.representation P code) GridLayout.slice
      (CompilerC7.c7Anchor P code)
      (PaperCommitResidual.simulator P code) (code.system hcode) :=
  AnchorBuildStages.anchorBuildOneBlock
    (anchorStages P code hcode hrace hselect)

/-! ## 3. Nondegenerate seam witnesses -/

private theorem seedState_raw :
    ((PaperCommitResidual.simulator P code).seedState).1 =
      (CompilerC7.compile P code).decodeSeed P.index := rfl

private theorem parentDecoded_seed_origin
    (hadm : CompilerC7.Admissible code) (hcode : code.Valid) :
    parentDecoded P code (0 : Position 2)
      (PaperCommitResidual.simulator P code).seedState := by
  change traceDecode (CompilerC7.readers P code)
      (Blocks.extract (CompilerC7.compile P code).scale
        ((CompilerC7.compile P code).decodeSeed P.index)
        (GridLayout.slice.embed 0)) ≠ none
  rw [CompilerC7.traceDecode_extract P code _ 0,
    CompilerC7.compile_decodeSeed P code, CompilerC7.absCell_zero]
  have hseed : SeedSupertile.rawSeed (CompilerC7.nT code) P
      (CompilerC7.markOf code) (CompilerC7.writesSide code)
      (centerCell (CompilerC7.nT code)) = some P.seedCenter :=
    SeedSupertile.rawSeed_apply (CompilerC7.nT code) P
    (CompilerC7.markOf code) (CompilerC7.writesSide code)
    (c := SeedSupertile.centre (CompilerC7.nT code)) rfl
  have hlt := CompilerC7.seedTargetId_lt code hadm hcode
  rw [hseed]
  simp [CompilerC7.ownerOfTile_seedCenter, CompilerC7.selectionComplete, hlt]

private theorem parentDecoded_seed_nonzero
    {q : Position 2} (hq : q ≠ 0) :
    ¬ parentDecoded P code q
      (PaperCommitResidual.simulator P code).seedState := by
  change ¬ traceDecode (CompilerC7.readers P code)
      (Blocks.extract (CompilerC7.compile P code).scale
        ((CompilerC7.compile P code).decodeSeed P.index)
        (GridLayout.slice.embed q)) ≠ none
  rw [CompilerC7.traceDecode_extract P code _ q,
    CompilerC7.compile_decodeSeed P code]
  have hnone : SeedSupertile.rawSeed (CompilerC7.nT code) P
      (CompilerC7.markOf code) (CompilerC7.writesSide code)
      (absCell (CompilerC7.nT code) q (centerCell (CompilerC7.nT code))) = none :=
    SeedSupertile.rawSeed_eq_none (CompilerC7.nT code) P
      (CompilerC7.markOf code) (CompilerC7.writesSide code)
      (fun c _ => CompilerC7.seedPos_ne_other_centre
        (CompilerC7.nT code) q hq c)
  rw [hnone]
  simp

/-- A written seed side exposes every entry of the facing input superside in
the adjacent block.  This is the exact `rawSeed_outCell`/`neighbour_superside`
coordinate witness, not a new seed semantics. -/
theorem inputSupersidePresent_seed
    (hadm : CompilerC7.Admissible code) (hcode : code.Valid)
    (s : Side4) (hs : CompilerC7.writesSide code s = true) :
    inputSupersidePresent P code ((Side4.dir s).step) s.opp
      (PaperCommitResidual.simulator P code).seedState := by
  have hn : 0 < CompilerC7.nT code := by
    have hlt := CompilerC7.seedTargetId_lt code hadm hcode
    omega
  intro j
  change Blocks.extract (CompilerC7.compile P code).scale
      ((CompilerC7.compile P code).decodeSeed P.index)
      (GridLayout.slice.embed ((Side4.dir s).step))
      (Blocks.offset (CompilerC7.compile P code).scale
        (GridLayout.sCell (CompilerC7.nT code) s.opp j)) ≠ none
  rw [CompilerC7.compile_scale P code]
  rw [CompilerC7.extract_absCell P (CompilerC7.nT code)
    ((CompilerC7.compile P code).decodeSeed P.index)
    ((Side4.dir s).step)
    (GridLayout.sCell (CompilerC7.nT code) s.opp j)
    (GridLayout.block_confined (CompilerC7.nT code) s.opp (.word j)).1]
  have hseam :
      absCell (CompilerC7.nT code) ((Side4.dir s).step)
          (GridLayout.sCell (CompilerC7.nT code) s.opp j) =
        absCell (CompilerC7.nT code) 0
          (GridLayout.outCell (CompilerC7.nT code) s j) := by
    simpa using (GridLayout.neighbour_superside
      (CompilerC7.nT code) 0 s j).symm
  rw [hseam, CompilerC7.absCell_zero,
    CompilerC7.compile_decodeSeed P code]
  rw [SeedSupertile.rawSeed_outCell (CompilerC7.nT code) P
    (CompilerC7.markOf code) (CompilerC7.writesSide code) hn s hs j]
  exact Option.some_ne_none _

/-- A concrete positive seam state: the compiled seed, an adjacent child, and
an entry carrying the existing Figure-13 `f` mark. -/
theorem launched_seed_of_mark
    (hadm : CompilerC7.Admissible code) (hcode : code.Valid)
    (s : Side4) (j : Fin (CompilerC7.nT code))
    (hj : CompilerC7.markOf code s j = Mark.f) :
    launched P code hcode ((Side4.dir s).step)
      (SideEncoder.tileAt code j)
      (PaperCommitResidual.simulator P code).seedState := by
  have hparent :
      parentDecoded P code
          (Position.translate (Side4.dir s).opposite.step
            (Side4.dir s).step)
          (PaperCommitResidual.simulator P code).seedState := by
    have hzero : Position.translate (Side4.dir s).opposite.step
        (Side4.dir s).step = (0 : Position 2) := by
      rw [Direction.step_opposite]
      ext i
      simp [Position.translate]
    rw [hzero]
    exact parentDecoded_seed_origin P code hadm hcode
  have hin := inputSupersidePresent_seed P code hadm hcode s
    (show CompilerC7.writesSide code s = true from by
      unfold CompilerC7.writesSide
      simp only [decide_eq_true_eq]
      by_contra hnone
      have hmark : CompilerC7.markOf code s j ≠ Mark.f := by
        intro h
        exact hnone ⟨j, h⟩
      exact hmark hj)
  have hB : CompilerC7.BindsT code (CompilerC7.seedTargetTile code)
      (SideEncoder.tileAt code j) (Side4.dir s).opposite := by
    unfold CompilerC7.markOf at hj
    unfold CompilerC7.markT at hj
    by_cases hbind : CompilerC7.BindsT code
        (CompilerC7.seedTargetTile code) (SideEncoder.tileAt code j)
        (Side4.dir s).opposite
    · exact hbind
    · simp [hbind] at hj
  refine ⟨(Side4.dir s).opposite, ?_, ?_⟩
  · exact ⟨s, rfl, hparent, hin⟩
  · have hrepr :
        (PaperCommitResidual.representation P code).represented
            GridLayout.slice
            ((PaperCommitResidual.simulator P code).seedState.1) 0 =
          some (CompilerC7.seedTargetTile code) := by
      have hdecode := CompilerC7.seed_decodes P code hadm hcode
      have hzero := congrFun hdecode (0 : Position 2)
      rw [CompilerC7.code_decodeSeed_apply code hadm] at hzero
      change (PaperCommitResidual.representation P code).represented
          GridLayout.slice
          ((PaperCommitResidual.simulator P code).seedState.1) 0 =
        some (CompilerC7.seedTargetTile code) at hzero
      exact hzero
    have hzero : Position.translate (Side4.dir s).opposite.step
        (Side4.dir s).step = (0 : Position 2) := by
      rw [Direction.step_opposite]
      ext i
      simp [Position.translate]
    unfold contribution
    rw [hzero, hrepr]
    change 0 < bondStrength code.gluePhysics.interactionLaw
      (SideEncoder.tileAt code j) (CompilerC7.seedTargetTile code)
        (Side4.dir s).opposite
    exact hB

/-- At the origin, a nonzero direction has no decoded seed parent, so the
same state supplies a negative witness for the seam. -/
theorem not_launchedFrom_seed_at_origin (e : Direction 2) :
    ¬ launchedFrom P code e (0 : Position 2)
      (PaperCommitResidual.simulator P code).seedState := by
  intro h
  rcases h with ⟨s, _he, hparent, _hin⟩
  have hnot := parentDecoded_seed_nonzero P code
    (q := e.step) (Direction.step_ne_zero e)
  apply hnot
  simpa [Position.translate] using hparent

/-- The negative witness lifted to the actual `AnchorBuildStages` seam. -/
theorem not_launched_seed_at_origin (hcode : code.Valid)
    (t : TileType 2 (GluePort code.Label)) :
    ¬ Launched P code hcode (0 : Position 2) t
      (PaperCommitResidual.simulator P code).seedState := by
  intro h
  rcases h with ⟨e, hfrom, _hpositive⟩
  exact not_launchedFrom_seed_at_origin P code e hfrom

/-- If a seed side is written, one of its concrete entries supplies a
positive C7 seam witness in the compiled seed state. -/
theorem exists_launched_seed_of_writesSide
    (hadm : CompilerC7.Admissible code) (hcode : code.Valid)
    (s : Side4) (hs : CompilerC7.writesSide code s = true) :
    ∃ j : Fin (CompilerC7.nT code),
      Launched P code hcode ((Side4.dir s).step)
        (SideEncoder.tileAt code j)
        (PaperCommitResidual.simulator P code).seedState := by
  unfold CompilerC7.writesSide at hs
  simp only [decide_eq_true_eq] at hs
  rcases hs with ⟨j, hj⟩
  exact ⟨j, launched_seed_of_mark P code hadm hcode s j hj⟩

end C7BuildStages
end Paper
end Section4
end Tile

namespace Tile.Section4.Paper.C7BuildStages
#print axioms c7_anchorBuildOneBlock
#print axioms inputSupersidePresent_seed
#print axioms launched_seed_of_mark
#print axioms not_launched_seed_at_origin
end Tile.Section4.Paper.C7BuildStages
