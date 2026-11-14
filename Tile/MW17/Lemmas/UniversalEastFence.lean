/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.WholeMismatchSeparator
import Tile.MW17.Lemmas.M2Core
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
UniversalEastFence. The GLOBAL physical east fence from the UNCHANGED all-state Core.

Every target-occupied cell in T_N has x <= N+1, including
the unbounded vertical arm. Every occupied source macroblock is
origin-pinned or within ONE full-grid face of an occupied
represented target macroblock. Euclidean block coordinates convert
the macroblock x <= N+2 into physical x < (N+3)*m.

No terminality, special seed, horizontal/vertical Alive, modified
glue law, or restricted inventory is used in this fence lemma.
The final applications use the remote-verified WholeMismatchSeparator separator.
-/

namespace MW17
namespace UniversalEastFence

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

/-- ALL occupied target cells of the original flipped L have x <= N+1.
    Its vertical arm is infinite, but its horizontal projection is not. -/
theorem flippedL_lpos_x_le (N n : ℕ) :
    (FlippedL.lpos N n) 0 <= (N : ℤ) + 1 := by
  rcases FlippedL.lpos_coords N n with
      ⟨hn, hx, _⟩ | ⟨_, hx, _⟩
  · rw [hx]
    omega
  · rw [hx]

/-- Macroblock form of the UNIVERSAL source east bound. This is for an
    arbitrary ACTUALLY producible source state, not just one chosen gamma.

    The origin-only clean disjunct is handled first; for a nonorigin
    block, all four original physical face directions are handled.
    In particular this does not widen one-face fuzz to diagonal fuzz. -/
theorem core_occupied_block_x_le
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (st : S.State) (hst : S.Producible st)
    (p : Pos) (hp : st.1 p ≠ none) :
    blockIndex m p 0 <= (N : ℤ) + 2 := by
  have hoccupied :
      OccupiedBlock m st.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical st.1 _).mpr
      ⟨p, (mem_cells_iff m _ p).mpr rfl, hp⟩
  by_cases hzero : blockIndex m p = Position.origin
  · -- Original origin-pinned clean case, valid for negative coordinates.
    rw [hzero]
    simp only [Position.origin_apply]
    omega
  · -- Full-grid ONE-face-neighbor case, in this SAME state st.
    obtain ⟨q, hq, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean st hst) hzero hoccupied
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn⟩ :=
      img_lpos hcore hst (q := q) (t := t) (by simpa using ht)
    have htargetX : q 0 <= (N : ℤ) + 1 := by
      rw [hn]
      exact flippedL_lpos_x_le N n
    rcases hface with heq | ⟨e, he⟩
    · rw [heq]
      omega
    · have h0 := congrFun he (0 : Fin 2)
      simp only [Position.translate_apply] at h0
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, west_step_zero,
          north_step_zero, south_step_zero] at h0 <;>
        omega

/-- Exact GLOBAL physical east fence for all source-producible states.
    This is the input required by the already kernel-passed WholeMismatchSeparator primitive.

    In contrast with a terminal-only assertion, the source state st is
    an arbitrary element of S.Producible, including omega states. -/
theorem core_universal_physical_east_fence
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∀ st : S.State, S.Producible st →
      ∀ p : Pos, st.1 p ≠ none →
        p 0 <= ((N : ℤ) + 3) * scaleInt m - 1 := by
  intro st hst p hp
  have hb :
      blockIndex m p 0 <= (N : ℤ) + 2 :=
    core_occupied_block_x_le S N m R hcore st hst p hp
  have hphysical :
      p 0 < scaleInt m * (blockIndex m p 0 + 1) :=
    (coordinate_bounds_of_blockIndex_eq m p (0 : Fin 2)
      (blockIndex m p 0) rfl).2
  have hblockPlus :
      blockIndex m p 0 + 1 <= (N : ℤ) + 3 := by omega
  have hscaled :
      scaleInt m * (blockIndex m p 0 + 1) <=
        scaleInt m * ((N : ℤ) + 3) :=
    mul_le_mul_of_nonneg_left hblockPlus
      (le_of_lt (scaleInt_pos m))
  have hx : p 0 < ((N : ℤ) + 3) * scaleInt m := by
    calc
      p 0 < scaleInt m * (blockIndex m p 0 + 1) := hphysical
      _ <= scaleInt m * ((N : ℤ) + 3) := hscaled
      _ = ((N : ℤ) + 3) * scaleInt m := mul_comm _ _
  omega

/-- The remote-passed FULL unlike-set separator, with its previously
    EXPLICIT universal source-fence hypothesis now fully discharged
    from the original ProductionCore. The seed-vacancy premise below
    concerns ALL mismatch positions in the WHOLE original seed.

    Root exclusion from B is proved by WholeMismatchSeparator from path NoDup,
    not assumed here. No nonreachability hypothesis is passed in. -/
theorem core_whole_unlike_separates_escape_root
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (hescape :
      ∃ endpoint ∈ tail,
        ((N : ℤ) + 3) * scaleInt m - 1 < endpoint.1 0)
    (hseedAvoid :
      ∀ p ∈ WholeMismatchSeparator.wholeUnlikePositions S gamma tail,
        S.seed p = none) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact WholeMismatchSeparator.whole_unlike_separates_escape_root
    S htemp gamma hgamma root tail
    hroot hchain hnodup hinventory
    (((N : ℤ) + 3) * scaleInt m - 1)
    (core_universal_physical_east_fence S N m R hcore)
    hescape hseedAvoid

/-- Same CORE-DERIVED separator when EVERY requested tail position
    is seed-vacant. This suffices to establish whole-seed avoidance
    of the FINITE set of ALL unlike old intersections.

    This is the natural interface for the actual first-cut translated
    suffix (the source analysis/the source analysis); no caller-supplied source fence is used. -/
theorem core_whole_unlike_separates_escape_root_of_seed_fresh
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (hescape :
      ∃ endpoint ∈ tail,
        ((N : ℤ) + 3) * scaleInt m - 1 < endpoint.1 0)
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact WholeMismatchSeparator.whole_unlike_separates_escape_root_of_seed_fresh
    S htemp gamma hgamma root tail
    hroot hchain hnodup hinventory
    (((N : ℤ) + 3) * scaleInt m - 1)
    (core_universal_physical_east_fence S N m R hcore)
    hescape hseedFresh

end UniversalEastFence
end MW17

#print axioms MW17.UniversalEastFence.flippedL_lpos_x_le
#print axioms MW17.UniversalEastFence.core_occupied_block_x_le
#print axioms MW17.UniversalEastFence.core_universal_physical_east_fence
#print axioms MW17.UniversalEastFence.core_whole_unlike_separates_escape_root
#print axioms MW17.UniversalEastFence.core_whole_unlike_separates_escape_root_of_seed_fresh
