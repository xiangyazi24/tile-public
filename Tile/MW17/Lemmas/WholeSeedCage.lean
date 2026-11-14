/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.UniversalEastFence
import Tile.MW17.Lemmas.M2Core
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
WholeSeedCage. Confine the WHOLE original source seed in BOTH physical axes
using only the existing full-domain persistent ProductionCore.

No supplied seed-image origin equality/axiom.
No shrinking the source seed to a singleton root.
No terminal-only clean condition, no vertical Alive.
No alteration of the original 2D temperature-one system or T_N.

The intermediate source-preimage alpha is allowed to be finite or omega
producible, exactly as in hcore.complete / System.Producible.
-/

namespace MW17
namespace WholeSeedCage

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

/-- Original Core COMPLETENESS at the genuine target seed, together
    with immutable growth and the original R.valid, forces the
    represented WHOLE source seed below the target's singleton seed.

    We do not claim equality of images or even that the source
    seed already decodes the origin. -/
theorem core_represented_source_seed_le_target_seed
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    Configuration.IsSubconfiguration
      (R.represented (SliceEmbedding.sameDimension 2) S.seed)
      (FlippedL.seed.{u} N) := by
  -- The source preimage is obtained by the ACTUAL Core.complete field,
  -- not from a separate seed-decoding assumption.
  obtain ⟨alpha, halpha, himage⟩ :=
    hcore.complete (FlippedL.system.{u} N).seedState
      (System.seed_producible _)
  have hseedSub :
      Configuration.IsSubconfiguration S.seed alpha.1 :=
    System.Produces.isSubconfiguration S halpha
  have himageSub :=
    R.represented_mono (SliceEmbedding.sameDimension 2) hseedSub
  -- FlippedL.system.seedState.1 is definitionally FlippedL.seed N.
  change R.represented (SliceEmbedding.sameDimension 2) alpha.1 =
    FlippedL.seed.{u} N at himage
  rw [himage] at himageSub
  exact himageSub

/-- A decoded original WHOLE-seed macroblock can only be the
    target origin. The represented source seed may also be empty. -/
theorem core_source_seed_decodes_only_origin
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    {q : Pos} {target : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hdecode :
      R.represented (SliceEmbedding.sameDimension 2) S.seed q =
        some target) :
    q = Position.origin := by
  have htarget :
      FlippedL.seed.{u} N q = some target :=
    (core_represented_source_seed_le_target_seed
      S N m R hcore) q target hdecode
  by_contra hne
  rw [FlippedL.seed,
    System.SingletonRoot.raw_of_ne _ hne] at htarget
  cases htarget

/-- Every occupied original seed macroblock has both full-grid
    coordinates in [-1,1]. The origin-pinned clean case is explicitly
    included; a nonorigin occupied macroblock needs an ACTUALLY
    represented target-seed origin within one native grid FACE. -/
theorem core_whole_seed_block_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (srcTile : TileType 2 (GluePort Label))
    (hseed : S.seed p = some srcTile) :
    (-1 : ℤ) ≤ blockIndex m p 0 ∧
      blockIndex m p 0 ≤ 1 ∧
      (-1 : ℤ) ≤ blockIndex m p 1 ∧
      blockIndex m p 1 ≤ 1 := by
  have hseedProd : S.Producible S.seedState :=
    System.seed_producible S
  have hpOcc : S.seedState.1 p ≠ none := by
    change S.seed p ≠ none
    rw [hseed]
    simp
  have hblockOcc :
      OccupiedBlock m S.seedState.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical S.seedState.1 _).mpr
      ⟨p, (mem_cells_iff m _ p).mpr rfl, hpOcc⟩

  by_cases hzero : blockIndex m p = Position.origin
  · -- The native origin block has quotient coordinates zero on BOTH axes.
    rw [hzero]
    simp only [Position.origin_apply]
    omega
  · obtain ⟨q, hrepresented, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean S.seedState hseedProd)
        hzero hblockOcc
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨target, hdecoded⟩ :=
      Option.ne_none_iff_exists'.mp hrepresented
    have hqOrigin : q = Position.origin :=
      core_source_seed_decodes_only_origin S N m R hcore
        (q := q) (target := target) (by
          simpa only [Tile.ATAM.System.seedState] using hdecoded)
    rw [hqOrigin] at hface
    rcases hface with heq | ⟨e, he⟩
    · -- Same macroblock as the represented target seed origin.
      rw [heq]
      simp only [Position.origin_apply]
      omega
    · -- Exactly ONE of east, west, north, south; not diagonal fuzz.
      have hx := congrFun he (0 : Fin 2)
      have hy := congrFun he (1 : Fin 2)
      simp only [Position.translate_apply,
        Position.origin_apply] at hx hy
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, east_step_one,
          west_step_zero, west_step_one,
          north_step_zero, north_step_one,
          south_step_zero, south_step_one] at hx hy <;>
        omega

/-- WHOLE ORIGINAL SOURCE SEED, including every original root/resident
    and arbitrary finite stable seed shape: exact physical box
        [-m,2m) × [-m,2m).
    We use native Euclidean block indexing, valid also at negative
    coordinates and at m=1. No target-seed image assumption. -/
theorem core_whole_original_seed_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (srcTile : TileType 2 (GluePort Label))
    (hseed : S.seed p = some srcTile) :
    -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧
      -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m := by
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ :=
    core_whole_seed_block_cage S N m R hcore p srcTile hseed

  have hcoordX :=
    coordinate_bounds_of_blockIndex_eq m p (0 : Fin 2)
      (blockIndex m p 0) rfl
  have hcoordY :=
    coordinate_bounds_of_blockIndex_eq m p (1 : Fin 2)
      (blockIndex m p 1) rfl
  have hscale : 0 ≤ scaleInt m := le_of_lt (scaleInt_pos m)

  have hmulXlo :
      scaleInt m * (-1 : ℤ) ≤
        scaleInt m * blockIndex m p 0 :=
    mul_le_mul_of_nonneg_left hxlo hscale
  have hmulXhi :
      scaleInt m * (blockIndex m p 0 + 1) ≤
        scaleInt m * (2 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) hscale
  have hmulYlo :
      scaleInt m * (-1 : ℤ) ≤
        scaleInt m * blockIndex m p 1 :=
    mul_le_mul_of_nonneg_left hylo hscale
  have hmulYhi :
      scaleInt m * (blockIndex m p 1 + 1) ≤
        scaleInt m * (2 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) hscale

  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      -scaleInt m = scaleInt m * (-1 : ℤ) := by ring
      _ ≤ scaleInt m * blockIndex m p 0 := hmulXlo
      _ ≤ p 0 := hcoordX.1
  · calc
      p 0 < scaleInt m * (blockIndex m p 0 + 1) := hcoordX.2
      _ ≤ scaleInt m * (2 : ℤ) := hmulXhi
      _ = 2 * scaleInt m := by ring
  · calc
      -scaleInt m = scaleInt m * (-1 : ℤ) := by ring
      _ ≤ scaleInt m * blockIndex m p 1 := hmulYlo
      _ ≤ p 1 := hcoordY.1
  · calc
      p 1 < scaleInt m * (blockIndex m p 1 + 1) := hcoordY.2
      _ ≤ scaleInt m * (2 : ℤ) := hmulYhi
      _ = 2 * scaleInt m := by ring

/-- Universal support formulation: not merely one chosen seed root. -/
theorem core_whole_original_seed_support_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∀ p ∈ S.seed.support,
      -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧
        -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m := by
  intro p hp
  obtain ⟨srcTile, hseed⟩ := Option.ne_none_iff_exists'.mp hp
  exact core_whole_original_seed_cage
    S N m R hcore p srcTile hseed

/-- No occupied original seed resident exists at or to the east of
    the physical line x=2m. Applies to ANY future requested position,
    regardless of its y-coordinate or the source's future history. -/
theorem core_whole_seed_vacant_of_x_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (hx : 2 * scaleInt m ≤ p 0) :
    S.seed p = none := by
  cases hval : S.seed p with
  | none => rfl
  | some srcTile =>
      have hbound :=
        core_whole_original_seed_cage
          S N m R hcore p srcTile hval
      have : False := by omega
      exact this.elim

/-- The analogous seed-vacancy statement above y=2m, useful
    independently of the one-copy east shift. -/
theorem core_whole_seed_vacant_of_y_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (hy : 2 * scaleInt m ≤ p 1) :
    S.seed p = none := by
  cases hval : S.seed p with
  | none => rfl
  | some srcTile =>
      have hbound :=
        core_whole_original_seed_cage
          S N m R hcore p srcTile hval
      have : False := by omega
      exact this.elim

/-- Whole-seed-fresh tail from a purely PHYSICAL east placement bound.
    No user-supplied seed-image property is needed. -/
theorem core_whole_seed_fresh_tail_of_x_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (tail : List (PTile Label))
    (hEast : ∀ w ∈ tail, 2 * scaleInt m ≤ w.1 0) :
    ∀ w ∈ tail, S.seed w.1 = none := by
  intro w hw
  exact core_whole_seed_vacant_of_x_ge_two_m
    S N m R hcore w.1 (hEast w hw)

/-- Application: derive the SEED-FRESHNESS input of the already
    remotely verified whole-unlike separator from the actual Core.
    No caller-supplied seed image or seed-freshness axiom;
    only a REAL positive simple typed source-fence escape word
    and its physical east-position receipt are requested.

    The universal SOURCE fence is already derived by UniversalEastFence from
    hcore.sound / hcore.clean for ALL source-producible states. -/
theorem core_whole_unlike_separator_of_east_tail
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
    (hEast : ∀ w ∈ tail, 2 * scaleInt m ≤ w.1 0) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact UniversalEastFence.core_whole_unlike_separates_escape_root_of_seed_fresh
    S N m R hcore htemp gamma hgamma root tail
    hroot hchain hnodup hinventory hescape
    (core_whole_seed_fresh_tail_of_x_ge_two_m
      S N m R hcore tail hEast)

end WholeSeedCage
end MW17

#print axioms MW17.WholeSeedCage.core_represented_source_seed_le_target_seed
#print axioms MW17.WholeSeedCage.core_source_seed_decodes_only_origin
#print axioms MW17.WholeSeedCage.core_whole_seed_block_cage
#print axioms MW17.WholeSeedCage.core_whole_original_seed_cage
#print axioms MW17.WholeSeedCage.core_whole_original_seed_support_cage
#print axioms MW17.WholeSeedCage.core_whole_seed_vacant_of_x_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_seed_vacant_of_y_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_seed_fresh_tail_of_x_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_unlike_separator_of_east_tail
