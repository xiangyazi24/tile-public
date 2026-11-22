/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Modes

/-!
# The two universal certificates

One `ExactPatchRefinementCertificate` per environment mode, obtained from the
the source analysis reflection capstone. No second checker schema is introduced.

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).
No claim is made about a multi-bit gadget, the fixed universal tile set, or
Theorem 1.3.

## The exact candidate equalities are the pivot

The enabled set at each reachable state follows from the occupied support path,
its exposed faces and the fixed-face inventory receivers. Checker soundness and
completeness transport those semantic facts to the exact finite candidate sets:

```
candidates (spec mode0) system state0  = {(downCell, downTile)}
candidates (spec mode1) system state1  = {(upCell,   upTile)}
```

Everything the gadget claims about determinism, cross-mode exclusion and the
absence of losing branches is a corollary of those two equalities together with
the emptiness of the candidate set at the finished states. That is the
difference between recording `card = 1` and proving *which* candidate it is.

## On `Loser`

`Loser` is the empty predicate here, and that is reported as what it is. The
wrong branch is removed by a **static** blocker present in the initial state,
so it is eliminated *before the first attachment* and no losing branch is ever
created. The certificate's `loser_disjoint` and `loser_no_exposed_port`
projections therefore hold vacuously; they are not presented as a non-trivial
verification of real losing branches. `no_loser_candidate` and
`unique_candidate_at_correct_output` below are the positive statements that
make the vacuity explicit.
-/

namespace Tile
namespace Gadgets
namespace BitReader

open Tile.ATAM
open Tile.Checker


-- Candidate transport stays opaque; semantic local faces establish the exact sets.
attribute [local irreducible] candidates

/-- The temperature-one attachment law, exposing one supporting face only. -/
private theorem reader_canAttach_local (st : system.State) (p : Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    system.CanAttach st p t ↔
      t ∈ tileSet ∧ st.1 p = none ∧
        ∃ (d : Geometry.Direction 3) (u : TileType 3 (GluePort Glue)) (g : Glue),
          st.1 (Geometry.Position.translate d.step p) = some u ∧
            t d = some g ∧ u d.opposite = some g := by
  change (t ∈ tileSet ∧ EnabledAt 1 gluePhysics.interactionLaw st.1 p t) ↔ _
  rw [enabledAt_one_iff]
  constructor
  · rintro ⟨ht, hv, d, hs⟩
    change 0 < contribution gluePhysics.interactionLaw st.1 p t d at hs
    cases hq : st.1 (Geometry.Position.translate d.step p) with
    | none => simp only [contribution, hq] at hs; omega
    | some u =>
        have hb : 0 < gluePhysics.bond (t d) (u d.opposite) := by
          simpa only [contribution, hq, bondStrength, GluePhysics.interactionLaw] using hs
        obtain ⟨g, hg, hu, _⟩ := (GluePhysics.bond_pos_iff gluePhysics _ _).mp hb
        exact ⟨ht, hv, d, u, g, hq, hg, hu⟩
  · rintro ⟨ht, hv, d, u, g, hq, hg, hu⟩
    refine ⟨ht, hv, d, ?_⟩
    change 0 < contribution gluePhysics.interactionLaw st.1 p t d
    simp only [contribution, hq]
    change 0 < gluePhysics.bond (t d) (u d.opposite)
    exact (GluePhysics.bond_pos_iff gluePhysics _ _).mpr ⟨g, hg, hu, Nat.one_pos⟩

/-- Coordinate normalization uses the three entries, not a scanned-cell census. -/
private theorem reader_translate_vec (d : Geometry.Direction 3) (a b c : ℤ) :
    Geometry.Position.translate d.step ![a, b, c] =
      ![d.step 0 + a, d.step 1 + b, d.step 2 + c] := by
  funext i
  fin_cases i <;> rfl

/-- The occupied support path has only its reading socket and entrance exposed. -/
private theorem raw0_open_face {q : Geometry.Position 3}
    {u : TileType 3 (GluePort Glue)} {d : Geometry.Direction 3} {g : Glue}
    (hq : raw0 q = some u) (hg : u d = some g)
    (hv : raw0 (Geometry.Position.translate d.step q) = none) :
    (q = armCell ∧ d = zm ∧ g = .D) ∨
      (q = entranceCell ∧ d = xm ∧ g = .OE) := by
  have hc : q ∈ cells0 := by
    rw [← raw0_support]
    change raw0 q ≠ none
    intro h
    rw [h] at hq
    cases hq
  simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals simp [raw0, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
    upCell, downCell, pt] at hq
  all_goals subst u
  all_goals rcases d with ⟨axis, sign⟩
  all_goals fin_cases axis <;> cases sign
  all_goals simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
    upCell, downCell, pt, reader_translate_vec] at hv
  all_goals simp_all [raw0, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile,
      block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]

/-- The occupied support path has only its reading socket and entrance exposed. -/
private theorem raw1_open_face {q : Geometry.Position 3}
    {u : TileType 3 (GluePort Glue)} {d : Geometry.Direction 3} {g : Glue}
    (hq : raw1 q = some u) (hg : u d = some g)
    (hv : raw1 (Geometry.Position.translate d.step q) = none) :
    (q = armCell ∧ d = zp ∧ g = .U) ∨
      (q = entranceCell ∧ d = xm ∧ g = .OE) := by
  have hc : q ∈ cells1 := by
    rw [← raw1_support]
    change raw1 q ≠ none
    intro h
    rw [h] at hq
    cases hq
  simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals simp [raw1, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
    upCell, downCell, pt] at hq
  all_goals subst u
  all_goals rcases d with ⟨axis, sign⟩
  all_goals fin_cases axis <;> cases sign
  all_goals simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
    upCell, downCell, pt, reader_translate_vec] at hv
  all_goals simp_all [raw1, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile,
      block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]

/-- Fixed-face inventory fiber, by the ten source constructors. -/
private theorem receiver_D {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) (hg : t zp = some .D) : t = downTile := by
  simp only [tileSet, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals simp [armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
    sel1Tile, supp1Tile, block1Tile, xp, xm, yp, ym, zp, zm] at hg

/-- Fixed-face inventory fiber, by the ten source constructors. -/
private theorem receiver_U {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) (hg : t zm = some .U) : t = upTile := by
  simp only [tileSet, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals simp [armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
    sel1Tile, supp1Tile, block1Tile, xp, xm, yp, ym, zp, zm] at hg

/-- Fixed-face inventory fiber, by the ten source constructors. -/
private theorem no_receiver_OE {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) (hg : t xp = some .OE) : False := by
  simp only [tileSet, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
    sel1Tile, supp1Tile, block1Tile, xp, xm, yp, ym, zp, zm] at hg

/-- Fixed-face inventory fiber, by the ten source constructors. -/
private theorem no_receiver_OD {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) (hg : t xm = some .OD) : False := by
  simp only [tileSet, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
    sel1Tile, supp1Tile, block1Tile, xp, xm, yp, ym, zp, zm] at hg

/-- Fixed-face inventory fiber, by the ten source constructors. -/
private theorem no_receiver_OU {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) (hg : t xm = some .OU) : False := by
  simp only [tileSet, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
    sel1Tile, supp1Tile, block1Tile, xp, xm, yp, ym, zp, zm] at hg

private theorem reversed_neighbor (p : Geometry.Position 3) (d : Geometry.Direction 3) :
    Geometry.Position.translate d.opposite.step
      (Geometry.Position.translate d.step p) = p := by
  rw [Geometry.Direction.step_opposite, Geometry.Position.translate_neg]

/-- Semantic uniqueness follows from the path socket and its oriented receiver. -/
private theorem initial0_only {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : system.CanAttach state0 p t) : p = downCell ∧ t = downTile := by
  obtain ⟨ht, hv, d, u, g, hq, hg, hu⟩ := (reader_canAttach_local state0 p t).mp h
  rw [state0_val] at hv hq
  have hback := reversed_neighbor p d
  have hfree : raw0 (Geometry.Position.translate d.opposite.step
      (Geometry.Position.translate d.step p)) = none := by rw [hback]; exact hv
  rcases raw0_open_face hq hu hfree with ⟨hqpos, hd, hglue⟩ | ⟨_, hd, hglue⟩
  · subst g
    have hp : p = downCell := by
      rw [hqpos, hd, ← step_arm_down] at hback
      exact hback.symm
    have he : d = zp := by
      have hh := congrArg Geometry.Direction.opposite hd
      rw [Geometry.Direction.opposite_opposite] at hh
      simpa only [xp, xm, zp, zm,
        Geometry.Direction.opposite, Geometry.AxisSign.opposite] using hh
    exact ⟨hp, receiver_D ht (by simpa only [he] using hg)⟩
  · subst g
    have he : d = xp := by
      have hh := congrArg Geometry.Direction.opposite hd
      rw [Geometry.Direction.opposite_opposite] at hh
      simpa only [xp, xm,
        Geometry.Direction.opposite, Geometry.AxisSign.opposite] using hh
    exact (no_receiver_OE ht (by simpa only [he] using hg)).elim

/-- Independent existence: one vacant socket and its arm bond, without enumeration. -/
private theorem initial0_attach : system.CanAttach state0 downCell downTile := by
  apply (reader_canAttach_local state0 downCell downTile).mpr
  refine ⟨?_, ?_, zp, armTile, .D, ?_, ?_, ?_⟩
  · simp [tileSet]
  · rw [state0_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw0, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · rw [state0_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw0, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · rfl
  · rfl

/-- Semantic uniqueness follows from the path socket and its oriented receiver. -/
private theorem initial1_only {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : system.CanAttach state1 p t) : p = upCell ∧ t = upTile := by
  obtain ⟨ht, hv, d, u, g, hq, hg, hu⟩ := (reader_canAttach_local state1 p t).mp h
  rw [state1_val] at hv hq
  have hback := reversed_neighbor p d
  have hfree : raw1 (Geometry.Position.translate d.opposite.step
      (Geometry.Position.translate d.step p)) = none := by rw [hback]; exact hv
  rcases raw1_open_face hq hu hfree with ⟨hqpos, hd, hglue⟩ | ⟨_, hd, hglue⟩
  · subst g
    have hp : p = upCell := by
      rw [hqpos, hd, ← step_arm_up] at hback
      exact hback.symm
    have he : d = zm := by
      have hh := congrArg Geometry.Direction.opposite hd
      rw [Geometry.Direction.opposite_opposite] at hh
      simpa only [xp, xm, zp, zm,
        Geometry.Direction.opposite, Geometry.AxisSign.opposite] using hh
    exact ⟨hp, receiver_U ht (by simpa only [he] using hg)⟩
  · subst g
    have he : d = xp := by
      have hh := congrArg Geometry.Direction.opposite hd
      rw [Geometry.Direction.opposite_opposite] at hh
      simpa only [xp, xm,
        Geometry.Direction.opposite, Geometry.AxisSign.opposite] using hh
    exact (no_receiver_OE ht (by simpa only [he] using hg)).elim

/-- Independent existence: one vacant socket and its arm bond, without enumeration. -/
private theorem initial1_attach : system.CanAttach state1 upCell upTile := by
  apply (reader_canAttach_local state1 upCell upTile).mpr
  refine ⟨?_, ?_, zm, armTile, .U, ?_, ?_, ?_⟩
  · simp [tileSet]
  · rw [state1_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw1, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · rw [state1_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw1, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · rfl
  · rfl

/-- One placement cannot expose a new matching input if each new face is capped
or has no receiver in the unchanged inventory. -/
private theorem placed_output_terminal (before after : system.State)
    (cell : Geometry.Position 3) (placed : TileType 3 (GluePort Glue))
    (hafter : after.1 = before.1.place cell placed)
    (hunique : ∀ p t, system.CanAttach before p t → p = cell ∧ t = placed)
    (hfaces : ∀ (e : Geometry.Direction 3) (g : Glue), placed e = some g →
      (∃ u, before.1 (Geometry.Position.translate e.step cell) = some u) ∨
        (∀ t ∈ tileSet, t e.opposite ≠ some g))
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : system.CanAttach after p t) : False := by
  obtain ⟨ht, hv, d, u, g, hq, hg, hu⟩ := (reader_canAttach_local after p t).mp h
  have hp : p ≠ cell := by
    intro he
    subst p
    rw [hafter, Configuration.place_same] at hv
    cases hv
  rw [hafter, Configuration.place_of_ne _ _ hp] at hv
  by_cases he : Geometry.Position.translate d.step p = cell
  · rw [hafter, he, Configuration.place_same] at hq
    have huu : u = placed := (Option.some.inj hq).symm
    subst u
    rcases hfaces d.opposite g hu with ⟨v, hv'⟩ | hnone
    · have hb : Geometry.Position.translate d.opposite.step cell = p := by
        rw [← he]
        exact reversed_neighbor p d
      rw [hb, hv] at hv'
      cases hv'
    · apply hnone t ht
      simpa only [Geometry.Direction.opposite_opposite] using hg
  · rw [hafter, Configuration.place_of_ne _ _ he] at hq
    have hold : system.CanAttach before p t :=
      (reader_canAttach_local before p t).mpr ⟨ht, hv, d, u, g, hq, hg, hu⟩
    exact hp (hunique p t hold).1

private theorem output0_faces (e : Geometry.Direction 3) (g : Glue)
    (hg : downTile e = some g) :
    (∃ u, state0.1 (Geometry.Position.translate e.step downCell) = some u) ∨
      (∀ t ∈ tileSet, t e.opposite ≠ some g) := by
  simp only [downTile] at hg
  split_ifs at hg with hin hout
  · left
    refine ⟨armTile, ?_⟩
    rw [hin, state0_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw0, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · right
    have hglue : g = .OD := (Option.some.inj hg).symm
    subst g
    intro t ht
    intro h
    apply no_receiver_OD ht
    simpa only [hout, xp, xm, Geometry.Direction.opposite,
      Geometry.AxisSign.opposite] using h

private theorem output1_faces (e : Geometry.Direction 3) (g : Glue)
    (hg : upTile e = some g) :
    (∃ u, state1.1 (Geometry.Position.translate e.step upCell) = some u) ∨
      (∀ t ∈ tileSet, t e.opposite ≠ some g) := by
  simp only [upTile] at hg
  split_ifs at hg with hin hout
  · left
    refine ⟨armTile, ?_⟩
    rw [hin, state1_val]
    simp only [armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, reader_translate_vec]
    simp [raw1, armTile, entranceTile, upTile, downTile, sel0Tile, supp0Tile, block0Tile,
      sel1Tile, supp1Tile, block1Tile, armCell, entranceCell, selCell, supp0Cell, supp1Cell,
      upCell, downCell, pt, xp, xm, yp, ym, zp, zm, reader_translate_vec,
      Geometry.Direction.step, Pi.single_apply, Geometry.AxisSign.coefficient]
  · right
    have hglue : g = .OU := (Option.some.inj hg).symm
    subst g
    intro t ht
    intro h
    apply no_receiver_OU ht
    simpa only [hout, xp, xm, Geometry.Direction.opposite,
      Geometry.AxisSign.opposite] using h

/-! ## 1. The exact enabled sets -/

/-- **Mode 0: exactly one attachment is enabled at the initial state**, and it
is the correct down branch. Proved from the oriented support socket. -/
theorem candidates0_eq :
    candidates (spec mode0) system state0 = {(downCell, downTile)} := by
  apply Finset.ext
  rintro ⟨p, t⟩
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hp, ht⟩ := initial0_only (canAttach_of_mem_candidates (spec mode0) system h)
    exact Prod.ext hp ht
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact mem_candidates_of_canAttach (spec mode0) system admissible0.confined
      initial0_attach

/-- **Mode 1: exactly one attachment is enabled**, the correct up branch. -/
theorem candidates1_eq :
    candidates (spec mode1) system state1 = {(upCell, upTile)} := by
  apply Finset.ext
  rintro ⟨p, t⟩
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hp, ht⟩ := initial1_only (canAttach_of_mem_candidates (spec mode1) system h)
    exact Prod.ext hp ht
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact mem_candidates_of_canAttach (spec mode1) system admissible1.confined
      initial1_attach

/-- The enabled attachment of mode 0, as a semantic fact. Soundness of the
enumerator, not completeness, so no scan is re-run. -/
theorem canAttach0 : system.CanAttach state0 downCell downTile :=
  canAttach_of_mem_candidates (spec mode0) system
    (by rw [candidates0_eq]; exact Finset.mem_singleton_self _)

/-- The enabled attachment of mode 1. -/
theorem canAttach1 : system.CanAttach state1 upCell upTile :=
  canAttach_of_mem_candidates (spec mode1) system
    (by rw [candidates1_eq]; exact Finset.mem_singleton_self _)

/-! ## 2. What the exact equalities give, stated as named theorems

These take enumerated membership as the hypothesis, which the exact equalities
discharge immediately. That is deliberate: phrasing them with `CanAttach`
instead would re-instantiate the foundation's completeness bridge on these
concrete constants and force the whole 380-pair scan to be re-evaluated inside
each proof. Nothing is weakened — the enumerated set *is* the semantic
successor relation here, by `Checker.mem_candidates_iff`, and the semantic
vacancy blocking is proved separately and directly by `mode0_blocks_up` and
`mode1_blocks_down`. Universal run results are consumed from the generic
certificate, which already speaks in terms of `candidates`. -/

/-- **Unique candidate at the correct output.** In mode 0 the only enumerated
placement is the correct down branch: no other cell and no other tile. -/
theorem unique_candidate_at_correct_output0
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode0) system state0) :
    p = downCell ∧ t = downTile := by
  rw [candidates0_eq, Finset.mem_singleton] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Mirror for mode 1. -/
theorem unique_candidate_at_correct_output1
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode1) system state1) :
    p = upCell ∧ t = upTile := by
  rw [candidates1_eq, Finset.mem_singleton] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Cross-mode exclusion.** No mode-1 support tile, and no mode-0 support
tile either, is ever enumerated in mode 0: the glue that would ground them is
exposed nowhere. This is the non-duplication property that keeps the correct
output cell competitor-free. -/
theorem no_cross_mode_candidate0
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode0) system state0) :
    t ≠ sel0Tile ∧ t ≠ supp0Tile ∧ t ≠ block0Tile ∧
      t ≠ sel1Tile ∧ t ≠ supp1Tile ∧ t ≠ block1Tile ∧
      t ≠ entranceTile ∧ t ≠ upTile := by
  obtain ⟨-, ht⟩ := unique_candidate_at_correct_output0 h
  subst ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Mirror for mode 1. -/
theorem no_cross_mode_candidate1
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode1) system state1) :
    t ≠ sel0Tile ∧ t ≠ supp0Tile ∧ t ≠ block0Tile ∧
      t ≠ sel1Tile ∧ t ≠ supp1Tile ∧ t ≠ block1Tile ∧
      t ≠ entranceTile ∧ t ≠ downTile := by
  obtain ⟨-, ht⟩ := unique_candidate_at_correct_output1 h
  subst ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The wrong branch is never enumerated.** In mode 0 the up branch tile is
never a candidate, because its only site is occupied by the static blocker;
`mode0_blocks_up` is the direct semantic statement of the same fact. -/
theorem upTile_not_candidate0 {p : Geometry.Position 3}
    (h : (p, upTile) ∈ candidates (spec mode0) system state0) : False := by
  obtain ⟨-, ht⟩ := unique_candidate_at_correct_output0 h
  exact absurd ht (by decide)

/-- Mirror: in mode 1 the down branch tile is never enumerated. -/
theorem downTile_not_candidate1 {p : Geometry.Position 3}
    (h : (p, downTile) ∈ candidates (spec mode1) system state1) : False := by
  obtain ⟨-, ht⟩ := unique_candidate_at_correct_output1 h
  exact absurd ht (by decide)

/-- **No losing candidate.** Every enumerated placement in mode 0 realizes the
correct output; there is nothing else to lose a race to. Together with
`mode0_blocks_up` this is why `Loser` can genuinely be the empty predicate. -/
theorem no_loser_candidate0
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode0) system state0) :
    (p, t) = (downCell, downTile) := by
  obtain ⟨hp, ht⟩ := unique_candidate_at_correct_output0 h
  simp [hp, ht]

/-- Mirror for mode 1. -/
theorem no_loser_candidate1
    {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (p, t) ∈ candidates (spec mode1) system state1) :
    (p, t) = (upCell, upTile) := by
  obtain ⟨hp, ht⟩ := unique_candidate_at_correct_output1 h
  simp [hp, ht]


/-! ## 3. The abstract layer

The abstract value is *read off the actual tiles*, not stipulated: a state is
`zero` once the down branch carries `downTile`, `one` once the up branch
carries `upTile`, and `waiting` before either. The invariant of each mode
excludes the wrong output, terminality means "no longer waiting", and the
output reading is the phase itself. -/

/-- The abstract state of the reader.

`both` exists so the abstraction cannot lose information: an earlier draft
tested the down cell first, so a state carrying *both* output tiles would have
read as `zero`, and the mode-0 invariant would then have masked a genuine wrong
output instead of excluding it. -/
inductive Phase | waiting | zero | one | both
  deriving DecidableEq, Repr

/-- The abstraction map, reading both real branch cells before deciding. -/
def phaseOf (st : system.State) : Phase :=
  let d := (st : RawAssembly 3 (GluePort Glue)) downCell = some downTile
  let u := (st : RawAssembly 3 (GluePort Glue)) upCell = some upTile
  if d then (if u then Phase.both else Phase.zero)
  else (if u then Phase.one else Phase.waiting)

/-- Abstract progress: either nothing changed, or the reader left `waiting`. -/
def PhaseRefines (a b : Phase) : Prop := a = b ∨ (a = Phase.waiting ∧ b ≠ Phase.waiting)

instance : DecidableRel PhaseRefines := fun a b => by
  unfold PhaseRefines; infer_instance

/-- The claim a placement realizes, read from the tile it places. -/
def claimOf (pt : Geometry.Position 3 × TileType 3 (GluePort Glue)) : Phase :=
  if pt.2 = downTile then Phase.zero
  else if pt.2 = upTile then Phase.one
  else Phase.waiting

/-! ## 4. The successor states, and the empty candidate sets -/

/-- The mode-0 state after the read. -/
def next0 : system.State :=
  ⟨raw0.place downCell downTile,
    by simpa only [system.attachState_val, state0_val] using
      (system.attachState state0 downCell downTile canAttach0).2⟩

/-- The mode-1 state after the read. -/
def next1 : system.State :=
  ⟨raw1.place upCell upTile,
    by simpa only [system.attachState_val, state1_val] using
      (system.attachState state1 upCell upTile canAttach1).2⟩

theorem next0_val :
    (next0 : RawAssembly 3 (GluePort Glue)) = raw0.place downCell downTile := rfl

/-- Bridge: the semantic attachment lands exactly on the explicit state. -/
theorem attach0_eq_next0 (h : system.CanAttach state0 downCell downTile) :
    system.attachState state0 downCell downTile h = next0 :=
  Subtype.ext (by rw [system.attachState_val, state0_val]; rfl)

theorem next1_val :
    (next1 : RawAssembly 3 (GluePort Glue)) = raw1.place upCell upTile := rfl

/-- Bridge for mode 1. -/
theorem attach1_eq_next1 (h : system.CanAttach state1 upCell upTile) :
    system.attachState state1 upCell upTile h = next1 :=
  Subtype.ext (by rw [system.attachState_val, state1_val]; rfl)

theorem phase_state0 : phaseOf state0 = Phase.waiting := by
  unfold phaseOf; rw [state0_val]; decide

theorem phase_next0 : phaseOf next0 = Phase.zero := by
  unfold phaseOf; rw [next0_val]; decide

theorem phase_state1 : phaseOf state1 = Phase.waiting := by
  unfold phaseOf; rw [state1_val]; decide

theorem phase_next1 : phaseOf next1 = Phase.one := by
  unfold phaseOf; rw [next1_val]; decide


/-- **Mode 0 is finished after the read: nothing further is enabled.** -/
theorem candidates_next0_eq : candidates (spec mode0) system next0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, t⟩ h
  apply placed_output_terminal state0 next0 downCell downTile
    (by rw [next0_val, state0_val])
    (fun _ _ h => initial0_only h) output0_faces (p := p) (t := t)
  exact canAttach_of_mem_candidates (spec mode0) system h

/-- **Mode 1 is finished after the read.** -/
theorem candidates_next1_eq : candidates (spec mode1) system next1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, t⟩ h
  apply placed_output_terminal state1 next1 upCell upTile
    (by rw [next1_val, state1_val])
    (fun _ _ h => initial1_only h) output1_faces (p := p) (t := t)
  exact canAttach_of_mem_candidates (spec mode1) system h

/-! ## 5. The two-state tables and the certificates -/

/-- Mode-0 table data: two encoded states, the declared start being the
initial one. -/
abbrev data0 : TableData (spec mode0) system where
  Encoded := Bool
  table := {false, true}
  decode := fun b => if b then next0 else state0
  DeclaredInitial := fun st => st = state0
  ClaimLabel := Phase
  claimDecEq := inferInstance
  claim := claimOf
  compatible := fun _ _ => false
  Abstract := Phase
  abstract := phaseOf
  Invariant := fun a => a ≠ Phase.one ∧ a ≠ Phase.both
  Refines := PhaseRefines
  guard := fun _ => {armCell}
  Loser := fun _ => False
  loserFootprint := fun _ => ∅
  winnerFuture := fun _ => reservedWinnerFuture0
  Terminal := fun a => a ≠ Phase.waiting
  OutputLabel := Phase
  output := id
  expectedOutput := Phase.zero
  invariantDec := fun _ => inferInstance
  refinesDec := inferInstance
  loserDec := fun _ => inferInstanceAs (Decidable False)
  terminalDec := fun _ => inferInstance
  outputDecEq := inferInstance

/-- Mode-1 table data. -/
abbrev data1 : TableData (spec mode1) system where
  Encoded := Bool
  table := {false, true}
  decode := fun b => if b then next1 else state1
  DeclaredInitial := fun st => st = state1
  ClaimLabel := Phase
  claimDecEq := inferInstance
  claim := claimOf
  compatible := fun _ _ => false
  Abstract := Phase
  abstract := phaseOf
  Invariant := fun a => a ≠ Phase.zero ∧ a ≠ Phase.both
  Refines := PhaseRefines
  guard := fun _ => {armCell}
  Loser := fun _ => False
  loserFootprint := fun _ => ∅
  winnerFuture := fun _ => reservedWinnerFuture1
  Terminal := fun a => a ≠ Phase.waiting
  OutputLabel := Phase
  output := id
  expectedOutput := Phase.one
  invariantDec := fun _ => inferInstance
  refinesDec := inferInstance
  loserDec := fun _ => inferInstanceAs (Decidable False)
  terminalDec := fun _ => inferInstance
  outputDecEq := inferInstance


/-! ## 6. Shallow readers for the two tables

Every clause below reaches the table only through these `rfl` lemmas and the
four candidate transports. That is not cosmetic. Asking the elaborator to see
`candidates … (data0.decode false)` and `candidates … state0` as definitionally
equal makes it unfold `candidates` on both sides and evaluate the whole scan,
which exhausts the heartbeat budget; rewriting with a named equation never
touches the enumerator. -/

@[simp] theorem data0_table : data0.table = ({false, true} : Finset Bool) := rfl
@[simp] theorem data1_table : data1.table = ({false, true} : Finset Bool) := rfl
@[simp] theorem data0_decode_false : data0.decode false = state0 := rfl
@[simp] theorem data0_decode_true : data0.decode true = next0 := rfl
@[simp] theorem data1_decode_false : data1.decode false = state1 := rfl
@[simp] theorem data1_decode_true : data1.decode true = next1 := rfl

theorem candidates_data0_false :
    candidates (spec mode0) system (data0.decode false) = {(downCell, downTile)} := by
  rw [data0_decode_false]; exact candidates0_eq

theorem candidates_data0_true :
    candidates (spec mode0) system (data0.decode true) = ∅ := by
  rw [data0_decode_true]; exact candidates_next0_eq

theorem candidates_data1_false :
    candidates (spec mode1) system (data1.decode false) = {(upCell, upTile)} := by
  rw [data1_decode_false]; exact candidates1_eq

theorem candidates_data1_true :
    candidates (spec mode1) system (data1.decode true) = ∅ := by
  rw [data1_decode_true]; exact candidates_next1_eq

/-! ## 7. The port audit, argued rather than decided

`portsDeclaredBool` quantifies over `footprint.outwardFaces`, and the kernel
cannot evaluate that quantifier. The outward family is produced by mapping the
`Direction` enumeration through `Direction.equivProd`, and deciding whether a
face in that image equals a declared port gets stuck inside `List.elem`; the
obstruction is the face comparison, not `ExposedPositiveGlue`, which reduces
fine. So the audit is carried out as an argument instead.

The shape is the same for all four states. Positive glue forces the face's cell
to be occupied, which pins it to one of the five or six cells of that state.
Each of the six directions at such a cell then falls into exactly one of three
buckets: the tile carries no glue there, so the hypothesis is absurd; the glue
points at an owned cell, so the face is not outward and `hf` is absurd; or the
glue crosses the boundary, and then the face is literally one of
`entrancePort`, `upPort`, `downPort`. Only three faces in the whole primitive
reach the third bucket — `entranceTile`'s `-x`, `upTile`'s `+x` and
`downTile`'s `+x` — which is exactly the claim the port declaration makes. -/

private theorem occupied_of_exposed {A : RawAssembly 3 (GluePort Glue)}
    {f : Geometry.Face 3} (hg : ExposedPositiveGlue system A f) : A f.cell ≠ none := by
  intro h
  unfold ExposedPositiveGlue at hg
  rw [h] at hg
  exact hg

theorem portsDeclared_raw0 :
    ∀ f ∈ footprint.outwardFaces, ExposedPositiveGlue system raw0 f → f ∈ ports := by
  intro f hf hg
  have hc : f.cell ∈ cells0 := by
    rw [← raw0_support]; exact occupied_of_exposed hg
  obtain ⟨c, ⟨i, s⟩⟩ := f
  simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> cases s <;>
    first
      | exact hg.elim
      | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
      | exact Finset.mem_insert_self _ _

theorem portsDeclared_next0 :
    ∀ f ∈ footprint.outwardFaces,
      ExposedPositiveGlue system (raw0.place downCell downTile) f → f ∈ ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hc : f.cell = downCell ∨ f.cell ∈ cells0 := by
    by_cases h : f.cell = downCell
    · exact Or.inl h
    · refine Or.inr ?_
      rw [← raw0_support]
      change raw0 f.cell ≠ none
      simpa [Configuration.place, h] using hne
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hc with rfl | hc
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | exact Finset.mem_insert_self _ _

theorem portsDeclared_raw1 :
    ∀ f ∈ footprint.outwardFaces, ExposedPositiveGlue system raw1 f → f ∈ ports := by
  intro f hf hg
  have hc : f.cell ∈ cells1 := by
    rw [← raw1_support]; exact occupied_of_exposed hg
  obtain ⟨c, ⟨i, s⟩⟩ := f
  simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> cases s <;>
    first
      | exact hg.elim
      | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
      | exact Finset.mem_insert_self _ _

theorem portsDeclared_next1 :
    ∀ f ∈ footprint.outwardFaces,
      ExposedPositiveGlue system (raw1.place upCell upTile) f → f ∈ ports := by
  intro f hf hg
  have hne := occupied_of_exposed hg
  have hc : f.cell = upCell ∨ f.cell ∈ cells1 := by
    by_cases h : f.cell = upCell
    · exact Or.inl h
    · refine Or.inr ?_
      rw [← raw1_support]
      change raw1 f.cell ≠ none
      simpa [Configuration.place, h] using hne
  obtain ⟨c, ⟨i, s⟩⟩ := f
  rcases hc with rfl | hc
  · fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> cases s <;>
      first
        | exact hg.elim
        | exact (((footprint.mem_outwardFaces_iff _).mp hf).2 (by decide)).elim
        | exact Finset.mem_insert_self _ _

/-! ## 8. The ten finite clauses, discharged one at a time

A single `decide` on `runCheck` does not terminate, and the obstruction is
structural rather than budgetary. `refinesBool` applies `System.attachState` to
`canAttach_of_mem_candidates … pt.2`; `attachState` is defined by `rcases`-ing
that proof, so under a universally quantified `pt` the kernel reaches a
`casesOn` on an opaque proof and stops. Raising the heartbeat budget cannot
move a stuck term, and it was not raised.

Each clause is therefore proved separately with `decide_eq_true`, which turns
`_Bool = true` into its underlying proposition without asking the kernel to run
the decision procedure. The two exact candidate equalities of §1 and the two
emptiness theorems of §4 are reused rather than rescanned, so no enumeration is
repeated. The clause order below matches `TableData.finiteChecks`. -/

theorem noEscape0 : data0.noEscapeBool = true := by
  simp only [TableData.noEscapeBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt
  · rw [candidates_data0_false, Finset.mem_singleton] at hpt
    subst hpt
    exact downCell_mem_owned
  · rw [candidates_data0_true] at hpt
    simp at hpt

theorem conflictClassified0 : data0.conflictClassifiedBool = true := by
  simp only [TableData.conflictClassifiedBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt pt' hpt' -
  · rw [candidates_data0_false, Finset.mem_singleton] at hpt hpt'
    subst hpt
    subst hpt'
    exact Or.inl rfl
  · rw [candidates_data0_true] at hpt
    simp at hpt

theorem portsDeclared0 : data0.portsDeclaredBool = true := by
  simp only [TableData.portsDeclaredBool, decide_eq_true_eq]
  rintro (_ | _) - f hf hg
  · exact portsDeclared_raw0 f hf hg
  · exact portsDeclared_next0 f hf hg

theorem portsWellFormed0 : data0.portsWellFormedBool = true :=
  decide_eq_true (spec_portsWellFormed mode0)

theorem invariant0 : data0.invariantBool = true := by
  apply decide_eq_true
  rintro (_ | _) -
  · change phaseOf state0 ≠ Phase.one ∧ phaseOf state0 ≠ Phase.both
    rw [phase_state0]
    exact ⟨by decide, by decide⟩
  · change phaseOf next0 ≠ Phase.one ∧ phaseOf next0 ≠ Phase.both
    rw [phase_next0]
    exact ⟨by decide, by decide⟩

theorem refines0 : data0.refinesBool = true := by
  simp only [TableData.refinesBool, decide_eq_true_eq]
  rintro (_ | _) - ⟨q, hq⟩
  · have hq2 := hq
    rw [candidates_data0_false, Finset.mem_singleton] at hq2
    subst hq2
    have hstep : system.attachState state0 downCell downTile
        (canAttach_of_mem_candidates (spec mode0) system hq) = next0 :=
      attach0_eq_next0 _
    change PhaseRefines (phaseOf state0)
      (phaseOf (system.attachState state0 downCell downTile
        (canAttach_of_mem_candidates (spec mode0) system hq)))
    rw [hstep, phase_state0, phase_next0]
    exact Or.inr ⟨rfl, by decide⟩
  · have hq2 := hq
    rw [candidates_data0_true] at hq2
    simp at hq2

theorem guard0 : data0.guardBool = true := by
  simp only [TableData.guardBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt q hq
  · rw [candidates_data0_false, Finset.mem_singleton] at hpt
    subst hpt
    replace hq : q ∈ ({armCell} : Finset (Geometry.Position 3)) := hq
    rw [Finset.mem_singleton] at hq
    subst hq
    change raw0 armCell ≠ none
    simp [raw0]
  · rw [candidates_data0_true] at hpt
    simp at hpt

theorem loserDisjoint0 : data0.loserDisjointBool = true := by
  simp only [TableData.loserDisjointBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt pt' hpt' hL -
  · exact (hL : False).elim
  · exact (hL : False).elim

theorem loserNoPort0 : data0.loserNoPortBool = true := by
  simp only [TableData.loserNoPortBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt hL dir -
  · exact (hL : False).elim
  · exact (hL : False).elim

theorem terminalOutput0 : data0.terminalOutputBool = true := by
  apply decide_eq_true
  rintro (_ | _) - hterm
  · exact absurd phase_state0 (hterm : phaseOf state0 ≠ Phase.waiting)
  · change phaseOf next0 = Phase.zero
    exact phase_next0

/-- The mode-0 finite conjunction, assembled from the ten clauses. -/
theorem finiteChecks0 : data0.finiteChecks = true :=
  finiteChecks_iff.mpr
    ⟨noEscape0, conflictClassified0, portsDeclared0, portsWellFormed0,
      invariant0, refines0, guard0, loserDisjoint0, loserNoPort0,
      terminalOutput0⟩

/-! ### The same ten clauses for mode 1 -/

theorem noEscape1 : data1.noEscapeBool = true := by
  simp only [TableData.noEscapeBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt
  · rw [candidates_data1_false, Finset.mem_singleton] at hpt
    subst hpt
    exact upCell_mem_owned
  · rw [candidates_data1_true] at hpt
    simp at hpt

theorem conflictClassified1 : data1.conflictClassifiedBool = true := by
  simp only [TableData.conflictClassifiedBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt pt' hpt' -
  · rw [candidates_data1_false, Finset.mem_singleton] at hpt hpt'
    subst hpt
    subst hpt'
    exact Or.inl rfl
  · rw [candidates_data1_true] at hpt
    simp at hpt

theorem portsDeclared1 : data1.portsDeclaredBool = true := by
  simp only [TableData.portsDeclaredBool, decide_eq_true_eq]
  rintro (_ | _) - f hf hg
  · exact portsDeclared_raw1 f hf hg
  · exact portsDeclared_next1 f hf hg

theorem portsWellFormed1 : data1.portsWellFormedBool = true :=
  decide_eq_true (spec_portsWellFormed mode1)

theorem invariant1 : data1.invariantBool = true := by
  apply decide_eq_true
  rintro (_ | _) -
  · change phaseOf state1 ≠ Phase.zero ∧ phaseOf state1 ≠ Phase.both
    rw [phase_state1]
    exact ⟨by decide, by decide⟩
  · change phaseOf next1 ≠ Phase.zero ∧ phaseOf next1 ≠ Phase.both
    rw [phase_next1]
    exact ⟨by decide, by decide⟩

theorem refines1 : data1.refinesBool = true := by
  simp only [TableData.refinesBool, decide_eq_true_eq]
  rintro (_ | _) - ⟨q, hq⟩
  · have hq2 := hq
    rw [candidates_data1_false, Finset.mem_singleton] at hq2
    subst hq2
    have hstep : system.attachState state1 upCell upTile
        (canAttach_of_mem_candidates (spec mode1) system hq) = next1 :=
      attach1_eq_next1 _
    change PhaseRefines (phaseOf state1)
      (phaseOf (system.attachState state1 upCell upTile
        (canAttach_of_mem_candidates (spec mode1) system hq)))
    rw [hstep, phase_state1, phase_next1]
    exact Or.inr ⟨rfl, by decide⟩
  · have hq2 := hq
    rw [candidates_data1_true] at hq2
    simp at hq2

theorem guard1 : data1.guardBool = true := by
  simp only [TableData.guardBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt q hq
  · rw [candidates_data1_false, Finset.mem_singleton] at hpt
    subst hpt
    replace hq : q ∈ ({armCell} : Finset (Geometry.Position 3)) := hq
    rw [Finset.mem_singleton] at hq
    subst hq
    change raw1 armCell ≠ none
    simp [raw1]
  · rw [candidates_data1_true] at hpt
    simp at hpt

theorem loserDisjoint1 : data1.loserDisjointBool = true := by
  simp only [TableData.loserDisjointBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt pt' hpt' hL -
  · exact (hL : False).elim
  · exact (hL : False).elim

theorem loserNoPort1 : data1.loserNoPortBool = true := by
  simp only [TableData.loserNoPortBool, decide_eq_true_eq]
  rintro (_ | _) - pt hpt hL dir -
  · exact (hL : False).elim
  · exact (hL : False).elim

theorem terminalOutput1 : data1.terminalOutputBool = true := by
  apply decide_eq_true
  rintro (_ | _) - hterm
  · exact absurd phase_state1 (hterm : phaseOf state1 ≠ Phase.waiting)
  · change phaseOf next1 = Phase.one
    exact phase_next1

/-- The mode-1 finite conjunction. -/
theorem finiteChecks1 : data1.finiteChecks = true :=
  finiteChecks_iff.mpr
    ⟨noEscape1, conflictClassified1, portsDeclared1, portsWellFormed1,
      invariant1, refines1, guard1, loserDisjoint1, loserNoPort1,
      terminalOutput1⟩

/-! ## 9. The semantic obligations, and the accepted checks -/

theorem admissible_next0 : AdmissibleInitial system footprint mode0 next0 := by
  rw [← attach0_eq_next0 canAttach0]
  exact admissible0.attach canAttach0 downCell_mem_owned

theorem admissible_next1 : AdmissibleInitial system footprint mode1 next1 := by
  rw [← attach1_eq_next1 canAttach1]
  exact admissible1.attach canAttach1 upCell_mem_owned

/-- The mode-0 obligations a Boolean cannot decide. -/
theorem obligations0 : data0.SemanticObligations where
  declaredInitial_admissible := by rintro init rfl; exact admissible0
  initial_nonempty := ⟨state0, rfl⟩
  admissibleTable := by
    rintro (_ | _) -
    · exact admissible0
    · exact admissible_next0
  coversInitial := by
    rintro init rfl
    exact ⟨false, by simp, rfl⟩
  closed := by
    rintro (_ | _) - pt hpt
    · rw [candidates_data0_false, Finset.mem_singleton] at hpt
      subst hpt
      exact ⟨true, by simp, rfl⟩
    · rw [candidates_data0_true] at hpt
      simp at hpt

/-- The mode-1 obligations. -/
theorem obligations1 : data1.SemanticObligations where
  declaredInitial_admissible := by rintro init rfl; exact admissible1
  initial_nonempty := ⟨state1, rfl⟩
  admissibleTable := by
    rintro (_ | _) -
    · exact admissible1
    · exact admissible_next1
  coversInitial := by
    rintro init rfl
    exact ⟨false, by simp, rfl⟩
  closed := by
    rintro (_ | _) - pt hpt
    · rw [candidates_data1_false, Finset.mem_singleton] at hpt
      subst hpt
      exact ⟨true, by simp, rfl⟩
    · rw [candidates_data1_true] at hpt
      simp at hpt

/-- **The executable finite check accepts mode 0.** -/
theorem accept0 : runCheck data0 = CheckOutcome.accept := by
  unfold runCheck
  rw [if_pos finiteChecks0]

/-- **The executable finite check accepts mode 1.** -/
theorem accept1 : runCheck data1 = CheckOutcome.accept := by
  unfold runCheck
  rw [if_pos finiteChecks1]

/-! ### The check is executable, not merely decidable in principle

`runCheck` is a `Bool`-valued program on finite data, and nothing reachable from
either table is noncomputable: `next0`, `next1`, `data0` and `data1` are all
plain definitions. Running them is left to
`.tilecc/scratch/q0011_acceptance.lean` rather than done here, so that a library
build produces no compile-time output. -/

/-- **The mode-0 universal certificate.** -/
noncomputable def certificate0 :
    ExactPatchRefinementCertificate (spec mode0) system :=
  certificateOfAccept data0 accept0 obligations0

/-- **The mode-1 universal certificate.** -/
noncomputable def certificate1 :
    ExactPatchRefinementCertificate (spec mode1) system :=
  certificateOfAccept data1 accept1 obligations1

/-! ## 10. Universal capstones

All-run safety and output exclusivity, taken from the accepted certificates.
Nothing here consumes a trace, and nothing here proves reachability. -/

private theorem phase_ne_of_up {st : system.State}
    (h : (st : RawAssembly 3 (GluePort Glue)) upCell = some upTile) :
    phaseOf st = Phase.one ∨ phaseOf st = Phase.both := by
  unfold phaseOf
  by_cases hd : (st : RawAssembly 3 (GluePort Glue)) downCell = some downTile
  · simp [hd, h]
  · simp [hd, h]

private theorem phase_ne_of_down {st : system.State}
    (h : (st : RawAssembly 3 (GluePort Glue)) downCell = some downTile) :
    phaseOf st = Phase.zero ∨ phaseOf st = Phase.both := by
  unfold phaseOf
  by_cases hu : (st : RawAssembly 3 (GluePort Glue)) upCell = some upTile
  · simp [h, hu]
  · simp [h, hu]

/-- **Mode 0: the wrong output is unreachable, as a fact about actual cells.**
Derived from the certificate's invariant projection, not asserted. -/
theorem mode0_no_wrong_output {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state0 ps finish) :
    (finish : RawAssembly 3 (GluePort Glue)) upCell ≠ some upTile := by
  intro hup
  have hinv := certificate0.invariant_of_run
    (certificate0.reachable_of_declaredInitial rfl) run
  rcases phase_ne_of_up hup with h | h
  · exact hinv.1 h
  · exact hinv.2 h

/-- **Mode 1: the wrong output is unreachable.** -/
theorem mode1_no_wrong_output {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state1 ps finish) :
    (finish : RawAssembly 3 (GluePort Glue)) downCell ≠ some downTile := by
  intro hdown
  have hinv := certificate1.invariant_of_run
    (certificate1.reachable_of_declaredInitial rfl) run
  rcases phase_ne_of_down hdown with h | h
  · exact hinv.1 h
  · exact hinv.2 h

/-- **Mode 0: a terminal reachable state reads exactly `zero`.** -/
theorem mode0_terminal_output {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state0 ps finish)
    (hterm : phaseOf finish ≠ Phase.waiting) : phaseOf finish = Phase.zero :=
  certificate0.terminal_output_correct
    (certificate0.reachable_of_declaredInitial rfl) run hterm

/-- **Mode 1: a terminal reachable state reads exactly `one`.** -/
theorem mode1_terminal_output {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state1 ps finish)
    (hterm : phaseOf finish ≠ Phase.waiting) : phaseOf finish = Phase.one :=
  certificate1.terminal_output_correct
    (certificate1.reachable_of_declaredInitial rfl) run hterm

/-- **The mode-0 universal capstone.** Every finite run from the declared start
is confined, enables no escape, exposes positive boundary glue only at declared
ports, never produces the wrong output, and reads exactly `zero` if terminal. -/
theorem mode0_universal {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state0 ps finish) :
    (∀ q ∈ (finish : RawAssembly 3 (GluePort Glue)).support, q ∈ footprint.owned) ∧
    (∀ {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)},
      system.CanAttach finish p t → p ∈ footprint.owned) ∧
    (∀ {f : Geometry.Face 3}, f ∈ footprint.outwardFaces →
      ExposedPositiveGlue system (finish : RawAssembly 3 (GluePort Glue)) f →
        f ∈ ports) ∧
    (finish : RawAssembly 3 (GluePort Glue)) upCell ≠ some upTile ∧
    (phaseOf finish ≠ Phase.waiting → phaseOf finish = Phase.zero) :=
  ⟨confinement_of_accept data0 accept0 obligations0 rfl run,
   fun h => no_escape_of_accept data0 accept0 obligations0 rfl run h,
   fun hf hg => port_safety_of_accept data0 accept0 obligations0 rfl run hf hg,
   mode0_no_wrong_output run,
   fun ht => mode0_terminal_output run ht⟩

/-- **The mode-1 universal capstone.** -/
theorem mode1_universal {finish : system.State} {ps : List system.Placement}
    (run : system.PlacementRun state1 ps finish) :
    (∀ q ∈ (finish : RawAssembly 3 (GluePort Glue)).support, q ∈ footprint.owned) ∧
    (∀ {p : Geometry.Position 3} {t : TileType 3 (GluePort Glue)},
      system.CanAttach finish p t → p ∈ footprint.owned) ∧
    (∀ {f : Geometry.Face 3}, f ∈ footprint.outwardFaces →
      ExposedPositiveGlue system (finish : RawAssembly 3 (GluePort Glue)) f →
        f ∈ ports) ∧
    (finish : RawAssembly 3 (GluePort Glue)) downCell ≠ some downTile ∧
    (phaseOf finish ≠ Phase.waiting → phaseOf finish = Phase.one) :=
  ⟨confinement_of_accept data1 accept1 obligations1 rfl run,
   fun h => no_escape_of_accept data1 accept1 obligations1 rfl run h,
   fun hf hg => port_safety_of_accept data1 accept1 obligations1 rfl run hf hg,
   mode1_no_wrong_output run,
   fun ht => mode1_terminal_output run ht⟩

end BitReader
end Gadgets
end Tile
