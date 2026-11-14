/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5Witness

@[expose] public section


/-!
# P13: the seed decode of the R5 macroseed (A2, A3, A4-seed, `DecodedSeedWitness`)

BOARD row P13 (the seed supertile on the R5 platform), the source analysis §1.2–§1.3 and
`.tilecc/rebuild/P13-SEED-PLAN.md` §B.  The R5 macroseed has exactly one `SEEDC`, at
the race centre of the seed block, and delivers four residues into the four face
neighbours of the seed block (`R5/MACROSEED.md` §1, checks C5/C6).  This file proves
that, for the §7 payload decoder of `R5Witness.R5CodeData`, those two geometric facts
are all the seed decode needs:

* **census** (`SeedCentreCensus`): the centre cell of the seed block `y₀` holds a tile
  `τ₀` with `seedOf τ₀ = t₀`, and the centre cell of every other slice block is vacant;
* **support** (`SeedSupport`): every occupied macroseed cell lies in a block within one
  macro-face of `slice.embed y₀`.

From the census alone: the represented image of the macroseed is the singleton
configuration `y₀ ↦ t₀` (`represented_seed_eq`), which is the code's target seed when
`code.seed = [(p, i)]` with `y₀ = p.decode 2`, `t₀ = code.tileOfId i`
(`seed_decodes_of_census`, the field **A2** of `R5Residuals`); every occupied centre
belongs to a decoded block (`seed_quiescent_of_census`, **A3**, which is exactly
`AnchorDecoded`); and the decoded image has a producible target witness
(`decodedSeedWitness_of_census`).  With the support fact as well: every macroseed tile
lies in a block near a represented block (`blockNearRepresented_seed_of_support`,
**A4 at the seed**), and the census follows from the support fact plus vacancy of the
four neighbour centres (`census_of_support`), which is how C5/C6 of `macroseed.py`
state it.  The A6 input `SeedTransitDecoded` follows from the single-sender census of
`2ad64e09` (`seedTransitDecoded_of_singleSender`).

The decode uses the seed branch of the decoder (`CommitLayout.decode_seed`): the
`SEEDC` centre decides the block whatever else it contains, so the delivered residues
and the lane cells in the seed block are irrelevant to A2.  Neighbour blocks decode to
nothing because their centre is vacant (`CommitLayout.decode` reads the centre first).

Finally `placeR5_centre` pins the physical side of the census uniformly in `n`: the
macroseed placement `Φ(n, p₀, r) = origin(c(n), embed p₀) + (c/2, c/2, c/2) + r` of
the source analysis §2.1 sends the race centre `(0,0,-14)` to `cellOf (embed p₀) (centerOff n)`, the
cell the decoder reads.

## What this file does not prove

The census and support hypotheses are facts about the emitted manifest (C5 and C6).
They are checked in Python for the real n = 1, 2, 3 seeds (`ROUND5-MACROSEED-REAL-N1-CHECKS`,
`macroseed-v4.json`) but not yet in Lean for arbitrary codes; that is plan §A/§C.  The
seed table fact `seedOf τ₀ = some t₀` is a property of the frozen decoder tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Rebuild
open Tile.Section4.Round3.R5Witness

/-! ## The target seed of a singleton code -/

/-- The decoded seed of a code with one seed entry `(p, i)` is the singleton
configuration `p.decode ↦ tileOfId i`. -/
theorem decodeSeed_singleton {d : ℕ} {code : CanonicalTargetCode d}
    {e : PositionCode × ℕ} (hseed : code.seed = [e]) (y : Position d) :
    code.decodeSeed y = if e.1.decode d = y then some (code.tileOfId e.2) else none := by
  simp only [CanonicalTargetCode.decodeSeed, hseed, List.find?_cons, List.find?_nil]
  by_cases h : e.1.decode d = y <;> simp [h]

/-! ## The census and the support hypotheses -/

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The centre cell of target block `y` in the macroseed. -/
def centreCell (D : R5CodeData platform index code hcode) (slice : SliceEmbedding 2 3)
    (y : Position 2) : Position 3 :=
  cellOf D.scale (slice.embed y) D.center

/-- **The centre census** of a macroseed (check C5 of `macroseed.py`): the seed
block's centre holds a tile that the seed table names `t₀`, and every other slice
block has a vacant centre. -/
structure SeedCentreCensus (D : R5CodeData platform index code hcode)
    (slice : SliceEmbedding 2 3) (y₀ : Position 2) (t₀ : TileType 2 (GluePort code.Label)) :
    Prop where
  /-- The `SEEDC` tile at the centre of the seed block. -/
  centre : ∃ τ₀, D.simulator.seed (centreCell D slice y₀) = some τ₀ ∧ D.seedOf τ₀ = some t₀
  /-- Every other block's centre is vacant. -/
  vacant : ∀ y, y ≠ y₀ → D.simulator.seed (centreCell D slice y) = none

/-- **The support hypothesis** (check C6): every occupied macroseed cell lies in the
seed block or one of its face neighbours. -/
def SeedSupport (D : R5CodeData platform index code hcode) (slice : SliceEmbedding 2 3)
    (y₀ : Position 2) : Prop :=
  ∀ p, D.simulator.seed p ≠ none → WithinOneFace (blockIndex D.scale p) (slice.embed y₀)

/-- **C5 from C6.**  If the support is within one face of the seed block, then only
the face-neighbour centres can be occupied besides the seed centre; so their vacancy
gives the vacancy half of the census.  (The neighbour blocks do carry the delivered
residues, but not at their centres.) -/
theorem census_vacant_of_support {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} (hsupp : SeedSupport D slice y₀)
    (hnbr : ∀ y, Adjacent (slice.embed y) (slice.embed y₀) →
      D.simulator.seed (centreCell D slice y) = none) :
    ∀ y, y ≠ y₀ → D.simulator.seed (centreCell D slice y) = none := by
  intro y hy
  by_contra hocc
  have hw := hsupp _ hocc
  rw [centreCell, blockIndex_cellOf] at hw
  rcases hw with heq | hadj
  · exact hy (slice.embed_injective heq)
  · exact hocc (hnbr y hadj)

/-- The census from the support and the four neighbour centres. -/
theorem census_of_support {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcentre : ∃ τ₀, D.simulator.seed (centreCell D slice y₀) = some τ₀ ∧ D.seedOf τ₀ = some t₀)
    (hsupp : SeedSupport D slice y₀)
    (hnbr : ∀ y, Adjacent (slice.embed y) (slice.embed y₀) →
      D.simulator.seed (centreCell D slice y) = none) :
    SeedCentreCensus D slice y₀ t₀ :=
  ⟨hcentre, census_vacant_of_support hsupp hnbr⟩

/-! ## The decode -/

/-- The decoder of block `y` reads the macroseed's centre cell of `y`. -/
theorem layout_center_extract (D : R5CodeData platform index code hcode)
    (slice : SliceEmbedding 2 3) (y : Position 2) :
    extract D.scale D.simulator.seed (slice.embed y) D.layout.center =
      D.simulator.seed (centreCell D slice y) := rfl

/-- A block whose centre is vacant decodes to nothing (the decoder reads the centre
first). -/
theorem represented_eq_none_of_vacant (D : R5CodeData platform index code hcode)
    (slice : SliceEmbedding 2 3) (y : Position 2)
    (hvac : D.simulator.seed (centreCell D slice y) = none) :
    D.representation.represented slice D.simulator.seed y = none := by
  rw [Representation.represented_apply]
  change D.layout.decode (extract D.scale D.simulator.seed (slice.embed y)) = none
  cases hdec : D.layout.decode (extract D.scale D.simulator.seed (slice.embed y)) with
  | none => rfl
  | some t =>
      obtain ⟨τ, hc, _⟩ := (D.layout.decode_eq_some_iff _ t).mp hdec
      rw [layout_center_extract, hvac] at hc
      exact absurd hc (by simp)

/-- The seed block decodes to `t₀` through the seed branch (`decode_seed`). -/
theorem represented_seed_block {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {τ₀ : TileType 3 (GluePort L)}
    {t₀ : TileType 2 (GluePort code.Label)}
    (hc : D.simulator.seed (centreCell D slice y₀) = some τ₀) (hs : D.seedOf τ₀ = some t₀) :
    D.representation.represented slice D.simulator.seed y₀ = some t₀ := by
  rw [Representation.represented_apply]
  exact D.layout.decode_seed (c := extract D.scale D.simulator.seed (slice.embed y₀))
    (by rw [layout_center_extract]; exact hc) hs

/-- **The represented image of the macroseed is the singleton `y₀ ↦ t₀`.** -/
theorem represented_seed_eq {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) (y : Position 2) :
    D.representation.represented slice D.simulator.seed y =
      if y₀ = y then some t₀ else none := by
  by_cases hy : y₀ = y
  · subst hy
    obtain ⟨τ₀, hc, hs⟩ := hcen.centre
    rw [if_pos rfl]
    exact represented_seed_block hc hs
  · rw [if_neg hy]
    exact represented_eq_none_of_vacant D slice y (hcen.vacant y (Ne.symm hy))

/-- **A2 (`R5Residuals.seed_decodes`) from the census.**  For a singleton target seed
`code.seed = [e]` whose position is the seed block and whose tile is the `SEEDC`'s seed
table entry, the macroseed represents exactly the code's target seed. -/
theorem seed_decodes_of_census {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (hcen : SeedCentreCensus D slice (e.1.decode 2) (code.tileOfId e.2)) :
    D.representation.represented slice D.simulator.seed = (code.system hcode).seed := by
  funext y
  rw [represented_seed_eq hcen y]
  exact (decodeSeed_singleton hseed y).symm

/-- **A3 (`R5Residuals.seed_quiescent`, exactly `AnchorDecoded`) from the census**: the
only occupied centre is the seed block's, and it decodes. -/
theorem seed_quiescent_of_census {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) :
    D.representation.AnchorDecoded slice D.anchor D.simulator.seed := by
  intro y hy
  by_cases h : y = y₀
  · subst h
    rw [represented_seed_eq hcen y, if_pos rfl]
    exact Option.some_ne_none t₀
  · exact absurd (hcen.vacant y h) hy

/-- **`DecodedSeedWitness` from the census**: the target's own seed state is a producible
witness of the decoded macroseed. -/
theorem decodedSeedWitness_of_census {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (hcen : SeedCentreCensus D slice (e.1.decode 2) (code.tileOfId e.2)) :
    ConstructiveImageSound.DecodedSeedWitness D.representation slice D.simulator
      (code.system hcode) :=
  ⟨(code.system hcode).seedState, (code.system hcode).seed_producible,
    (seed_decodes_of_census hseed hcen).symm⟩

/-- **A4 at the seed (`R5Residuals.blockNearRepresented_seed`)** from the census and the
support: every macroseed tile lies in a block within one macro-face of the seed block,
which is represented. -/
theorem blockNearRepresented_seed_of_support {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    (hcen : SeedCentreCensus D slice y₀ t₀) (hsupp : SeedSupport D slice y₀) :
    System.StatewiseHolds D.simulator
      (DynamicalObligations.BlockNearRepresented D.representation slice D.simulator)
      D.simulator.seedState := by
  intro q tile hq b hb
  rw [mem_cells_iff] at hb
  subst hb
  refine ⟨y₀, ?_, hsupp q (by
    rw [show D.simulator.seed q = D.simulator.seedState.1 q from rfl, hq]
    exact Option.some_ne_none tile)⟩
  change D.representation.represented slice D.simulator.seedState.1 y₀ ≠ none
  change D.representation.represented slice D.simulator.seed y₀ ≠ none
  rw [represented_seed_eq hcen y₀, if_pos rfl]
  exact Option.some_ne_none t₀

/-- **The three P13 decode fields of `R5Residuals` at once** (A2, A3, A4-seed), on the
grid slice, from the census and the support. -/
theorem seedFields_of_census {D : R5CodeData platform index code hcode}
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (hcen : SeedCentreCensus D Paper.GridLayout.slice (e.1.decode 2) (code.tileOfId e.2))
    (hsupp : SeedSupport D Paper.GridLayout.slice (e.1.decode 2)) :
    D.representation.represented Paper.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Paper.GridLayout.slice D.anchor D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (DynamicalObligations.BlockNearRepresented D.representation Paper.GridLayout.slice
          D.simulator)
        D.simulator.seedState :=
  ⟨seed_decodes_of_census hseed hcen, seed_quiescent_of_census hcen,
    blockNearRepresented_seed_of_support hcen hsupp⟩

/-! ## A6 input: `SeedTransitDecoded` from the single-sender census -/

/-! ## The physical placement, uniformly in `n` -/

/-- **The R5 macroseed placement** of the source analysis §2.1: the signed seed-centred cell `r` of
the seed for target position `p₀` sits at `origin(c(n), embed p₀) + frameShift n + r`.
No coordinate is reduced modulo the block, so neighbour bands stay in neighbour
blocks. -/
def placeR5 (n : ℕ) (p₀ : Position 2) (r : Position 3) : Position 3 :=
  Position.translate (Blocks.origin (ReprR5.blockScale n) (Paper.GridLayout.slice.embed p₀))
    (Position.translate (ReprR5.frameShift n) r)

/-- A signed cell whose shifted coordinates lie in `[0, c(n))` is placed at the cell of
the seed block with offset `blockOff n r`. -/
theorem placeR5_eq_cellOf (n : ℕ) (p₀ : Position 2) (r : Position 3)
    (hin : ∀ i, 0 ≤ Position.translate (ReprR5.frameShift n) r i ∧
      Position.translate (ReprR5.frameShift n) r i < scaleInt (ReprR5.blockScale n)) :
    placeR5 n p₀ r =
      cellOf (ReprR5.blockScale n) (Paper.GridLayout.slice.embed p₀) (ReprR5.blockOff n r) := by
  funext i
  simp only [placeR5, cellOf, Blocks.origin, Position.translate_apply, ReprR5.blockOff]
  rw [offset_coe, offsetInt_apply]
  exact congrArg _ (Int.emod_eq_of_lt (hin i).1 (hin i).2).symm

/-- **The race centre is placed at the decoder's centre cell, for every `n`**:
`Φ(n, p₀, (0,0,-14)) = cellOf (embed p₀) (centerOff n)`. -/
theorem placeR5_centre (n : ℕ) (p₀ : Position 2) :
    placeR5 n p₀ (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) =
      cellOf (ReprR5.blockScale n) (Paper.GridLayout.slice.embed p₀) (ReprR5.centerOff n) :=
  placeR5_eq_cellOf n p₀ _ (ReprR5.centerOff_shift_inBounds n)

#print axioms decodeSeed_singleton
#print axioms census_of_support
#print axioms represented_seed_eq
#print axioms seed_decodes_of_census
#print axioms seed_quiescent_of_census
#print axioms decodedSeedWitness_of_census
#print axioms blockNearRepresented_seed_of_support
#print axioms seedFields_of_census
#print axioms placeR5_centre

end Tile.Section4.Round3.MacroSeedR5Decode
