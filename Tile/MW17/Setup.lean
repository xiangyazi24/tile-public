/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Zone
import Tile.Simulation.IntrinsicUniversality
import Tile.Witness.FlippedL.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MW17 setup: seed cross, inventory, block zone, physical zone, constants

Plan §7.2 row "MW17 modules" (`Setup`) and §7.10 row `MW17/Setup` (contract: *no singleton
or origin-block simulator-seed premise; Z3 needs an actually produced assembly*), nodes
SIM3, W7, Z1–Z4.  Paper proofs: P r07 C2.1, D r07 C3.1, D r01 §4 (zone and constants),
P r06 A8 / F6 (Z4 in the form `N ≥ N₀`), PLAN §1.2 (W7).

The frozen MW17 setup (PLAN §7.10 preamble, §1.2): an arbitrary legal planar simulator
`S` (arbitrary finite seed), a positive scale `m`, a representation `R` over the identity
slice, the flipped-L target `T_N`, `EquivalentProductions R id S T_N`, and
`N ≥ N₀ = 20(k+1)` with `k = |tileSet S|`; the constants `h = 10m`,
`C = k(3m+1)+1`, `ℓ_x = k(3m+1)+2m+3/2` and the zone `Z = A ∪ B ∪ C_arm`.  Each theorem
below takes only the part of the setup it uses; in particular Z1–Z3 use
`EquivalentProductions` and not the bound on `N`.

* **SIM3** (`seed_support_cross`).  For any target whose seed is one tile at the origin,
  every occupied simulator seed block is in the five-block cross
  `{(0,0),(±1,0),(0,±1)}` and every seed cell has both coordinates in `[−m, 2m−1]`.
  Clean mapping at the seed gives "origin block, or near `R*(σ_S)`"; SIM2 identifies
  `R*(σ_S)` with the target seed.  The origin-pinned branch is the origin block itself,
  not discarded; no simulator-seed shape premise.
* **W7** (`inventory_nonempty`).  Every legal system has a nonempty inventory: the seed
  is a nonempty assembly using only inventory tiles.
* **Z1** (`occupiedBlocks_subset_zone`).  Every occupied macroblock of a produced
  simulator state lies in `NL_N = ([0,N+1]×[−1,1]) ∪ {(−1,0)} ∪ ([N,N+2]×[0,∞))`: clean
  mapping gives the origin block or a block within one face of a represented cell, and the
  represented image is target-producible, so its support is in `L_N` (W5).
* **Z2** (`support_subset_zone`).  Every occupied physical cell of a produced simulator
  state lies in `Z = A ∪ B ∪ C_arm`, `A = [0,(N+2)m−1]×[−m,2m−1]`,
  `B = [−m,−1]×[0,m−1]`, `C_arm = [Nm,(N+3)m−1]×[0,∞)`; above height `2m−1` the zone is
  the `3m` columns `[Nm,(N+3)m−1]` (`zone_high`).
* **Z3** (`outside_zone_false`).  A tile of an actually produced simulator state outside
  `Z` is a contradiction.
* **Z4** (`zone_clearance_identity`).  For `k ≥ 1`, `m ≥ 1`, `N ≥ N₀`:
  `Nm − (ℓ_x + C + 1/2) = (N−N₀)m + 14(k−1)(m−1) + 12(k−1) + 32(m−1) + 27 > 0`.
  Arithmetic only; this does not discharge the later constant transfers (Q11).

Non-vacuity.  The full frozen setup has no inhabitant by design: it is the context that
MW17 refutes (PLAN §1.2; V4 "do not demand an inhabitant of the refuted simulation
context").  The `N`-free part used by SIM3 and Z1–Z3 is inhabited: the scale-one identity
representation makes `T_N` simulate itself (`identity_equivalentProductions`), and
`identity_seed_support_cross` and `identity_full_support_subset_zone` apply SIM3 and Z2 at
the actually produced terminal `K_∞`.  With `S = T_N` the bound `N ≥ 20(N+4)` fails, as it
must.

## Exported declarations (plan §7.10 row `MW17/Setup`)

* `Tile.MW17.withinOneFace_coords` — planar face neighbourhood in coordinates [SIM3, Z1
  support].
* `Tile.MW17.seedCross`, `Tile.MW17.blockZone`, `Tile.MW17.zone` — the five-block cross,
  `NL_N` and `Z = A ∪ B ∪ C_arm` [SIM3, Z1, Z2].
* `Tile.MW17.threshold`, `Tile.MW17.height`, `Tile.MW17.columnCount`, `Tile.MW17.ellX` —
  `N₀ = 20(k+1)`, `h = 10m`, `C = k(3m+1)+1`, `ℓ_x = k(3m+1)+2m+3/2` [Z4].
* `Tile.MW17.seed_support_cross` — SIM3.
* `Tile.MW17.inventory_nonempty`, `Tile.MW17.inventory_nonempty_of_programsAt` — W7.
* `Tile.MW17.occupiedBlocks_subset_zone` — Z1.
* `Tile.MW17.support_subset_zone`, `Tile.MW17.zone_high` — Z2.
* `Tile.MW17.outside_zone_false` — Z3.
* `Tile.MW17.zone_clearance_identity` — Z4.
* `Tile.MW17.identityRepresentation`, `Tile.MW17.identity_represented`,
  `Tile.MW17.identity_equivalentProductions`, `Tile.MW17.identity_seed_support_cross`,
  `Tile.MW17.identity_full_support_subset_zone` — scale-one identity non-vacuity witness
  for the `N`-free hypotheses [V4].
-/

namespace Tile
namespace MW17

open ATAM Geometry Simulation
open Witness.FlippedL (point)

universe u v w

/-! ### Planar face neighbourhoods -/

/-- A block within one face of `q` in the plane differs from `q` in at most one coordinate,
by at most one. -/
theorem withinOneFace_coords {b q : Position 2} (h : Blocks.WithinOneFace b q) :
    (b 0 = q 0 ∧ (b 1 = q 1 ∨ b 1 = q 1 + 1 ∨ b 1 = q 1 - 1)) ∨
      (b 1 = q 1 ∧ (b 0 = q 0 + 1 ∨ b 0 = q 0 - 1)) := by
  rcases h with rfl | ⟨⟨axis, sign⟩, hq⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · have h0 := congrFun hq 0
    have h1 := congrFun hq 1
    simp only [Position.translate_apply, Direction.step] at h0 h1
    fin_cases axis <;> cases sign <;>
      simp [Pi.single_apply, AxisSign.coefficient] at h0 h1 <;> omega

/-! ### Zones and constants -/

/-- The five-block seed cross `{(0,0),(1,0),(−1,0),(0,1),(0,−1)}`. -/
def seedCross : Set (Position 2) :=
  {b | (b 0 = 0 ∧ (b 1 = 0 ∨ b 1 = 1 ∨ b 1 = -1)) ∨ (b 1 = 0 ∧ (b 0 = 1 ∨ b 0 = -1))}

/-- The block zone `NL_N = ([0,N+1]×[−1,1]) ∪ {(−1,0)} ∪ ([N,N+2]×[0,∞))`. -/
def blockZone (N : ℕ) : Set (Position 2) :=
  {b | (0 ≤ b 0 ∧ b 0 ≤ N + 1 ∧ -1 ≤ b 1 ∧ b 1 ≤ 1) ∨ (b 0 = -1 ∧ b 1 = 0) ∨
    ((N : ℤ) ≤ b 0 ∧ b 0 ≤ N + 2 ∧ 0 ≤ b 1)}

/-- The physical zone `Z = A ∪ B ∪ C_arm` at scale `m`:
`A = [0,(N+2)m−1]×[−m,2m−1]`, `B = [−m,−1]×[0,m−1]`, `C_arm = [Nm,(N+3)m−1]×[0,∞)`. -/
def zone (N : ℕ) (m : ℤ) : Set (Position 2) :=
  {v | (0 ≤ v 0 ∧ v 0 ≤ (N + 2) * m - 1 ∧ -m ≤ v 1 ∧ v 1 ≤ 2 * m - 1) ∨
    (-m ≤ v 0 ∧ v 0 ≤ -1 ∧ 0 ≤ v 1 ∧ v 1 ≤ m - 1) ∨
    ((N : ℤ) * m ≤ v 0 ∧ v 0 ≤ (N + 3) * m - 1 ∧ 0 ≤ v 1)}

/-- The width threshold `N₀ = 20(k+1)`. -/
def threshold (k : ℕ) : ℕ := 20 * (k + 1)

/-- The target height `h = 10m`. -/
def height (m : ℤ) : ℤ := 10 * m

/-- The column count `C = k(3m+1)+1`. -/
def columnCount (k m : ℕ) : ℕ := k * (3 * m + 1) + 1

/-- The vertical line `ℓ` at `x = ℓ_x = k(3m+1)+2m+3/2`. -/
def ellX (k m : ℕ) : ℚ := (k : ℚ) * (3 * m + 1) + 2 * m + 3 / 2

/-! ### SIM3: the seed cross -/

/-- **SIM3.**  If the target seed is one tile at the origin, every occupied simulator seed
block lies in the five-block cross and every simulator seed cell has both coordinates in
`[−m, 2m−1]`.  No simulator-seed shape premise. -/
theorem seed_support_cross
    {SimulatorLabel : Type v} {TargetLabel : Type w}
    [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
    {S : System 2 SimulatorLabel} {T : System 2 TargetLabel} {scale : ℕ+}
    {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
      (TileType 2 (GluePort TargetLabel))}
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S T)
    (hT : T.seed.support = {Position.origin}) :
    (∀ b, Blocks.OccupiedBlock scale S.seed b → b ∈ seedCross) ∧
      ∀ p ∈ S.seed.support,
        -Blocks.scaleInt scale ≤ p 0 ∧ p 0 ≤ 2 * Blocks.scaleInt scale - 1 ∧
          -Blocks.scaleInt scale ≤ p 1 ∧ p 1 ≤ 2 * Blocks.scaleInt scale - 1 := by
  have hclean := heq.clean S.seedState S.seed_producible
  have hrep : R.represented (Blocks.SliceEmbedding.sameDimension 2) S.seedState.1 = T.seed :=
    represented_seed_eq heq
  have hblocks : ∀ b, Blocks.OccupiedBlock scale S.seed b → b ∈ seedCross := by
    intro b hb
    rcases clean_occupiedBlock_neighborhood hclean hb with rfl | ⟨q, hq, hface⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rw [hrep, hT] at hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rw [Blocks.SliceEmbedding.sameDimension_embed] at hface
      have hc := withinOneFace_coords hface
      simp only [Position.origin_apply] at hc
      simp only [seedCross, Set.mem_ofPred_eq]
      omega
  refine ⟨hblocks, ?_⟩
  intro p hp
  have hb := hblocks (Blocks.blockIndex scale p)
    ((Blocks.occupiedBlock_iff_exists_physical S.seed (Blocks.blockIndex scale p)).mpr
      ⟨p, (Blocks.mem_cells_iff scale _ p).mpr rfl, hp⟩)
  obtain ⟨h0l, h0u⟩ := Blocks.coordinate_bounds_of_blockIndex_eq scale p 0 _ rfl
  obtain ⟨h1l, h1u⟩ := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1 _ rfl
  have hm := Blocks.scaleInt_pos scale
  have hb0 : -1 ≤ Blocks.blockIndex scale p 0 ∧ Blocks.blockIndex scale p 0 ≤ 1 := by
    simp only [seedCross, Set.mem_ofPred_eq] at hb
    omega
  have hb1 : -1 ≤ Blocks.blockIndex scale p 1 ∧ Blocks.blockIndex scale p 1 ≤ 1 := by
    simp only [seedCross, Set.mem_ofPred_eq] at hb
    omega
  obtain ⟨hb0l, hb0u⟩ := hb0
  obtain ⟨hb1l, hb1u⟩ := hb1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### W7: the inventory is nonempty -/

/-- **W7.**  Every legal system has a nonempty inventory, so `k ≥ 1`. -/
theorem inventory_nonempty {d : ℕ} {Label : Type v} [DecidableEq Label]
    (S : System d Label) : S.tileSet.Nonempty ∧ 0 < S.tileSet.card := by
  obtain ⟨p, hp⟩ := S.seed_isAssembly.nonempty
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
  have hmem : t ∈ S.tileSet := S.seed_usesOnly p t ht
  exact ⟨⟨t, hmem⟩, Finset.card_pos.mpr ⟨t, hmem⟩⟩

/-- **W7**, platform form: a platform programming a legal system has a nonempty
inventory. -/
theorem inventory_nonempty_of_programsAt {d : ℕ} {Label : Type v} [DecidableEq Label]
    {platform : TilePlatform d Label} {temperature : ℕ} {S : System d Label}
    (h : platform.ProgramsAt temperature S) : 0 < platform.tileSet.card := by
  rw [← h.tileSet_eq]
  exact (inventory_nonempty S).2

/-! ### Z1–Z3: the zone -/

section Zone

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

/-- **Z1.**  Every occupied macroblock of a produced simulator state lies in `NL_N`; the
origin exception of clean mapping is included. -/
theorem occupiedBlocks_subset_zone
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {α : S.State} (hα : S.Producible α) {b : Position 2}
    (hb : Blocks.OccupiedBlock scale α.1 b) : b ∈ blockZone N := by
  rcases clean_occupiedBlock_neighborhood (heq.clean α hα) hb with rfl | ⟨q, hq, hface⟩
  · simp only [blockZone, Set.mem_ofPred_eq, Position.origin_apply]
    omega
  · have hL := (Witness.FlippedL.rawProducible_support N (heq.image_sound hα)).1 hq
    rw [Blocks.SliceEmbedding.sameDimension_embed] at hface
    have hc := withinOneFace_coords hface
    simp only [blockZone, Set.mem_ofPred_eq]
    rcases hL with ⟨x, hx0, hx1, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only [Witness.FlippedL.point_zero, Witness.FlippedL.point_one] at hc
      omega
    · simp only [Witness.FlippedL.point_zero, Witness.FlippedL.point_one] at hc
      omega

/-- **Z2.**  Every occupied physical cell of a produced simulator state lies in the zone
`Z = A ∪ B ∪ C_arm`. -/
theorem support_subset_zone
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {α : S.State} (hα : S.Producible α) {v : Position 2} (hv : v ∈ α.1.support) :
    v ∈ zone N (Blocks.scaleInt scale) := by
  have hb := occupiedBlocks_subset_zone heq hα
    ((Blocks.occupiedBlock_iff_exists_physical α.1 (Blocks.blockIndex scale v)).mpr
      ⟨v, (Blocks.mem_cells_iff scale _ v).mpr rfl, hv⟩)
  obtain ⟨h0l, h0u⟩ := Blocks.coordinate_bounds_of_blockIndex_eq scale v 0 _ rfl
  obtain ⟨h1l, h1u⟩ := Blocks.coordinate_bounds_of_blockIndex_eq scale v 1 _ rfl
  have hm := Blocks.scaleInt_pos scale
  simp only [blockZone, Set.mem_ofPred_eq] at hb
  simp only [zone, Set.mem_ofPred_eq]
  rcases hb with ⟨a, b, c, d⟩ | ⟨a, b⟩ | ⟨a, b, c⟩
  · left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · right; left
    rw [a] at h0l h0u
    rw [b] at h1l h1u
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · right; right
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **Z2**, high part: above height `2m−1` the zone is the `3m` columns
`[Nm, (N+3)m−1]`. -/
theorem zone_high {N : ℕ} {m : ℤ} {v : Position 2} (hv : v ∈ zone N m)
    (hy : 2 * m ≤ v 1) : (N : ℤ) * m ≤ v 0 ∧ v 0 ≤ (N + 3) * m - 1 := by
  simp only [zone, Set.mem_ofPred_eq] at hv
  rcases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h0, h1, _⟩
  · omega
  · omega
  · exact ⟨h0, h1⟩

/-- **Z3.**  A tile of an actually produced simulator state outside the zone is a
contradiction. -/
theorem outside_zone_false
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {α : S.State} (hα : S.Producible α) {v : Position 2}
    {t : TileType 2 (GluePort SimulatorLabel)} (hv : α.1 v = some t)
    (hout : v ∉ zone N (Blocks.scaleInt scale)) : False := by
  apply hout
  apply support_subset_zone heq hα
  rw [Configuration.mem_support, hv]
  exact Option.some_ne_none t

end Zone

/-! ### Z4: the clearance identity -/

/-- **Z4.**  With `N₀ = 20(k+1)`, `C = k(3m+1)+1` and `ℓ_x = k(3m+1)+2m+3/2`:
`Nm − (ℓ_x + C + 1/2) = (N−N₀)m + 14(k−1)(m−1) + 12(k−1) + 32(m−1) + 27`, and this is
positive for `k ≥ 1`, `m ≥ 1`, `N ≥ N₀`. -/
theorem zone_clearance_identity (k m N : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hN : threshold k ≤ N) :
    (N : ℚ) * m - (ellX k m + columnCount k m + 1 / 2) =
        ((N : ℚ) - threshold k) * m + 14 * ((k : ℚ) - 1) * ((m : ℚ) - 1) +
          12 * ((k : ℚ) - 1) + 32 * ((m : ℚ) - 1) + 27 ∧
      0 < (N : ℚ) * m - (ellX k m + columnCount k m + 1 / 2) := by
  have hid : (N : ℚ) * m - (ellX k m + columnCount k m + 1 / 2) =
      ((N : ℚ) - threshold k) * m + 14 * ((k : ℚ) - 1) * ((m : ℚ) - 1) +
        12 * ((k : ℚ) - 1) + 32 * ((m : ℚ) - 1) + 27 := by
    simp only [ellX, columnCount, threshold]
    push_cast
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hN' : ((threshold k : ℕ) : ℚ) ≤ N := by exact_mod_cast hN
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hN') (le_trans zero_le_one hm'),
    mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hm')]

/-! ### Non-vacuity: the scale-one identity simulation -/

/-- The scale-one identity representation: a one-cell block decodes to its cell. -/
def identityRepresentation (d : ℕ) (tile : Type*) :
    Blocks.Representation d d 1 tile tile where
  decode c := c (fun _ => ⟨0, PNat.pos 1⟩)
  valid := fun hsub h => hsub _ _ h

/-- The identity representation decodes every configuration to itself. -/
theorem identity_represented {d : ℕ} {tile : Type*}
    (α : Configuration (Position d) tile) :
    (identityRepresentation d tile).represented (Blocks.SliceEmbedding.sameDimension d) α =
      α := by
  funext q
  show α (Blocks.cellOf 1 ((Blocks.SliceEmbedding.sameDimension d).embed q)
    (fun _ => ⟨0, PNat.pos 1⟩)) = α q
  congr 1
  funext i
  simp [Blocks.cellOf, Blocks.scaleInt, Blocks.SliceEmbedding.sameDimension_embed]

/-- Every system simulates itself at scale one under the identity representation, in the
sense of `EquivalentProductions`. -/
theorem identity_equivalentProductions {d : ℕ} {Label : Type v} [DecidableEq Label]
    (T : System d Label) :
    EquivalentProductions (identityRepresentation d (TileType d (GluePort Label)))
      (Blocks.SliceEmbedding.sameDimension d) T T where
  producible_images := by
    ext a
    simp only [representedProducible, System.producibleAssemblies, System.RawProducible,
      Set.mem_ofPred_eq, identity_represented]
  terminal_images := by
    ext a
    simp only [representedTerminal, System.terminalAssemblies, System.RawTerminal,
      Set.mem_ofPred_eq, identity_represented]
  clean := by
    intro source _
    refine Or.inr ?_
    intro p hp
    obtain ⟨cell, hcell, hsupp⟩ := (Blocks.occupiedBlock_iff_exists_physical source.1 p).mp hp
    have hidx : Blocks.blockIndex 1 cell = p := (Blocks.mem_cells_iff 1 p cell).mp hcell
    have hself : Blocks.blockIndex 1 cell = cell := by
      funext i
      show Int.ediv (cell i) (Blocks.scaleInt 1) = cell i
      rw [show Blocks.scaleInt 1 = 1 from rfl]
      exact Int.ediv_one _
    rw [hself] at hidx
    subst hidx
    refine ⟨cell, ?_, Blocks.WithinOneFace.refl _⟩
    rw [identity_represented]
    exact hsupp

/-- SIM3 is non-vacuous: it applies to the identity self-simulation of `T_N`. -/
theorem identity_seed_support_cross (N : ℕ) :
    (∀ b, Blocks.OccupiedBlock 1 (Witness.FlippedL.system.{u} N).seed b → b ∈ seedCross) ∧
      ∀ p ∈ (Witness.FlippedL.system.{u} N).seed.support,
        -Blocks.scaleInt 1 ≤ p 0 ∧ p 0 ≤ 2 * Blocks.scaleInt 1 - 1 ∧
          -Blocks.scaleInt 1 ≤ p 1 ∧ p 1 ≤ 2 * Blocks.scaleInt 1 - 1 :=
  seed_support_cross (identity_equivalentProductions _) (Witness.FlippedL.seed_support N)

/-- Z1–Z3 are non-vacuous: Z2 applies to the actually produced terminal `K_∞` of the
identity self-simulation of `T_N`. -/
theorem identity_full_support_subset_zone (N : ℕ) :
    (Witness.FlippedL.full.{u} N).1.support ⊆ zone N (Blocks.scaleInt 1) := by
  intro v hv
  exact support_subset_zone (identity_equivalentProductions _)
    (Witness.FlippedL.full_producible N) hv

end MW17
end Tile
