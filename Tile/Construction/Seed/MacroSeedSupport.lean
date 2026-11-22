/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.MacroSeedProgram

@[expose] public section


/-!
# Face-neighbour support of the emitted R5 macroseed

The eight layout boxes carry their exact block offsets, including the asymmetric
half-open boundaries after rotation. Moving each cell to the local coordinates
of its listed block proves the support input to `seedFields_of_census`, uniformly
in the code size and independently of the decoder tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedSupport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Chain.RetentionHome (vec)
open Tile.Construction.Chain.RetentionCommit (blockIndex_at)
open Tile.Construction.Chain.RetentionSeedLayout
open Tile.Construction.Seed.MacroSeedDecode (SeedSupport)

/-- Every layout box names the seed block or one horizontal face neighbour.
This checks the eight explicit offsets without commuting rotations with the
half-open block-index operation. -/
theorem seedBox_withinOneFace (n : ℕ) {B : SeedBox} (hB : B ∈ seedBoxes n)
    (q : Position 3) : WithinOneFace (q + vec B.K) q := by
  have h : WithinOneFace (vec B.K) (0 : Position 3) := by
    simp only [seedBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨1, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨0, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨1, .positive⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
    · apply Or.inl
      ext i
      fin_cases i <;> rfl
    · refine Or.inr ⟨⟨0, .negative⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Position.translate, Direction.step, AxisSign.coefficient, vec]
  simpa [Position.translate] using h.translate q

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The affine seed layout implies the exact support predicate consumed by
`Tile.Construction.Seed.MacroSeedDecode.seedFields_of_census`. Each occupied cell has the block
index specified by its box, and that offset is zero or one signed coordinate step. -/
theorem seedSupport_of_layout {D : R5CodeData platform index code hcode}
    {slice : SliceEmbedding 2 3} {y₀ : Position 2}
    (h : SeedLayout D.n (slice.embed y₀) D.simulator) : SeedSupport D slice y₀ := by
  intro p hp
  obtain ⟨B, hB, r, hr, rfl⟩ := h p hp
  rw [D.scale_eq, at_local D.n (slice.embed y₀) B.K r,
    blockIndex_at D.n _ (seedBox_ok D.n hB hr).1]
  exact seedBox_withinOneFace D.n hB _

/-- Every emitted R5 seed with the prescribed word lengths is supported in the
seed block and its face neighbours, for every size and productive-side mask. -/
theorem seedSupport_r5 (D : R5CodeData platform index code hcode) {y₀ : Position 2}
    {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ} {tid : Position 3 → ℕ}
    (hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n y₀ mask words
        tidC tid)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n) :
    SeedSupport D Tile.Construction.Encoding.GridLayout.slice y₀ :=
  seedSupport_of_layout (Tile.Construction.Seed.MacroSeedProgram.seedLayout_r5 D hprog hlen)

#print axioms seedBox_withinOneFace
#print axioms seedSupport_of_layout
#print axioms seedSupport_r5
#check @seedSupport_of_layout
#check @seedSupport_r5

end Tile.Construction.Seed.MacroSeedSupport
