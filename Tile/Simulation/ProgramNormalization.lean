/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramDecoderCertificate
import Tile.Simulation.Dynamics

/-!
# Normalized block contents and transport of simulation along decoders

Two generic facts used by every table-backed compiler.

1. **Normalization.** A runtime decoder table reads a macroblock through its
   symbol vector, in which a foreign tile and an empty cell both read `0`.
   `normalize` realizes that symbol vector again as physical content: foreign
   tiles are erased, platform tiles are kept.  It is monotone under content
   extension, it is the identity on contents that use only the platform, and
   it does not change the table rank, hence it does not change `decodeBlock`.
   (the source analysis §1.5: the paper's block domain `B_U^m` uses only `U`; erasing
   foreign tiles is the conservative extension of a paper decoder to raw
   contents.)

2. **Transport.** `Simulates` (Definition 2.4) sees a representation only
   through its represented images of simulator *states*.  Two representations
   that agree on every legal simulator state, finite or infinite, therefore
   satisfy the same simulation clauses.  Every legal state uses only the
   simulator inventory, so agreement of the local decoders on
   inventory-only contents suffices.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Erase foreign tiles: the canonical physical content of the block's table
rank.  A cell keeps its tile exactly when that tile belongs to the platform. -/
def normalize (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    Blocks.Content d scale (TileType d (GluePort Label)) :=
  contentOfRank index scale (blockRankFin index scale content)

/-- Cellwise description of `normalize`: symbol `0` becomes vacant, symbol
`i + 1` becomes platform tile `i`. -/
theorem normalize_apply (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (offset : Blocks.Offset d scale) :
    normalize index scale content offset =
      Fin.cases none (fun tileId => some (index.tileOf tileId))
        (index.symbolOf (content offset)) := by
  have h := congrFun (symbolsAtRank_blockRankFin index scale content)
    (finFunctionFinEquiv offset)
  simp only [Equiv.symm_apply_apply] at h
  dsimp only [normalize, contentOfRank]
  rw [h]

/-- Normalization does not change the table rank. -/
@[simp]
theorem blockRankFin_normalize (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    blockRankFin index scale (normalize index scale content) =
      blockRankFin index scale content :=
  blockRankFin_contentOfRank index scale _

/-- A content extension induces the rank-extension order at any scale. -/
theorem rankExtends_of_subconfiguration (index : PlatformTileIndex platform)
    (scale : ℕ+)
    {small large : Blocks.Content d scale (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large) :
    RankExtends index scale (blockRankFin index scale small)
      (blockRankFin index scale large) := by
  intro cell
  simp only [symbolsAtRank_blockRankFin]
  apply index.symbolOf_extends
  intro tile htile
  exact hsub (finFunctionFinEquiv.symm cell) tile htile

/-- Normalization is monotone under arbitrary raw content extension. -/
theorem normalize_mono (index : PlatformTileIndex platform) (scale : ℕ+)
    {small large : Blocks.Content d scale (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (normalize index scale small)
      (normalize index scale large) :=
  contentOfRank_mono index scale
    (rankExtends_of_subconfiguration index scale hsub)

/-- Normalization is the identity on contents that use only the platform. -/
theorem normalize_eq (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (hcontent : UsesOnly platform.tileSet content) :
    normalize index scale content = content := by
  funext offset
  rw [normalize_apply]
  rcases hcell : content offset with _ | tile
  · simp
  · have hmem := hcontent offset tile hcell
    simp [index.symbolOf_some_of_mem hmem]

/-- Normalized contents use only the platform. -/
theorem normalize_usesOnly (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    UsesOnly platform.tileSet (normalize index scale content) := by
  intro offset tile htile
  rw [normalize_apply] at htile
  revert htile
  refine Fin.cases ?_ (fun tileId => ?_) (index.symbolOf (content offset))
  · intro htile
    simp at htile
  · intro htile
    simp only [Fin.cases_succ, Option.some.injEq] at htile
    rw [← htile]
    exact index.tileOf_mem tileId

/-- The table decoder cannot distinguish a content from its normalization. -/
theorem decodeBlock_normalize (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code (normalize index program.scale content) =
      program.decodeBlock index code content := by
  have hrank : index.blockRank program.scale
      (normalize index program.scale content) =
        index.blockRank program.scale content := by
    rw [← blockRankFin_val, ← blockRankFin_val, blockRankFin_normalize]
  unfold decodeBlock
  rw [hrank]

end ProgramData

section Transport

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R R' : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

omit [DecidableEq TargetLabel] in
/-- Local decoders that agree on every inventory-only block content have the
same represented image of every legal simulator state. -/
theorem represented_eq_of_decode_eq_on
    (hdecode : ∀ B : Blocks.Content simulatorDim scale
        (TileType simulatorDim (GluePort SimulatorLabel)),
      UsesOnly simulator.tileSet B → R'.decode B = R.decode B)
    (source : simulator.State) :
    R'.represented slice source.1 = R.represented slice source.1 := by
  funext q
  simp only [Blocks.Representation.represented_apply]
  apply hdecode
  intro r tile htile
  exact source.2.1 _ tile htile

/-- **Transport of Definition 2.4.**  Agreement of represented images on all
legal simulator states carries every clause of `Simulates`: both image
equalities, clean mapping, follows, and the representative families of
models (the same families are reused). -/
theorem simulates_congr_on_states
    (heq : ∀ source : simulator.State,
      R'.represented slice source.1 = R.represented slice source.1)
    (hsim : Simulates R slice simulator target) :
    Simulates R' slice simulator target := by
  obtain ⟨⟨hprod, hterm, hclean⟩, hfollows, hmodels⟩ := hsim
  have hprod' : representedProducible R' slice simulator =
      representedProducible R slice simulator := by
    ext x
    simp only [representedProducible, Set.mem_ofPred_eq, heq]
  have hterm' : representedTerminal R' slice simulator =
      representedTerminal R slice simulator := by
    ext x
    simp only [representedTerminal, Set.mem_ofPred_eq, heq]
  refine ⟨⟨hprod'.trans hprod, hterm'.trans hterm, ?_⟩, ?_, ?_⟩
  · intro source hsource
    have hc := hclean source hsource
    unfold Blocks.Representation.MapsCleanly at hc ⊢
    rw [heq source]
    exact hc
  · intro before after hbefore hafter hproduces
    rw [heq before, heq after]
    exact hfollows hbefore hafter hproduces
  · intro alpha halpha
    obtain ⟨w⟩ := hmodels alpha halpha
    refine ⟨{ reps := w.reps, typed := ?_, forward := ?_, backward := ?_ }⟩
    · intro source hsource
      exact ⟨(w.typed source hsource).1,
        (heq source).trans (w.typed source hsource).2⟩
    · intro beta hbeta hab source hsource
      obtain ⟨finish, hfinish, hrep, hproduces⟩ :=
        w.forward hbeta hab source hsource
      exact ⟨finish, hfinish, (heq finish).trans hrep, hproduces⟩
    · intro beta hbeta hab before finish hbefore hfinish hproduces hb hf
      exact w.backward hbeta hab hbefore hfinish hproduces
        ((heq before).symm.trans hb) ((heq finish).symm.trans hf)

/-- Transport from agreement of the local decoders on inventory-only
contents. -/
theorem simulates_congr_on_usesOnly
    (hdecode : ∀ B : Blocks.Content simulatorDim scale
        (TileType simulatorDim (GluePort SimulatorLabel)),
      UsesOnly simulator.tileSet B → R'.decode B = R.decode B)
    (hsim : Simulates R slice simulator target) :
    Simulates R' slice simulator target :=
  simulates_congr_on_states (represented_eq_of_decode_eq_on hdecode) hsim

end Transport

#print axioms ProgramData.normalize
#print axioms ProgramData.normalize_apply
#print axioms ProgramData.blockRankFin_normalize
#print axioms ProgramData.rankExtends_of_subconfiguration
#print axioms ProgramData.normalize_mono
#print axioms ProgramData.normalize_eq
#print axioms ProgramData.normalize_usesOnly
#print axioms ProgramData.decodeBlock_normalize
#print axioms represented_eq_of_decode_eq_on
#print axioms simulates_congr_on_states
#print axioms simulates_congr_on_usesOnly

end Simulation
end Tile
