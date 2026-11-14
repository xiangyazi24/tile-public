/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramData

/-!
# Reflected certificates for program decoder tables

`ProgramData.DecoderValid` has two finite syntactic clauses and one semantic
monotonicity clause.  The latter is still finite: a macroblock is ranked by a
finite vector of platform symbols, and extending a content may only replace a
zero symbol by an arbitrary symbol while every nonzero symbol stays fixed.

This module checks that exact finite order on table ranks.  A successful
Boolean check constructs the existing `DecoderValid` structure for the literal
program, platform index, and target code.  No representation or simulation
claim is stored in the checker.
-/

namespace Tile
namespace Simulation
namespace ProgramData

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-! ## Decoding individual table entries -/

/-- Interpret one raw table output exactly as `decodeBlock` does. -/
def decodeOutput {targetDim : ℕ} (code : CanonicalTargetCode targetDim) :
    Option ℕ → Option (TileType targetDim (GluePort code.Label))
  | none => none
  | some targetId =>
      if h : targetId < code.tiles.length then
        some (code.decodeTile (code.tiles[targetId]'h))
      else none

/-- Interpret the table cell at one finite rank. -/
def decodeAtRank (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (rank : Fin (index.tableLength program.scale)) :
    Option (TileType targetDim (GluePort code.Label)) :=
  decodeOutput code (program.decoder.getD rank.1 none)

/-! ## Finite rank order induced by content extension -/

/-- The mixed-radix rank together with its canonical bound. -/
def blockRankFin (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    Fin (index.tableLength scale) :=
  finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
    index.symbolOf (content (finFunctionFinEquiv.symm cell))

@[simp]
theorem blockRankFin_val (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    (blockRankFin index scale content : ℕ) =
      index.blockRank scale content := rfl

/-- Recover the complete symbol vector from a table rank. -/
def symbolsAtRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (rank : Fin (index.tableLength scale)) :
    Fin ((scale : ℕ) ^ d) → Fin (index.tileCount + 1) :=
  finFunctionFinEquiv.symm rank

@[simp]
theorem symbolsAtRank_blockRankFin (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    symbolsAtRank index scale (blockRankFin index scale content) =
      fun cell : Fin ((scale : ℕ) ^ d) =>
        index.symbolOf (content (finFunctionFinEquiv.symm cell)) :=
  Equiv.symm_apply_apply finFunctionFinEquiv _

/-- Rank `large` extends rank `small` when every nonzero small symbol is
preserved.  Zero represents either vacancy or foreign occupancy and may grow
to any platform symbol. -/
def RankExtends (index : PlatformTileIndex platform) (scale : ℕ+)
    (small large : Fin (index.tableLength scale)) : Prop :=
  ∀ cell, symbolsAtRank index scale small cell = 0 ∨
    symbolsAtRank index scale large cell =
      symbolsAtRank index scale small cell

/-- The exact finite table condition needed for decoder monotonicity. -/
def RankMonotone (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) : Prop :=
  ∀ small large : Fin (index.tableLength program.scale),
    RankExtends index program.scale small large →
      decodeAtRank program index code small = none ∨
        decodeAtRank program index code large =
          decodeAtRank program index code small

private instance rankMonotoneDecidable (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) :
    Decidable (RankMonotone program index code) := by
  unfold RankMonotone RankExtends
  infer_instance

/-- Canonically realize a table rank as physical content: symbol zero is
vacant and a successor symbol contains the corresponding indexed platform
tile. -/
def contentOfRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (rank : Fin (index.tableLength scale)) :
    Blocks.Content d scale (TileType d (GluePort Label)) := fun offset =>
  Fin.cases none (fun tileId => some (index.tileOf tileId))
    (symbolsAtRank index scale rank (finFunctionFinEquiv offset))

@[simp]
theorem symbolOf_contentOfRank (index : PlatformTileIndex platform)
    (scale : ℕ+) (rank : Fin (index.tableLength scale))
    (offset : Blocks.Offset d scale) :
    index.symbolOf (contentOfRank index scale rank offset) =
      symbolsAtRank index scale rank (finFunctionFinEquiv offset) := by
  let symbol :=
    symbolsAtRank index scale rank (finFunctionFinEquiv offset)
  change index.symbolOf
      (Fin.cases none (fun tileId => some (index.tileOf tileId)) symbol) =
    symbol
  refine Fin.cases ?_ (fun tileId => ?_) symbol
  · exact index.symbolOf_none
  · simpa using index.symbolOf_some_of_mem (index.tileOf_mem tileId)

/-- Canonical realization is a right inverse of finite ranking. -/
@[simp]
theorem blockRankFin_contentOfRank (index : PlatformTileIndex platform)
    (scale : ℕ+) (rank : Fin (index.tableLength scale)) :
    blockRankFin index scale (contentOfRank index scale rank) = rank := by
  unfold blockRankFin
  have hfunctions : (fun cell => index.symbolOf
      (contentOfRank index scale rank (finFunctionFinEquiv.symm cell))) =
      finFunctionFinEquiv.symm rank := by
    funext cell
    change index.symbolOf
        (contentOfRank index scale rank (finFunctionFinEquiv.symm cell)) =
      symbolsAtRank index scale rank cell
    rw [symbolOf_contentOfRank]
    simp
  exact (congrArg finFunctionFinEquiv hfunctions).trans
    (finFunctionFinEquiv.apply_symm_apply rank)

/-- The abstract rank order is physically realizable as a genuine content
extension. -/
theorem contentOfRank_mono (index : PlatformTileIndex platform)
    (scale : ℕ+) {small large : Fin (index.tableLength scale)}
    (hextends : RankExtends index scale small large) :
    Configuration.IsSubconfiguration
      (contentOfRank index scale small)
      (contentOfRank index scale large) := by
  intro offset tile htile
  rcases hextends (finFunctionFinEquiv offset) with hzero | hsame
  · simp [contentOfRank, hzero] at htile
  · simpa [contentOfRank, hsame] using htile

/-! ## Boolean checks and reflection -/

/-- Every defined raw decoder output names an in-range target tile id. -/
def outputBoundB {targetDim : ℕ} (program : ProgramData)
    (code : CanonicalTargetCode targetDim) : Bool :=
  program.decoder.all fun
    | none => true
    | some targetId => decide (targetId < code.tiles.length)

theorem outputBoundB_eq_true_iff {targetDim : ℕ}
    (program : ProgramData) (code : CanonicalTargetCode targetDim) :
    outputBoundB program code = true ↔
      ∀ output ∈ program.decoder, ∀ targetId : ℕ,
        output = some targetId → targetId < code.tiles.length := by
  simp only [outputBoundB, List.all_eq_true]
  constructor
  · intro hall output houtput targetId heq
    subst output
    simpa using hall (some targetId) houtput
  · intro hall output houtput
    cases output with
    | none => rfl
    | some targetId =>
        simpa using hall (some targetId) houtput targetId rfl

/-- Decide the finite rank-order condition. -/
def rankMonotoneB (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) : Bool :=
  decide (RankMonotone program index code)

theorem rankMonotoneB_eq_true_iff (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) :
    rankMonotoneB program index code = true ↔
      RankMonotone program index code := by
  simp [rankMonotoneB]

/-- Combined reflected decoder check: exact table length, output bounds, and
finite rank monotonicity. -/
def decoderCheckB (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) : Bool :=
  decide (program.decoder.length = index.tableLength program.scale) &&
    outputBoundB program code && rankMonotoneB program index code

/-- `decodeAtRank` at the canonical rank is the existing `decodeBlock`. -/
theorem decodeAtRank_blockRankFin (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (content : Blocks.Content d program.scale
      (TileType d (GluePort Label))) :
    decodeAtRank program index code
        (blockRankFin index program.scale content) =
      program.decodeBlock index code content := rfl

/-- A genuine content extension induces the finite rank order checked above. -/
theorem rankExtends_of_isSubconfiguration (program : ProgramData)
    (index : PlatformTileIndex platform)
    {small large : Blocks.Content d program.scale
      (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large) :
    RankExtends index program.scale
      (blockRankFin index program.scale small)
      (blockRankFin index program.scale large) := by
  intro cell
  simp only [symbolsAtRank_blockRankFin]
  apply index.symbolOf_extends
  intro tile htile
  exact hsub (finFunctionFinEquiv.symm cell) tile htile

/-- Finite rank monotonicity is exactly the existing arbitrary-content
monotonicity clause.  The reverse direction uses canonical physical
realizations of both ranks. -/
theorem rankMonotone_iff_mono (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) :
    RankMonotone program index code ↔
      ∀ {small large : Blocks.Content d program.scale
          (TileType d (GluePort Label))},
        Configuration.IsSubconfiguration small large →
          ∀ {tile : TileType targetDim (GluePort code.Label)},
            program.decodeBlock index code small = some tile →
              program.decodeBlock index code large = some tile := by
  constructor
  · intro hmonotone small large hsub tile hdecode
    have hrank := hmonotone
      (blockRankFin index program.scale small)
      (blockRankFin index program.scale large)
      (rankExtends_of_isSubconfiguration program index hsub)
    rw [decodeAtRank_blockRankFin] at hrank
    rw [decodeAtRank_blockRankFin] at hrank
    rcases hrank with hnone | heq
    · rw [hdecode] at hnone
      contradiction
    · rw [hdecode] at heq
      exact heq
  · intro hmono smallRank largeRank hextends
    cases hsmall : decodeAtRank program index code smallRank with
    | none => exact Or.inl rfl
    | some tile =>
        right
        have hsub := contentOfRank_mono index program.scale hextends
        have hsmallContent :
            program.decodeBlock index code
                (contentOfRank index program.scale smallRank) = some tile := by
          calc
            program.decodeBlock index code
                (contentOfRank index program.scale smallRank) =
                decodeAtRank program index code
                  (blockRankFin index program.scale
                    (contentOfRank index program.scale smallRank)) :=
              (decodeAtRank_blockRankFin program index code _).symm
            _ = decodeAtRank program index code smallRank := by
              rw [blockRankFin_contentOfRank]
            _ = some tile := hsmall
        have hlargeContent := hmono hsub hsmallContent
        have hlargeRank :
            decodeAtRank program index code largeRank = some tile := by
          calc
            decodeAtRank program index code largeRank =
                decodeAtRank program index code
                  (blockRankFin index program.scale
                    (contentOfRank index program.scale largeRank)) := by
              rw [blockRankFin_contentOfRank]
            _ = program.decodeBlock index code
                (contentOfRank index program.scale largeRank) :=
              decodeAtRank_blockRankFin program index code _
            _ = some tile := hlargeContent
        exact hlargeRank

/-- Soundness of the finite Boolean decoder check. -/
theorem decoderCheckB_sound (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hcheck : decoderCheckB program index code = true) :
    program.DecoderValid index code := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  refine
    { length_eq := of_decide_eq_true hprefix.1
      output_lt := (outputBoundB_eq_true_iff program code).mp hprefix.2
      mono := ?_ }
  intro small large hsub tile hdecode
  have hmonotone : RankMonotone program index code :=
    (rankMonotoneB_eq_true_iff program index code).mp hparts.2
  have hrank := hmonotone
    (blockRankFin index program.scale small)
    (blockRankFin index program.scale large)
    (rankExtends_of_isSubconfiguration program index hsub)
  rw [decodeAtRank_blockRankFin] at hrank
  rw [decodeAtRank_blockRankFin] at hrank
  rcases hrank with hnone | heq
  · rw [hdecode] at hnone
    contradiction
  · rw [hdecode] at heq
    exact heq

/-- The Boolean checker is an exact reflection of the existing three-field
`DecoderValid` record, not merely a sufficient strengthening. -/
theorem decoderCheckB_eq_true_iff (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) :
    decoderCheckB program index code = true ↔
      program.DecoderValid index code := by
  constructor
  · exact decoderCheckB_sound program index code
  · intro hvalid
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, ?_⟩
    · apply Bool.and_eq_true_iff.mpr
      exact
        ⟨decide_eq_true hvalid.length_eq,
          (outputBoundB_eq_true_iff program code).mpr hvalid.output_lt⟩
    · apply (rankMonotoneB_eq_true_iff program index code).mpr
      exact (rankMonotone_iff_mono program index code).mpr hvalid.mono

/-- A table with the wrong length cannot pass the combined check. -/
theorem decoderCheckB_eq_false_of_length_ne (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hlength : program.decoder.length ≠
      index.tableLength program.scale) :
    decoderCheckB program index code = false := by
  apply Bool.eq_false_iff.mpr
  intro hcheck
  exact hlength (decoderCheckB_sound program index code hcheck).length_eq

/-- Any out-of-range defined output makes the combined check fail. -/
theorem decoderCheckB_eq_false_of_bad_output (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    {targetId : ℕ} (hmem : some targetId ∈ program.decoder)
    (hout : code.tiles.length ≤ targetId) :
    decoderCheckB program index code = false := by
  apply Bool.eq_false_iff.mpr
  intro hcheck
  have hlt := (decoderCheckB_sound program index code hcheck).output_lt
    (some targetId) hmem targetId rfl
  exact (Nat.not_lt.mpr hout) hlt

/-- A witnessed failure of the finite rank order makes the combined check
fail before any representation is constructed. -/
theorem decoderCheckB_eq_false_of_not_rankMonotone (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hmono : ¬ RankMonotone program index code) :
    decoderCheckB program index code = false := by
  apply Bool.eq_false_iff.mpr
  intro hcheck
  have hparts := Bool.and_eq_true_iff.mp hcheck
  exact hmono
    ((rankMonotoneB_eq_true_iff program index code).mp hparts.2)

/-- A genuine content extension that changes or deletes an already defined
decode is an executable rejection witness for the combined checker. -/
theorem decoderCheckB_eq_false_of_content_counterexample
    (program : ProgramData) (index : PlatformTileIndex platform)
    {targetDim : ℕ} (code : CanonicalTargetCode targetDim)
    {small large : Blocks.Content d program.scale
      (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large)
    {tile : TileType targetDim (GluePort code.Label)}
    (hsmall : program.decodeBlock index code small = some tile)
    (hlarge : program.decodeBlock index code large ≠ some tile) :
    decoderCheckB program index code = false := by
  apply Bool.eq_false_iff.mpr
  intro hcheck
  have hvalid :=
    (decoderCheckB_eq_true_iff program index code).mp hcheck
  exact hlarge (hvalid.mono hsub hsmall)

end ProgramData
end Simulation
end Tile
