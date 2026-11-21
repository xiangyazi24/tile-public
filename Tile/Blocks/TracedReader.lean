/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.AnchoredRepresentation

/-!
# Readers that follow a trace of occupied cells

Root 1740 reduces a valid anchored decoder to one monotone reader per tag.
This module supplies those readers in the only shape that can be monotone on
arbitrary contents.

The rule is narrow and worth stating as a rule.  A successful read may consult
the tile **present** at the coordinate it is standing on, and may compute its
next coordinate from that tile and from finite internal state.  It may stop
only on a tile that positively announces an answer.  What it may never do is
let a *negative* fact steer it: a reader that goes east *because* the northern
neighbour is empty reads one answer from a small content and another from an
extension that fills the north, and no such reader is monotone.

Under that rule monotonicity is mechanical, and `run_mono` proves it once for
every reader of this shape: each coordinate the successful run visits is
occupied, so it carries the same tile in any extension, so every branch and
every step repeats and the same terminal is reached.

Fuel bounds the walk.  It is a natural number chosen by the reader, not a
constant of the theory, so a walk whose length grows with the block is allowed;
what is not allowed is a walk that runs forever and is declared successful.
-/
namespace Tile
namespace Blocks

variable {simulatorDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile State : Type*}

/-- What a reader does when it lands on a tile: answer, or move on. -/
inductive TraceStep (simulatorDim : ℕ) (scale : ℕ+) (targetTile State : Type*)
  | answer (target : targetTile)
  | move (next : Offset simulatorDim scale) (state : State)

/-- A reader that walks from cell to cell, deciding only on tiles it finds. -/
structure TracedReader (simulatorDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile State : Type*) where
  /-- Where the walk begins. -/
  start : Offset simulatorDim scale
  /-- The state it begins in. -/
  initial : State
  /-- Answer or next coordinate, as a function of the tile actually present. -/
  step : simulatorTile → State → TraceStep simulatorDim scale targetTile State
  /-- A bound on the number of cells the walk may visit. -/
  fuel : ℕ

namespace TracedReader

variable (R : TracedReader simulatorDim scale simulatorTile targetTile State)

/-- Walk from `p` in state `s`, for at most `n` more cells. -/
def run (content : Content simulatorDim scale simulatorTile) :
    ℕ → Offset simulatorDim scale → State → Option targetTile
  | 0, _, _ => none
  | n + 1, p, s =>
      match content p with
      | none => none
      | some tile =>
          match R.step tile s with
          | .answer t => some t
          | .move p' s' => run content n p' s'

/-- **The walk is monotone.**  Every cell a successful walk visits is occupied,
so an extension carries the same tile there, and the whole walk repeats. -/
theorem run_mono (content extension : Content simulatorDim scale simulatorTile)
    (hsub : Configuration.IsSubconfiguration content extension) :
    ∀ (n : ℕ) (p : Offset simulatorDim scale) (s : State) {t : targetTile},
      R.run content n p s = some t → R.run extension n p s = some t := by
  intro n
  induction n with
  | zero => intro p s t h; exact absurd h (by simp [run])
  | succ n ih =>
      intro p s t h
      cases hcell : content p with
      | none =>
          simp only [run, hcell] at h
          exact absurd h (by simp)
      | some tile =>
          have hext : extension p = some tile := hsub p tile hcell
          simp only [run, hcell] at h
          simp only [run, hext]
          revert h
          cases R.step tile s with
          | answer t' => intro h; exact h
          | move p' s' => intro h; exact ih p' s' h

/-- The reader as a function of the content alone. -/
def read (content : Content simulatorDim scale simulatorTile) : Option targetTile :=
  R.run content R.fuel R.start R.initial

theorem read_mono (content extension : Content simulatorDim scale simulatorTile)
    (hsub : Configuration.IsSubconfiguration content extension) {t : targetTile}
    (h : R.read content = some t) : R.read extension = some t :=
  R.run_mono content extension hsub R.fuel R.start R.initial h

end TracedReader

/-- **A tagged family of traced readers is a valid representation.**  This is
the whole in-situ decoder interface: one anchor cell naming the winner, and one
occupied-cell walk per winner.  Nothing here is specific to a construction. -/
def tracedAnchoredDecoder {targetDim : ℕ} {Tag : Type*}
    (anchor : Offset simulatorDim scale)
    (tagOf : simulatorTile → Option Tag)
    (reader : Tag → TracedReader simulatorDim scale simulatorTile targetTile State) :
    AnchoredDecoder simulatorDim targetDim scale simulatorTile targetTile Tag where
  anchor := anchor
  tagOf := tagOf
  read := fun w content => (reader w).read content
  read_mono := by
    intro w small large hsub t h
    exact (reader w).read_mono small large hsub h

@[simp] theorem tracedAnchoredDecoder_read {targetDim : ℕ} {Tag : Type*}
    (anchor : Offset simulatorDim scale) (tagOf : simulatorTile → Option Tag)
    (reader : Tag → TracedReader simulatorDim scale simulatorTile targetTile State)
    (w : Tag) (content : Content simulatorDim scale simulatorTile) :
    (tracedAnchoredDecoder (targetDim := targetDim) anchor tagOf reader).read w content
      = (reader w).read content := rfl

/-- And therefore a representation, with no side condition at all. -/
def tracedRepresentation {targetDim : ℕ} {Tag : Type*}
    (anchor : Offset simulatorDim scale)
    (tagOf : simulatorTile → Option Tag)
    (reader : Tag → TracedReader simulatorDim scale simulatorTile targetTile State) :
    Representation simulatorDim targetDim scale simulatorTile targetTile :=
  (tracedAnchoredDecoder (targetDim := targetDim) anchor tagOf reader).toRepresentation

end Blocks
end Tile

namespace Tile.Blocks
#print axioms TracedReader.run_mono
#print axioms TracedReader.read_mono
#print axioms tracedAnchoredDecoder
#print axioms tracedRepresentation
end Tile.Blocks
