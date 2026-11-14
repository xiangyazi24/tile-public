/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Clean

@[expose] public section


/-!
# Target-side transport of block representations

A block representation decodes simulator macroblock contents to target tiles.
When the target system is relabeled, the representation must follow on its
*output* side only: the simulator, the scale, and the sampled contents are
untouched.  This module defines that transport for an arbitrary *checked*
output map `f : targetTileA → Option targetTileB` — `f` may sanitize a value
to `none` — and proves:

* the transported decoder is `Option.bind` of the old decoder, definitionally;
* `Representation.valid` is preserved for **every** output map, with no
  hypothesis at all: even when the old decoder emits a tile outside any legal
  target inventory on some arbitrary unreachable block, sanitizing it to
  `none` cannot break monotonicity, because a decode that is undefined makes
  no persistence demand;
* the decode-some inversion and the represented-configuration equations,
  including the exact `Option.map` form on the legal boundary — when the old
  representation ranges in an inventory (`RangeIn`) on which `f` is total;
* clean mapping depends on the represented image only through its support,
  so it transports across any support-preserving change of target payload.

Everything here is generic in the two target tile types; the tile-system
instantiation with a used-glue relabeling lives in
`Tile.Simulation.RelabelTarget`.
-/

namespace Tile
namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTileA targetTileB : Type*}

namespace Representation

/-- Checked target-output transport of a block representation.  The decoder
becomes `Option.bind` of the old decoder: undefined blocks stay undefined,
and outputs sanitized by `f` become undefined.  Validity is preserved for an
arbitrary `f`: if the transported decode of a small content is defined, the
old decode was defined with an unsanitized output, the old validity carries
that exact output to every extension, and `f` treats it identically there. -/
def relabelTarget
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB) :
    Representation simulatorDim targetDim scale simulatorTile targetTileB where
  decode content := (R.decode content).bind f
  valid := by
    intro small large target hsub hdecode
    cases hsmall : R.decode small with
    | none => rw [hsmall] at hdecode; exact absurd hdecode (by simp)
    | some tileA =>
        rw [hsmall] at hdecode
        rw [R.valid hsub hsmall]
        exact hdecode

@[simp]
theorem relabelTarget_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (content : Content simulatorDim scale simulatorTile) :
    (R.relabelTarget f).decode content = (R.decode content).bind f := rfl

/-- Decode-some inversion for the transported representation: a defined
transported decode is exactly an old defined decode whose output `f` keeps. -/
theorem relabelTarget_decode_eq_some_iff
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (content : Content simulatorDim scale simulatorTile)
    (tileB : targetTileB) :
    (R.relabelTarget f).decode content = some tileB ↔
      ∃ tileA, R.decode content = some tileA ∧ f tileA = some tileB := by
  rw [relabelTarget_decode]
  cases hdecode : R.decode content with
  | none => simp
  | some tileA => simp

/-- The transported represented configuration, cell by cell.  This is the
raw equation with no legality hypothesis. -/
@[simp]
theorem relabelTarget_represented_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    (R.relabelTarget f).represented slice simulator q =
      (R.represented slice simulator q).bind f := rfl

/-- The transported represented configuration as a function.  Raw form,
before any inventory hypothesis. -/
theorem relabelTarget_represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile) :
    (R.relabelTarget f).represented slice simulator =
      fun q => (R.represented slice simulator q).bind f := rfl

/-- On the legal boundary the transport is a total payload map: if the old
representation ranges in an inventory on which `f` never sanitizes — it
agrees with a total map `g` there — then the transported represented
configuration is exactly the `g`-mapped one.  This is the equation consumed
by the simulation-clause transports.  The range hypothesis is the
`Blocks.Representation.RangeIn` predicate spelled out; this Blocks-generic
module deliberately does not import the Simulation layer that names it. -/
theorem relabelTarget_represented_map
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    {f : targetTileA → Option targetTileB} {g : targetTileA → targetTileB}
    {inventory : Finset targetTileA}
    (hrange : ∀ content tile, R.decode content = some tile →
      tile ∈ inventory)
    (hf : ∀ tile ∈ inventory, f tile = some (g tile))
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile) :
    (R.relabelTarget f).represented slice simulator =
      fun q => (R.represented slice simulator q).map g := by
  funext q
  rw [relabelTarget_represented_apply]
  cases hdecode : R.represented slice simulator q with
  | none => rfl
  | some tileA =>
      have hmem : tileA ∈ inventory := hrange _ tileA hdecode
      simp [hf tileA hmem]

/-- Range containment transports through the checked output map.  Both range
statements are the `Blocks.Representation.RangeIn` predicate spelled out. -/
theorem relabelTarget_rangeIn
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    {f : targetTileA → Option targetTileB}
    {inventoryA : Finset targetTileA} {inventoryB : Finset targetTileB}
    (hrange : ∀ content tile, R.decode content = some tile →
      tile ∈ inventoryA)
    (hf : ∀ tileA ∈ inventoryA, ∀ tileB,
      f tileA = some tileB → tileB ∈ inventoryB) :
    ∀ content tileB, (R.relabelTarget f).decode content = some tileB →
      tileB ∈ inventoryB := by
  intro content tileB hdecode
  rcases (relabelTarget_decode_eq_some_iff R f content tileB).mp hdecode with
    ⟨tileA, hdecodeA, hAB⟩
  exact hf tileA (hrange content tileA hdecodeA) tileB hAB

/-- An empty-undefined decoder stays empty-undefined under any checked
output map. -/
theorem relabelTarget_emptyUndefined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB) (h : R.EmptyUndefined) :
    (R.relabelTarget f).EmptyUndefined := by
  show (R.relabelTarget f).decode Configuration.empty = none
  rw [relabelTarget_decode, h]
  rfl

end Representation

/-- Clean mapping sees the represented target only through its occupied
support, so it transports across any support-preserving change of the target
payload — in particular across checked relabeling on the legal boundary. -/
theorem MapsCleanlyTo.of_support_eq
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {targetA : Configuration (Geometry.Position targetDim) targetTileA}
    {targetB : Configuration (Geometry.Position targetDim) targetTileB}
    (hclean : MapsCleanlyTo scale slice simulator targetA)
    (hsupport : targetB.support = targetA.support) :
    MapsCleanlyTo scale slice simulator targetB := by
  rcases hclean with horigin | hregular
  · exact Or.inl horigin
  · refine Or.inr fun p hp => ?_
    rcases hregular p hp with ⟨q, hq, hface⟩
    refine ⟨q, ?_, hface⟩
    rw [hsupport]
    exact hq

/-! ## Regression: a foreign old decoder output is sanitized harmlessly

The old decoder below emits the fixed abstract value `7` on *every* block —
including blocks no simulator ever realizes — and the checked map rejects
exactly that value.  The transported representation still packages with the
`valid` proof of `relabelTarget` itself, no extra hypotheses: sanitizing a
foreign output cannot break representation monotonicity.
-/

/-- A degenerate constant representation over abstract payloads: every block
— reachable or not — decodes to the "foreign" value `7`.  Constant decoders
are trivially monotone. -/
def foreignOutputRepresentation : Representation 1 1 1 ℕ ℕ where
  decode _ := some 7
  valid := fun _ h => h

/-- The checked transport sanitizes the foreign output on every block, and
the packaging succeeded with no side conditions. -/
theorem foreignOutputRepresentation_sanitized
    (content : Content 1 1 ℕ) :
    (foreignOutputRepresentation.relabelTarget
        fun tile => if tile = 7 then none else some tile).decode content =
      none := by
  rw [Representation.relabelTarget_decode]
  show (some 7).bind (fun tile => if tile = 7 then none else some tile) = none
  simp

end Blocks
end Tile
