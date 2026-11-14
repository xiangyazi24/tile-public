/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalTarget
public import Tile.Simulation.PlatformIndex
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


/-!
# Runtime program data and its deterministic semantic projections

This module defines the executable compiler's *output* type and its complete
semantics.  A `ProgramData` is fixed first-order data — a scale predecessor,
a finite seed list of coordinate/platform-id pairs, and a complete block
decoder table — with a `Primcodable` instance.  Its semantics consists of
three total deterministic projections relative to the fixed platform
numbering:

* `scale`, always positive by construction (`scalePred + 1`);
* `decodeSeed`, the finite simulator seed assembly, with fixed defaults on
  malformed entries and `SeedValid` characterizing well-formedness;
* `decodeBlock`, the macroblock decoder obtained by ranking a block content
  with the canonical mixed-radix rank over `Offset simulatorDim scale` and
  looking up the table, with `DecoderValid` characterizing well-formedness.

The initialized simulator system of a valid program has *exactly* the fixed
platform's glue physics, inventory, and advertised temperature, and *exactly*
the decoded program seed; these four projection equations and the resulting
`TilePlatform.ProgramsAt` certificate are proved definitionally.  Similarly,
a valid decoder table packages into a `Blocks.Representation` whose `decode`
field is definitionally `decodeBlock`, ranges inside the canonical target
inventory (`Blocks.Representation.RangeIn`), and is proof-irrelevant in the
validity witness.

No compiler-chosen type, interpreter field, or existential simulator appears
anywhere in this module: every semantic object is a fixed function of the
program data, the fixed platform numbering, and (for the decoder's output
alphabet) the canonical target code.  The table is kept complete — its length
is exactly `(tileCount + 1) ^ (scale ^ simulatorDim)` — even though it is
exponentially large in the scale; the source obligation is computability, not
complexity.
-/

namespace Tile
namespace Blocks
namespace Representation

/-- A representation ranges in a finite inventory when every defined decode
output is an inventory member.  This is the interface fact connecting a block
decoder's outputs to a target system's tile set; it is stated for arbitrary
representations so that future relabeling transports can reuse it. -/
def RangeIn {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (inventory : Finset targetTile) : Prop :=
  ∀ content tile, R.decode content = some tile → tile ∈ inventory

end Representation
end Blocks

namespace Simulation

open ATAM

universe v

/-! ## 1. Program syntax

The compiler output is fixed first-order data.  Nothing in this section
mentions simulator labels, tiles, or targets: a program consists of numerals
and finite lists.
-/

/-- One runtime seed placement: a coordinate vector and a platform tile id.
Coordinates are raw integers and the id points into the fixed platform
numbering, so a placement is dimension-free first-order data. -/
structure SeedPlacementCode where
  coords : List ℤ
  tileId : ℕ

namespace SeedPlacementCode

/-- Seed placements are literally coordinate/id pairs. -/
def equivData : SeedPlacementCode ≃ List ℤ × ℕ where
  toFun entry := (entry.coords, entry.tileId)
  invFun data := ⟨data.1, data.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SeedPlacementCode :=
  Primcodable.ofEquiv _ equivData

/-- Total deterministic decoding of the placement coordinate at dimension
`d`: missing entries default to `0`, excess entries are ignored.  Seed
validity separately demands arity exactly `d`. -/
def position (d : ℕ) (entry : SeedPlacementCode) : Geometry.Position d :=
  fun i => entry.coords.getD i 0

end SeedPlacementCode

/-- The complete runtime program: the macroblock scale as a predecessor (so
the decoded scale is always positive), the finite simulator seed, and the
complete macroblock decoder table.  Table entry `none` means the block does
not decode; `some t` means target tile id `t`.  A structurally too-short
table behaves as if padded with `none` (`List.getD`), and `DecoderValid`
separately demands the exact complete length. -/
structure ProgramData where
  scalePred : ℕ
  seed : List SeedPlacementCode
  decoder : List (Option ℕ)

namespace ProgramData

/-- Programs are literally tuples of a numeral and two lists. -/
def equivData : ProgramData ≃ ℕ × List SeedPlacementCode × List (Option ℕ) where
  toFun program := (program.scalePred, program.seed, program.decoder)
  invFun data := ⟨data.1, data.2.1, data.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ProgramData :=
  Primcodable.ofEquiv _ equivData

/-- The decoded macroblock scale `scalePred + 1`.  Storing the predecessor
makes positivity a structural fact of the syntax rather than a validity
clause, so every program decodes to a legal scale. -/
def scale (program : ProgramData) : ℕ+ :=
  ⟨program.scalePred + 1, Nat.succ_pos program.scalePred⟩

@[simp]
theorem scale_val (program : ProgramData) :
    (program.scale : ℕ) = program.scalePred + 1 := (rfl)

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-! ## 2. The deterministic seed projection

The decoded program seed is a raw simulator assembly: a cell is occupied
exactly when some listed placement decodes to it, the first matching entry
wins, and tiles are read from the platform numbering.  All defaults are
fixed; `SeedValid` excludes them together with the semantic seed obligations
of the standard `System` interface.
-/

/-- Total deterministic decoding of the program seed relative to the fixed
platform numbering.  The first placement whose decoded position matches the
queried cell supplies the tile; out-of-range ids decode to the all-blank
default tile, and unmatched cells stay vacant. -/
def decodeSeed (program : ProgramData) (index : PlatformTileIndex platform) :
    RawAssembly d (GluePort Label) := fun p =>
  match program.seed.find? fun entry => decide (entry.position d = p) with
  | none => none
  | some entry => some (index.decodeTileId entry.tileId)

/-- Seed decoding depends only on the serialized placement list, not on the
program's scale predicate or decoder rows.  This theorem is the public opacity
boundary for transporting physical seed proofs between compiler variants. -/
theorem decodeSeed_eq_of_seed_eq {first second : ProgramData}
    (index : PlatformTileIndex platform) (hseed : first.seed = second.seed) :
    first.decodeSeed index = second.decodeSeed index := by
  unfold decodeSeed
  rw [hseed]

/-- Occupancy inversion for the decoded program seed: every occupied cell is
decoded from a listed placement whose position decodes to that cell. -/
theorem decodeSeed_eq_some {program : ProgramData}
    {index : PlatformTileIndex platform} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : program.decodeSeed index p = some tile) :
    ∃ entry ∈ program.seed,
      entry.position d = p ∧ index.decodeTileId entry.tileId = tile := by
  simp only [decodeSeed] at h
  split at h
  · exact absurd h (by simp)
  · next entry hfind =>
      have hpred := List.find?_some hfind
      exact ⟨entry, List.mem_of_find?_eq_some hfind,
        of_decide_eq_true hpred, Option.some.inj h⟩

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
private theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- `List.find?` returns the first match, so an element is found as soon as no
earlier element matches.  This is the weaker hypothesis `decodeSeed` actually
needs: full `Nodup` is sufficient but not necessary. -/
private theorem find?_eq_of_no_earlier {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (pre : List α) (a : α) (post : List α),
      (∀ e ∈ pre, f e ≠ f a) →
      (pre ++ a :: post).find? (fun e => decide (f e = f a)) = some a := by
  intro pre
  induction pre with
  | nil => intro a post _; simp [List.find?_cons_of_pos]
  | cons head tail ih =>
      intro a post hpre
      have hhead : f head ≠ f a := hpre head (by simp)
      rw [List.cons_append, List.find?_cons_of_neg (by simpa using hhead)]
      exact ih a post (fun e hmem => hpre e (by simp [hmem]))

/-- A listed placement is honoured whenever no earlier placement claims its
cell.  This is the form the seed manifest can discharge cheaply: the certified
root component lives in a different macroblock, so `blockIndex` separates it
from every manifest cell without any global `Nodup`. -/
theorem decodeSeed_eq_of_no_earlier {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    {pre post : List SeedPlacementCode}
    (hsplit : program.seed = pre ++ entry :: post)
    (hpre : ∀ e ∈ pre, e.position (d := d) ≠ entry.position d) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed, hsplit]
  rw [find?_eq_of_no_earlier (fun e => e.position (d := d)) pre entry post hpre]

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

/-- Raw-seed finiteness from the finite placement list: the decoded program
seed occupies only decoded placement positions.  This holds for every
program, valid or not. -/
theorem decodeSeed_support_finite (program : ProgramData)
    (index : PlatformTileIndex platform) :
    (program.decodeSeed index).support.Finite := by
  apply Set.Finite.subset
    (program.seed.map fun entry => entry.position d).toFinset.finite_toSet
  intro p hp
  rcases hcell : program.decodeSeed index p with _ | tile
  · exact absurd hcell hp
  · rcases decodeSeed_eq_some hcell with ⟨entry, hmem, hpos, _⟩
    exact Finset.mem_coe.mpr
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, hmem, hpos⟩))

/-- Inventory use for the decoded program seed under in-range placement ids:
every decoded seed tile is a platform tile read through the numbering. -/
theorem decodeSeed_usesOnly (program : ProgramData)
    (index : PlatformTileIndex platform)
    (hlt : ∀ entry ∈ program.seed, entry.tileId < index.tileCount) :
    UsesOnly platform.tileSet (program.decodeSeed index) := by
  intro p tile htile
  rcases decodeSeed_eq_some htile with ⟨entry, hmem, _, htileEq⟩
  rw [← htileEq]
  exact index.decodeTileId_mem (hlt entry hmem)

/-- Well-formedness of a program seed relative to the fixed platform
numbering and an advertised temperature:

* every placement coordinate vector has arity exactly `d`;
* every placement id is in range of the numbering;
* no two placements decode to the same position;
* the decoded seed is a nonempty connected assembly;
* the decoded seed is stable at the advertised temperature under the fixed
  platform's glue physics.

The first three clauses exclude malformed syntax; the last two are the exact
seed obligations of the standard `System` interface, stated about the
deterministic projection itself. -/
structure SeedValid (index : PlatformTileIndex platform) (temperature : ℕ)
    (program : ProgramData) : Prop where
  coords_length : ∀ entry ∈ program.seed, entry.coords.length = d
  tileId_lt : ∀ entry ∈ program.seed, entry.tileId < index.tileCount
  positions_nodup :
    (program.seed.map fun entry => entry.position d).Nodup
  isAssembly : IsAssembly (program.decodeSeed index)
  stable :
    Stable temperature platform.glue.interactionLaw (program.decodeSeed index)

/-- Seed validity is invariant under replacement of decoder rows: only the
serialized seed list and its deterministic decoded configuration occur in the
contract.  Factoring this transport over abstract programs prevents enormous
concrete decoder terms from entering downstream seed proofs. -/
theorem SeedValid.transport
    (index : PlatformTileIndex platform)
    {first second : ProgramData} {temperature : ℕ}
    (hvalid : first.SeedValid index temperature)
    (hseed : first.seed = second.seed)
    (hdecode : first.decodeSeed index = second.decodeSeed index) :
    second.SeedValid index temperature := by
  refine
    { coords_length := ?_
      tileId_lt := ?_
      positions_nodup := ?_
      isAssembly := ?_
      stable := ?_ }
  · intro entry hmem
    apply hvalid.coords_length entry
    rwa [hseed]
  · intro entry hmem
    apply hvalid.tileId_lt entry
    rwa [hseed]
  · rw [← hseed]
    exact hvalid.positions_nodup
  · rw [← hdecode]
    exact hvalid.isAssembly
  · rw [← hdecode]
    exact hvalid.stable

/-! ## 3. The exact initialized simulator

A valid program initializes the fixed platform: the system's glue physics,
inventory, and temperature are *exactly* the platform data, and its seed is
*exactly* the decoded program seed.  All four projections are definitional
equations, and together they discharge `TilePlatform.ProgramsAt`.
-/

/-- The exact initialized simulator system of a valid program.  Every data
field is either fixed platform data or the deterministic seed projection; the
`SeedValid` witness only discharges the interface proofs. -/
def system (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) : System d Label where
  glue := platform.glue
  tileSet := platform.tileSet
  seed := program.decodeSeed index
  temperature := temperature
  temperature_pos := htemperature
  seed_finite := program.decodeSeed_support_finite index
  seed_isAssembly := hvalid.isAssembly
  seed_usesOnly := program.decodeSeed_usesOnly index hvalid.tileId_lt
  seed_stable := hvalid.stable

@[simp]
theorem system_glue (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).glue =
      platform.glue := (rfl)

@[simp]
theorem system_tileSet (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).tileSet =
      platform.tileSet := (rfl)

@[simp]
theorem system_seed (program : ProgramData) (index : PlatformTileIndex platform)
    (temperature : ℕ) (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).seed =
      program.decodeSeed index := (rfl)

@[simp]
theorem system_temperature (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    (program.system index temperature htemperature hvalid).temperature =
      temperature := (rfl)

/-- Packaging is proof-irrelevant: the initialized simulator depends only on
the program, the numbering, and the advertised temperature. -/
theorem system_proofIrrel (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature htemperature' : 0 < temperature)
    (hvalid hvalid' : program.SeedValid index temperature) :
    program.system index temperature htemperature hvalid =
      program.system index temperature htemperature' hvalid' := rfl

/-- The initialized simulator programs the fixed platform in the sense of the
intrinsic-universality interface: glue, inventory, and temperature agree
definitionally. -/
theorem system_programsAt (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hvalid : program.SeedValid index temperature) :
    platform.ProgramsAt temperature
      (program.system index temperature htemperature hvalid) :=
  ⟨rfl, rfl, rfl⟩

end ProgramData

/-! ## 4. The canonical mixed-radix block rank

The decoder table is indexed by ranking a macroblock content in two canonical
mixed-radix steps: offsets `Fin d → Fin scale` rank into `Fin (scale ^ d)` by
`finFunctionFinEquiv`, and the resulting symbol vector
`Fin (scale ^ d) → Fin (tileCount + 1)` ranks by the same equivalence into
`Fin ((tileCount + 1) ^ (scale ^ d))`.  Both steps are equivalences, so the
rank is a bijection between symbol vectors and table positions.
-/

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The exact length of a complete decoder table at one scale: one entry per
symbol vector over the `scale ^ d` cells of a macroblock. -/
def tableLength (index : PlatformTileIndex platform) (scale : ℕ+) : ℕ :=
  (index.tileCount + 1) ^ ((scale : ℕ) ^ d)

/-- Canonical mixed-radix rank of one finite macroblock content: read every
cell's runtime symbol in canonical offset order and interpret the resulting
digit vector in base `tileCount + 1`.  Foreign tiles read as symbol `0`, so
the rank — hence the decode — is blind to them by construction. -/
def blockRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) : ℕ :=
  (finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
    index.symbolOf (content (finFunctionFinEquiv.symm cell))).1

/-- The rank always addresses a complete table. -/
theorem blockRank_lt (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    index.blockRank scale content < index.tableLength scale :=
  (finFunctionFinEquiv _).isLt

/-- The rank depends only on the symbol vector of the content. -/
theorem blockRank_congr (index : PlatformTileIndex platform) (scale : ℕ+)
    {before after : Blocks.Content d scale (TileType d (GluePort Label))}
    (h : ∀ offset, index.symbolOf (before offset) =
      index.symbolOf (after offset)) :
    index.blockRank scale before = index.blockRank scale after :=
  congrArg (fun f => (finFunctionFinEquiv f).1)
    (funext fun cell => h (finFunctionFinEquiv.symm cell))

/-- Placing a foreign tile in a vacant cell never changes a macroblock's
rank: the vacant cell read symbol `0` before and the foreign occupant still
reads symbol `0`.  This is the arithmetic core of the deliberate foreign-tile
collapse. -/
theorem blockRank_place_foreign (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    {offset : Blocks.Offset d scale} {tile : TileType d (GluePort Label)}
    (hforeign : tile ∉ platform.tileSet) (hvacant : content offset = none) :
    index.blockRank scale (content.place offset tile) =
      index.blockRank scale content := by
  apply index.blockRank_congr
  intro offset'
  by_cases hoffset : offset' = offset
  · subst hoffset
    rw [Configuration.place_same, hvacant,
      index.symbolOf_some_of_notMem hforeign, index.symbolOf_none]
  · rw [Configuration.place_of_ne content tile hoffset]

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-! ## 5. The deterministic block decoder

`decodeBlock` is the complete semantics of the decoder table: rank the
content, look up the table, and read the output as a canonical target tile
id.  Every malformed case has a fixed default: a missing table entry (table
too short) behaves as `none`, and an out-of-range target id decodes to
`none`.  `DecoderValid` excludes both, and additionally demands the semantic
monotonicity that `Blocks.Representation.valid` requires.
-/

/-- Total deterministic macroblock decoding through the table.  The output
alphabet is the canonical target code's decoded tile type, so the decoder's
semantics is a fixed function of program data, platform numbering, and
target code. -/
def decodeBlock (program : ProgramData) (index : PlatformTileIndex platform)
    {targetDim : ℕ} (code : CanonicalTargetCode targetDim)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    Option (TileType targetDim (GluePort code.Label)) :=
  match program.decoder.getD (index.blockRank program.scale content) none with
  | none => none
  | some targetId =>
      if h : targetId < code.tiles.length then
        some (code.decodeTile (code.tiles[targetId]'h))
      else none

/-- Decode inversion: every defined block decode reads an in-range table
entry and outputs the decoding of a listed target tile. -/
theorem decodeBlock_eq_some {program : ProgramData}
    {index : PlatformTileIndex platform} {targetDim : ℕ}
    {code : CanonicalTargetCode targetDim}
    {content : Blocks.Content d program.scale (TileType d (GluePort Label))}
    {tile : TileType targetDim (GluePort code.Label)}
    (h : program.decodeBlock index code content = some tile) :
    ∃ targetId : ℕ, ∃ hlt : targetId < code.tiles.length,
      program.decoder.getD (index.blockRank program.scale content) none =
          some targetId ∧
        code.decodeTile (code.tiles[targetId]'hlt) = tile := by
  unfold decodeBlock at h
  split at h
  · exact absurd h (by simp)
  · next targetId hentry =>
      split at h
      · next hlt => exact ⟨targetId, hlt, hentry, Option.some.inj h⟩
      · exact absurd h (by simp)

/-- Foreign payloads are invisible to the block decoder: placing a tile the
platform does not own into a vacant cell leaves the decode literally
unchanged.  Consequently no foreign addition can destroy an already-defined
decode, which is what representation monotonicity demands of extensions by
foreign tiles. -/
theorem decodeBlock_place_foreign (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    {content : Blocks.Content d program.scale (TileType d (GluePort Label))}
    {offset : Blocks.Offset d program.scale}
    {tile : TileType d (GluePort Label)}
    (hforeign : tile ∉ platform.tileSet) (hvacant : content offset = none) :
    program.decodeBlock index code (content.place offset tile) =
      program.decodeBlock index code content := by
  unfold decodeBlock
  rw [index.blockRank_place_foreign program.scale content hforeign hvacant]

/-- Well-formedness of a decoder table relative to the fixed platform
numbering and a canonical target code:

* the table is complete — its length is exactly
  `(tileCount + 1) ^ (scale ^ simulatorDim)`;
* every defined output is an in-range canonical target tile id;
* the induced block decode is monotone under all content extensions: a
  defined decode survives, unchanged, into every extension of its content.

Monotonicity is stated for arbitrary content extensions — including
extensions by tiles outside the fixed platform — exactly matching the
quantification of `Blocks.Representation.valid`. -/
structure DecoderValid (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) (program : ProgramData) : Prop where
  length_eq : program.decoder.length = index.tableLength program.scale
  output_lt : ∀ output ∈ program.decoder, ∀ targetId : ℕ,
    output = some targetId → targetId < code.tiles.length
  mono : ∀ {small large :
      Blocks.Content d program.scale (TileType d (GluePort Label))},
    Configuration.IsSubconfiguration small large →
      ∀ {tile : TileType targetDim (GluePort code.Label)},
        program.decodeBlock index code small = some tile →
          program.decodeBlock index code large = some tile

/-! ## 6. Exact packaging into a block representation

A valid decoder table packages into the repository's `Blocks.Representation`
interface.  The decode field is definitionally `decodeBlock`, the packaging
is proof-irrelevant in the validity witness, and the representation ranges in
the canonical target inventory.
-/

/-- The exact block representation of a valid decoder table.  The `decode`
field is the deterministic projection `decodeBlock`; the `DecoderValid`
witness only discharges the monotonicity proof and leaves no trace in the
data. -/
def representation (program : ProgramData) (index : PlatformTileIndex platform)
    {targetDim : ℕ} (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)) where
  decode := program.decodeBlock index code
  valid hsub hdecode := hvalid.mono hsub hdecode

@[simp]
theorem representation_decode (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    (program.representation index code hvalid).decode =
      program.decodeBlock index code := (rfl)

/-- Packaging is proof-irrelevant: the representation depends only on the
program, the numbering, and the target code. -/
theorem representation_proofIrrel (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid hvalid' : program.DecoderValid index code) :
    program.representation index code hvalid =
      program.representation index code hvalid' := rfl

/-- The table representation ranges in the canonical target inventory: every
defined block decode outputs the decoding of a listed target tile.  This
holds for every valid table by decode inversion alone. -/
theorem representation_rangeIn (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    (program.representation index code hvalid).RangeIn code.tileFinset := by
  intro content tile hdecode
  rw [representation_decode] at hdecode
  rcases decodeBlock_eq_some hdecode with ⟨targetId, hlt, _, htile⟩
  rw [← htile]
  exact List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨code.tiles[targetId]'hlt, List.getElem_mem hlt, rfl⟩)

end ProgramData

end Simulation
end Tile
