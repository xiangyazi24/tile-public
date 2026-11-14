/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.FlatMovie
public import Tile.Negative.FiniteAlphabet

@[expose] public section


/-!
# The three-dimensional signature alphabet, from the finite tile set

This is the three-dimensional counterpart of `Tile.Negative.FiniteAlphabet`,
and it exists for the same reason: the counting step needs a finite alphabet of
flat bond-movie signatures, and it must **not** obtain one by assuming the
ambient glue-label type is finite.  For a negative theorem such an assumption
is a proper weakening — it would leave simulators over an infinite label type
unrefuted — and the source assumes a finite tile set, not a finite label type.

Everything genuinely dimension-independent is imported rather than restated.
From `Tile.Negative.FiniteAlphabet` we reuse verbatim:

* `systemGlues S : Finset Label`, the labels occurring on faces of tiles of
  `S.tileSet`, already stated for a system of arbitrary dimension;
* `label_mem_systemGlues_of_mem_eventsOfMovie`, the bridge lemma saying that
  every label recorded by a bond movie is read off a tile actually present in
  the final assembly — also already dimension-generic;
* `flatCodeFinset`, `mem_flatCodeFinset`, `card_flatCodeFinset`, the explicit
  `Finset` of padded codes over a palette;
* `repeated_code_finset` and `repeated_every_third_finset`, the pigeonhole over
  a `Finset` alphabet.

What is genuinely three-dimensional is only the *slot count*: the transverse
carrier of a straight arm is the five-block cross, so the alphabet is indexed
by `Fintype.card (ArmSlot3 scale) = 10 m²` slots rather than `6 m`.  Hence this
module supplies exactly three things: the membership of a 3D signature in the
palette alphabet, the resulting bound, and the selection theorem — after which
the translated-movie equality that the splice consumes is derived from the
signature equality by the already-proved
`flatMovieSignature3_eq_implies_translated_bondMovie_eq`.

No declaration here, and nothing it depends on, assumes `Fintype Label` or
`Finite Label`.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM

section Alphabet

variable {Label : Type*} [DecidableEq Label]

/-- The signature of a genuine three-dimensional bond movie against a final
assembly that uses only the system's inventory lands in the palette alphabet.

This is the `hmaps` hypothesis of `repeated_every_third_finset`, discharged
rather than assumed.  The proof is the dimension-generic bridge lemma applied
to each recorded event: a padded code entry comes from an event of the movie,
and that event's label is read off a placed tile. -/
theorem flatMovieSignature3_mem_flatCodeFinset
    (scale : ℕ+) (cut : ℤ) {S : System 3 Label} (glue : GluePhysics Label)
    {final : RawAssembly 3 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (window : Geometry.Window 3) (placements : List S.Placement) :
    flatMovieSignature3 scale cut
        (Movies.bondMovieOf glue final window placements) ∈
      flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S) := by
  refine mem_flatCodeFinset.mpr ?_
  intro index slot label hcode
  have hmem := List.mem_of_getElem? hcode
  rcases List.mem_map.mp hmem with ⟨event, hevent, hcodeEq⟩
  have hlabel : event.label = label := congrArg Prod.snd hcodeEq
  rw [← hlabel]
  exact label_mem_systemGlues_of_mem_eventsOfMovie glue huses window placements
    hevent

/-- The number of sampled cuts the three-dimensional counting argument must
exceed, computed from the system's own finite inventory.  This replaces
`Fintype.card (FlatMovieSignatureCode3 scale Label)` and needs no instance on
`Label`. -/
def signatureBoundOf3 (scale : ℕ+) (S : System 3 Label) : ℕ :=
  (flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S)).card

/-- Closed form of the bound: with `10 m²` slots and a palette of `g` labels
there are `(10 m² · g + 1) ^ (10 m²)` codes. -/
theorem signatureBoundOf3_eq (scale : ℕ+) (S : System 3 Label) :
    signatureBoundOf3 scale S =
      (Fintype.card (ArmSlot3 scale) * (systemGlues S).card + 1) ^
        Fintype.card (ArmSlot3 scale) :=
  card_flatCodeFinset _ _

/-- The three-dimensional selection step, with no finiteness assumption on
`Label`: among `signatureBoundOf3 scale S + 1` cuts sampled every third
macroblock, two carry the same flat bond-movie signature, and their
displacement is at least three macroblocks and stays in the sampled residue
class.

The `UsesOnly` hypothesis is free at any legal state (`final.2.1`), so this
needs nothing the finite-label version did not need. -/
theorem exists_repeated_flatMovieSignature3
    (scale : ℕ+) (base : ℤ) {S : System 3 Label} (glue : GluePhysics Label)
    {final : RawAssembly 3 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (placements : List S.Placement)
    (windows : Fin (signatureBoundOf3 scale S + 1) → Geometry.Window 3) :
    ∃ first second : Fin (signatureBoundOf3 scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature3 scale (sampledCut base first)
                (Movies.bondMovieOf glue final (windows first) placements) =
              flatMovieSignature3 scale (sampledCut base second)
                (Movies.bondMovieOf glue final (windows second)
                  placements) := by
  obtain ⟨first, second, hlt, hequal, hgap, hdelta⟩ :=
    repeated_every_third_finset
      (flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S))
      (fun index => flatMovieSignature3 scale (sampledCut base index)
        (Movies.bondMovieOf glue final (windows index) placements))
      (fun index => flatMovieSignature3_mem_flatCodeFinset scale _ glue huses
        (windows index) placements)
      base
  exact ⟨first, second, hlt, by simpa [sampledCut] using hgap,
    by simpa [sampledCut] using hdelta, hequal⟩

/-- The finite-label-free replacement for `exists_repeated_translated_flatBondMovie3`.

Two of the sampled cuts carry equal signatures, and for genuine confined movies
signature equality upgrades to the exact translated bond-movie equality that
the dimension-generic splice consumes, with the three-dimensional shift
`m · (delta, 0, 0)`.  This is the theorem the 3D selection layer should call;
the ambient-`Fintype` variant must not appear on the reachable chain. -/
theorem exists_repeated_translated_flatBondMovie3_of_usesOnly
    (scale : ℕ+) (base : ℤ) (glue : GluePhysics Label)
    {S : System 3 Label} {start final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (windows : Fin (signatureBoundOf3 scale S + 1) → Geometry.Window 3)
    (hconfined : ∀ index : Fin (signatureBoundOf3 scale S + 1),
      MovieConfined3 scale (sampledCut base index)
        (Movies.bondMovieOf glue final.1 (windows index) placements)) :
    ∃ first second : Fin (signatureBoundOf3 scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            Movies.bondMovieOf glue final.1 (windows first) placements =
              Movies.translate
                (-Blocks.scaleVector scale
                  ![sampledCut base second - sampledCut base first, 0, 0])
                (Movies.bondMovieOf glue final.1 (windows second)
                  placements) := by
  obtain ⟨first, second, hlt, hgap, hdelta, hsignature⟩ :=
    exists_repeated_flatMovieSignature3 scale base glue final.2.1 placements
      windows
  refine ⟨first, second, hlt, hgap, hdelta, ?_⟩
  have hcut :
      sampledCut base first +
          (sampledCut base second - sampledCut base first) =
        sampledCut base second := by ring
  have hright : MovieConfined3 scale
      (sampledCut base first +
        (sampledCut base second - sampledCut base first))
      (Movies.bondMovieOf glue final.1 (windows second) placements) := by
    rw [hcut]
    exact hconfined second
  refine flatMovieSignature3_eq_implies_translated_bondMovie_eq scale
    (sampledCut base first)
    (sampledCut base second - sampledCut base first) glue run run
    (windows first) (windows second) (hconfined first) hright ?_
  rw [hcut]
  exact hsignature

end Alphabet

end ThreeD
end Negative
end Tile
