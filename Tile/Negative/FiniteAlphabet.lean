/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.FlatMovie

@[expose] public section


/-!
# A finite signature alphabet from the finite tile set

The window-movie counting argument of Meunier et al., Section 3.4 needs the
alphabet of flat bond-movie signatures to be finite, so that sampling one more
cut than there are signatures forces a repetition.  The obvious way to obtain
that finiteness — assuming the ambient glue-label type is finite — is *not
available*: the source assumes a finite tile set, and for a negative theorem an
extra finiteness hypothesis on the label type is a proper weakening, since it
would leave simulators over an infinite label type unrefuted.

This module supplies the finiteness the argument actually needs, from the
finiteness the model actually has.

**Why a finite `tileSet` suffices although `Label` may be infinite.**  A tile
system carries `tileSet : Finset (TileType d (GluePort Label))`, and every
assembly reachable in it satisfies `UsesOnly tileSet` — each placed tile is a
member of that finite inventory.  A tile has one glue per oriented face and
there are finitely many oriented faces, so the labels that can *ever* appear on
a placed tile form the finite set `systemGlues S`, computed from `S` alone.  A
bond-movie event does not invent a label: the `EventuallyBonded` filter keeps an
event only when the glue is actually matched by a tile present in the final
assembly, so every recorded label is read off a placed tile and hence lies in
`systemGlues S`.  Consequently every signature that the counting argument can
ever encounter lies in the explicit `Finset` of codes `flatCodeFinset`, whose
cardinality is `(slots * (systemGlues S).card + 1) ^ slots`.  Pigeonholing over
that `Finset` needs no instance on `Label` whatsoever.

Note that `systemGlues S` is defined from the system, not from a run: the arm
length has to be chosen *before* the run exists, so the bound must not mention
one.
-/

namespace Tile
namespace Negative

open ATAM

/-! ## The pigeonhole over a `Finset` alphabet -/

/-- `repeated_code` without `[Fintype Code]`: any `alphabet.card + 1` samples
that all land in `alphabet` contain two with equal codes. -/
theorem repeated_code_finset {Code : Type*}
    (alphabet : Finset Code)
    (signature : Fin (alphabet.card + 1) → Code)
    (hmaps : ∀ index, signature index ∈ alphabet) :
    ∃ first second,
      first ≠ second ∧ signature first = signature second := by
  have hcard : alphabet.card <
      (Finset.univ : Finset (Fin (alphabet.card + 1))).card := by simp
  obtain ⟨first, -, second, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun index _ => hmaps index)
  exact ⟨first, second, hne, heq⟩

/-- `repeated_every_third` without `[Fintype Code]`.  The conclusion is exactly
that of the `Fintype` version, with the index type
`Fin (Fintype.card Code + 1)` replaced by `Fin (alphabet.card + 1)`: the
repeated pair is oriented, its cuts are separated by at least three
macroblocks, and the displacement stays in the sampled residue class. -/
theorem repeated_every_third_finset {Code : Type*}
    (alphabet : Finset Code)
    (signature : Fin (alphabet.card + 1) → Code)
    (hmaps : ∀ index, signature index ∈ alphabet) (base : ℤ) :
    ∃ first second : Fin (alphabet.card + 1),
      first < second ∧ signature first = signature second ∧
        3 ≤ (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) ∧
          (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) =
            3 * ((second : ℕ) - (first : ℕ)) := by
  rcases repeated_code_finset alphabet signature hmaps with
    ⟨first, second, hne, heq⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨first, second, hlt, heq, ?_, ?_⟩ <;> omega
  · refine ⟨second, first, hgt, heq.symm, ?_, ?_⟩ <;> omega

/-! ## The glue palette of a tile system -/

section Palette

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The finite set of glue labels occurring on some oriented face of some tile
of the system's inventory.  Derived from `S` alone — in particular it does not
mention any run, which matters because the selection bound is consumed
*before* the run exists. -/
def systemGlues (S : System d Label) : Finset Label :=
  S.tileSet.biUnion fun tile =>
    (Finset.univ : Finset (Geometry.Direction d)).biUnion fun direction =>
      (tile direction).toFinset

theorem mem_systemGlues {S : System d Label}
    {tile : TileType d (GluePort Label)} (htile : tile ∈ S.tileSet)
    {direction : Geometry.Direction d} {label : Label}
    (hport : tile direction = some label) :
    label ∈ systemGlues S := by
  refine Finset.mem_biUnion.mpr ⟨tile, htile, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨direction, Finset.mem_univ _, ?_⟩
  simp [hport]

/-- An eventually bonded event reads its glue off a tile actually placed in
`final`; if `final` uses only the inventory, that glue is a system glue. -/
theorem label_mem_systemGlues_of_eventuallyBonded
    {S : System d Label} (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    {event : Movies.Event d Label}
    (hbonded : Movies.EventuallyBonded glue final event) :
    event.label ∈ systemGlues S := by
  obtain ⟨-, hmatch⟩ :=
    (Movies.eventuallyBonded_iff glue final event).mp hbonded
  cases hsource : final event.source with
  | none => rw [hsource] at hmatch; exact hmatch.elim
  | some tile =>
      rw [hsource] at hmatch
      exact mem_systemGlues (huses _ _ hsource) hmatch

/-- **The bridge lemma.**  Every glue label occurring anywhere in the bond
movie of a placement list against a final assembly that uses only `S.tileSet`
lies in the finite palette `systemGlues S`.

No run is needed: the `EventuallyBonded` filter already ties each surviving
event to a tile present in `final`, and `UsesOnly` puts that tile in the
inventory.  At a call site with `final : S.State` the hypothesis is discharged
by `final.2.1`. -/
theorem label_mem_systemGlues_of_mem_eventsOfMovie
    {S : System d Label} (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (window : Geometry.Window d) (placements : List S.Placement)
    {event : Movies.Event d Label}
    (hevent : event ∈
      Movies.eventsOfMovie (Movies.bondMovieOf glue final window placements)) :
    event.label ∈ systemGlues S := by
  rcases List.mem_flatMap.mp hevent with ⟨batch, hbatch, heventBatch⟩
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
    hbatch with ⟨placement, -, hbatchEq⟩
  exact label_mem_systemGlues_of_eventuallyBonded glue huses
    (Movies.event_of_bondBatchOf_eq_some glue final window hbatchEq
      heventBatch).2

end Palette

/-! ## The signature alphabet as an explicit `Finset` -/

section Alphabet

variable {Label : Type*} [DecidableEq Label]

/-- The codes whose every recorded label comes from `palette`.  This replaces
`Fintype.card (FlatMovieSignatureCode scale Label)` by the cardinality of an
explicit `Finset` of codes, so no instance on `Label` is needed. -/
def flatCodeFinset (slots : ℕ) (palette : Finset Label) :
    Finset (PaddedFlatMovieCode slots Label) :=
  Fintype.piFinset fun _ =>
    Finset.insertNone ((Finset.univ : Finset (Fin slots)) ×ˢ palette)

omit [DecidableEq Label] in
theorem mem_flatCodeFinset {slots : ℕ} {palette : Finset Label}
    {code : PaddedFlatMovieCode slots Label} :
    code ∈ flatCodeFinset slots palette ↔
      ∀ index slot label, code index = some (slot, label) →
        label ∈ palette := by
  simp only [flatCodeFinset, Fintype.mem_piFinset, Finset.mem_insertNone,
    Option.mem_def, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun h index slot label hcode => h index (slot, label) hcode,
    fun h index entry hentry => h index entry.1 entry.2 hentry⟩

omit [DecidableEq Label] in
/-- The same closed form as the `Fintype` count, with `Fintype.card Label`
replaced by `palette.card`. -/
theorem card_flatCodeFinset (slots : ℕ) (palette : Finset Label) :
    (flatCodeFinset slots palette).card =
      (slots * palette.card + 1) ^ slots := by
  rw [flatCodeFinset, Fintype.card_piFinset_const]
  simp [Finset.card_insertNone]

/-- The signature of a genuine bond movie against a `UsesOnly` final assembly
lands in the palette alphabet.  This is the `hmaps` hypothesis of
`repeated_every_third_finset`, discharged rather than assumed. -/
theorem flatMovieSignature_mem_flatCodeFinset
    (scale : ℕ+) (cut : ℤ) {S : System 2 Label} (glue : GluePhysics Label)
    {final : RawAssembly 2 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (window : Geometry.Window 2) (placements : List S.Placement) :
    flatMovieSignature scale cut
        (Movies.bondMovieOf glue final window placements) ∈
      flatCodeFinset (Fintype.card (ArmSlot2 scale)) (systemGlues S) := by
  refine mem_flatCodeFinset.mpr ?_
  intro index slot label hcode
  have hmem := List.mem_of_getElem? hcode
  rcases List.mem_map.mp hmem with ⟨event, hevent, hcodeEq⟩
  have hlabel : event.label = label := congrArg Prod.snd hcodeEq
  rw [← hlabel]
  exact label_mem_systemGlues_of_mem_eventsOfMovie glue huses window placements
    hevent

/-- The number of sampled cuts the counting argument must exceed, computed from
the system's own finite inventory.  This is the `Fintype`-free replacement for
`Fintype.card (FlatMovieSignatureCode scale Label)`. -/
def signatureBoundOf (scale : ℕ+) (S : System 2 Label) : ℕ :=
  (flatCodeFinset (Fintype.card (ArmSlot2 scale)) (systemGlues S)).card

theorem signatureBoundOf_eq (scale : ℕ+) (S : System 2 Label) :
    signatureBoundOf scale S =
      (Fintype.card (ArmSlot2 scale) * (systemGlues S).card + 1) ^
        Fintype.card (ArmSlot2 scale) :=
  card_flatCodeFinset _ _

/-- The selection step, with no finiteness assumption on `Label`: among
`signatureBoundOf scale S + 1` cuts sampled every third macroblock, two carry
the same flat bond-movie signature, and their displacement is at least three
macroblocks and stays in the sampled residue class.

The `UsesOnly` hypothesis is free at any legal state, so this needs no
hypothesis that the `Fintype` version did not need. -/
theorem exists_repeated_flatMovieSignature
    (scale : ℕ+) (base : ℤ) {S : System 2 Label} (glue : GluePhysics Label)
    {final : RawAssembly 2 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (placements : List S.Placement)
    (windows : Fin (signatureBoundOf scale S + 1) → Geometry.Window 2) :
    ∃ first second : Fin (signatureBoundOf scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature scale (sampledCut base first)
                (Movies.bondMovieOf glue final (windows first) placements) =
              flatMovieSignature scale (sampledCut base second)
                (Movies.bondMovieOf glue final (windows second) placements) := by
  obtain ⟨first, second, hlt, hequal, hgap, hdelta⟩ :=
    repeated_every_third_finset
      (flatCodeFinset (Fintype.card (ArmSlot2 scale)) (systemGlues S))
      (fun index => flatMovieSignature scale (sampledCut base index)
        (Movies.bondMovieOf glue final (windows index) placements))
      (fun index => flatMovieSignature_mem_flatCodeFinset scale _ glue huses
        (windows index) placements)
      base
  exact ⟨first, second, hlt, by simpa [sampledCut] using hgap,
    by simpa [sampledCut] using hdelta, hequal⟩

end Alphabet

end Negative
end Tile
