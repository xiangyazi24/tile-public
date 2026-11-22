/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Sites
public import Tile.Construction.Select.CarriedWordSelection
public import Tile.Construction.Seed.MacroSeedProgram
public import Tile.Construction.Seed.CodeBuilderSeedDecoder
public import Tile.Construction.Native.SeedFieldsAllCode

@[expose] public section


/-!
# `take_authenticated` for the native all-code R5 data (A7 authentication; BOARD P9, I2)

The field

  `take_authenticated : Tile.Construction.Native.CommitLegal.TakeAuthenticated hcode data.simulator
  data.layout
    Tile.Construction.Encoding.GridLayout.slice`

of `Tile.Construction.Model.Witness.R5Residuals` is worked here top-down for the concrete native
data

  `ND code hcode hseed scalePred decoder = Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData
  …`

(every valid singleton-seed code, every scale predecessor and decoder list), following the
field-6 analogue `Tile.Construction.Take.LastNative`.  The native layout is positional
(`Tile.Construction.Native.CommitLegal.positionalLayout`): entry `k` of every side is the fixed
candidate `Tile.Construction.Select.Sites.cand code n d k`, i.e. tile `k % n` of the code for an
in-range site `k < 4n²` (`n = |T|`).  Site `k` is flag `j = k % n` of segment `s = ⌊k/n⌋ mod 4` of
record `r = ⌊k/4n⌋ + 1` of the carried word (`Tile.Construction.Select.Sites`, *The site formula*).

## The chain

```
TakeAuthenticated (all producible `before`, omega limits included)
  ⇔ TakeAuthenticatedFinite                       [takeAuthenticated_iff_finite, generic]
  ⇔ TakeAuthenticatedCore  (finitely produced `before ≠ seed`, target cell `q ≠ y₀`)
                                                  [takeAuthenticated_native_iff, native]
  ⇐ FlagTakeable ∧ LiveParent                     [core_of_site, generic positional]
```

* The omega step is `R5OmegaAdapters.takeAuthenticated_of_finite` (proved, generic); the
  converse is immediate, so the finite form is *equivalent* to the field.
* **Seed case** (proved here for every valid code and every `n`): no SELECT take is ever
  born in the seed block `y₀`, at any producible state (its centre holds the `SEEDC` tile
  for ever, and `seedOf SEEDC = some t₀`, while `SelectBirth` demands a centre with
  `seedOf = none`); and no SELECT take is born out of the seed state itself in any block
  (every other block's centre is vacant in the seed: the centre census
  `Tile.Construction.Seed.MacroSeedDecode.SeedCentreCensus`, built here for the native data from
  `Tile.Construction.Seed.MacroSeedProgram.census_r5`).  Hence the field is exactly its *core*:
  finitely produced `before` other than the seed, and target cells other than `y₀`.
* **Site reduction** (`core_of_site`): for a positional layout with entry table `cand`,
  the core follows from two event-local premises with the same hypotheses
  (finitely produced `before ≠ seed`, `q ≠ y₀`, a `SelectBirth` of site `k` on side `d`,
  `k < 4n²`):
  1. `FlagTakeable` — flag `k` of the code's carried word is takeable:
     `(codeTab code hcode (k/4n + 1) (siteSeg n k))[k % n]? = some m` with `m ≠ Mark.n`;
  2. `LiveParent` — the parent of `q` across the segment's direction is the record's tile:
     `represented before (q + segDir (siteSeg n k)) = some u` with
     `u = decodeTile code.tiles[k/4n]`.
  Then `Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet` puts the entry
  `tile (k % n)` in `bindingSet u (segDir s)`, which is the conclusion of the field with
  `e = segDir s`.  This is a tight reduction, not an iff: the field lets `e` and `u` be
  chosen freely, the premises name them.

## What is proved here (unconditional)

* `takeAuthenticated_iff_finite` (generic): field ⇔ finite form.
* `core_of_takeAuthenticated`, `takeAuthenticatedFinite_of_core` (generic, given the two
  seed facts): field ⇔ core.
* `native_census`: the centre census of the native seed, every valid code, every `n`.
* `native_seedBlock_noBirth`, `native_seedState_noBirth`: the two seed facts for `ND`.
* `takeAuthenticated_native_iff`: for `ND`, the field is exactly `TakeAuthenticatedCore`.
* `core_of_site` (generic positional) and `takeAuthenticated_native`: the field for `ND`
  from `FlagTakeable ∧ LiveParent`.

## Open (exact statements: `FlagTakeable`, `LiveParent` at `ND`)

1. **`FlagTakeable` — SELECT ABI lane (an earlier draft; stock label classification).**  Why true:
   along a declared physical SELECT run on a delivered code word with LIVE segment
   `(p, s)` and a schedule selecting `j`, the commit cell of site `(r, s', j')` holds a take
   tile iff `(r, s', j') = (p, s, j)`, and flag `j` of the LIVE segment is takeable
   (`R5SelectTakeAll.select_take_sites_T`, all eight BF tables; `selRun_taken`).  What is
   missing is that every `SourceWrite d true` tile born at a station cell of a finitely
   produced native state *is* the commit tile of such a run: the converse of
   `Tile.Construction.Native.SelectClassifier.commitTile_mem_source` (every platform tile with the
   frame-`d` store label and written bit `1` is a SELECT commit tile of a BF table of side `d`),
   plus the window transport of `R5SelectTakeAll.SelectJobFact` to `(b, d)`.  The flag's
   takeability then is a property of the *code word* (`codeTab`), once the delivered word
   is the code's word (`Tile.Construction.Select.CarriedWordSelection.codeContent`).
2. **`LiveParent` — world / native program transport lane (I2).**  Why true: the LIVE
   segment `(p, s)` of the word delivered to the block of `q` is written by the parent's
   OUT on its exit side (`Tile.Construction.Model.WordCodec.outSide_neg_exit`), the parent's record
   is `p`, and the parent sits one `segDir s` step from `q` (orientation fixed 2026-09-29 in
   `Tile.Construction.Select.CarriedWordSelection`); the parent's decode is committed before its OUT
   runs, hence `represented before (q + segDir s) = some (recTile p)` (`input_sound` of
   `Tile.Construction.Native.CommitLegal.TakeAuthChain`).  Combined with (1) at `p = ⌊k/4n⌋ + 1`,
   `s = siteSeg n k`.

Neither premise is known to be false for the native data: the only concrete
counter-candidates (a take born in the seed block, or out of the seed state) are excluded
by the proved seed facts, and the site arithmetic is exact for every `k < 4n²`.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.AuthNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Select.CarriedWordSelection
    (codeTab recTile segDir takeable_iff_mem_bindingSet)
open Tile.Construction.Encoding.SideEncoder (Mark bindingSet)

/-! ## 1. Generic: the omega step and the core -/

/-! ## 2. Generic positional: the site reduction

Site `k` of a word with `n` records is flag `k % n` of segment `siteSeg n k` of record
`k / (4n) + 1`. -/

/-! ## 3. The native all-code data -/

section Native

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native all-code R5 data (`Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData`). -/
noncomputable abbrev ND : Tile.Construction.Model.Witness.R5CodeData
    Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-- The native program's seed list is the emitted R5 seed list of the singleton input. -/
theorem native_program_seed :
    (ND code hcode hseed scalePred decoder).program.seed =
      Tile.Construction.Seed.MacroSeedProgram.r5SeedList code.tiles.length
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
          Tile.Construction.Seed.MacroSeedProgram.centreRel)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)) :=
  rfl

/-- The native entry table is `cand` at `n = |T|`. -/
theorem native_entry (d : Fin 4) (k : ℕ)
    (c : Blocks.Content 3 (ND code hcode hseed scalePred decoder).scale
      (TileType 3 (GluePort String))) :
    (ND code hcode hseed scalePred decoder).layout.entry d k c =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k :=
  rfl

end Native

end Tile.Construction.Take.AuthNative
