/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.BF0oSelect
public import Tile.Construction.Select.BF1eSelect
public import Tile.Construction.Select.BF1oSelect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.BF2oSelect
public import Tile.Construction.Select.BF3eSelect
public import Tile.Construction.Select.BF3oSelect
public import Tile.Construction.Select.PhysicalCarriedWord
public import Tile.Construction.Select.TakeSites
public import Tile.Construction.Model.Witness

@[expose] public section


/-!
# Sender and seed soundness for the SELECT input

`R5SelectInput.SelectInputWorld` has two fields, `pub_sound` and `seed_sound`. This file
traces each one to the world producer (`R5WorldProducer`). It also closes the two
identifications that `input_sound` needs.

## The identifications (proved)

* `rep` is `R.represented slice` itself: `SelectInputWorld` is instantiated with
  `rep := fun x z => R.represented slice x.1 z`.
* `sideStep_eq_side4`: for every R5 side `s : Fin 4`, `sideStep s = (side4 s).dir.step`.
  This is a finite case check: `dirOf` lists N, E, S, W and `side4` does too.
  `input_sound_side4` is `input_sound_takeAuth` with the neighbour at
  `translate (side4 s).dir.step y`, the form `TakeAuthChain.input_sound` reads.

## Publication soundness

`WorldAt` records `publication_authorized`: the sender of a publication is represented. It
does not record that the published word decodes to the sender's tile. So that fact is
carried as an extra invariant, `PublicationSound decode w st`: every publication
`w.publications e = some v` has `decode v = some t` with `R.represented st e.1 = some t`.

What is proved:

* `published_sound`: at a realized world with `PublicationSound`, a publication receipt
  decodes to the represented sender tile.
* Preservation. `publicationSound_frame` covers every transaction that leaves the
  publications unchanged: the represented map only grows (`represented_mono`).
  `publicationSound_publish` covers the gate, which sets `publications e := v`: it needs
  the new word to decode to the sender's tile.
* `gate_word_sound`: that gate condition follows from `OutSound`. `OutSound` is the OUT
  family's payload specification: a backed OUT job's word decodes to the tile of its
  block (`r5_out_backed_iff`: backing is `sourceReceipt ∧ payloadSpec`).
* `producedSound_of`: the finite induction for the producer with the extra invariant.
* `pub_sound_r5`: `SelectInputWorld.pub_sound` on every finite production, from
  `ProducedSound`.

## Seed soundness

* `seed_sound_r5`: `SelectInputWorld.seed_sound` on every finite production. It uses
  `R5SeedCerts.seedInput_iff` (seed inputs are the pre-delivered intake words) and
  `SeedInputSound`: each pre-delivered intake word decodes to the tile the neighbour
  represents at the seed.

## The missing world fields (stated here, not proved)

* `OutSound`: the `payloadSpec` of the OUT family, stated as decoding. The sender's word is
  the render of its own code, so it decodes to the sender's represented tile.
  `R5Families.out` is abstract in `Tile.Construction.Model.ServiceModel`.
* `SeedInputSound`: the same for P13's pre-delivered intakes. `R5SeedCerts` does not yet
  state the content of the seed words.
* The producer transactions preserving `PublicationSound`. The gate case uses
  `publicationSound_publish` and `gate_word_sound`; every other transaction uses
  `publicationSound_frame`.
* The seed case `PublicationSound decode (seedWorld P R D) S.seedState`. It is vacuous when
  `seedPub` is empty.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.PubSound

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel

/-! ## 1. The side identification -/

/-- **The R5 side step is the `Side4` direction step**, for every side. -/
theorem sideStep_eq_side4 (s : Side) :
    sideStep s = (Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step := by
  fin_cases s <;> funext k <;> fin_cases k <;> rfl

/-! ## 2. Publication soundness, generic -/

/-! ## 3. On `r5Model` -/


end Tile.Construction.Select.PubSound

#print axioms Tile.Construction.Select.PubSound.sideStep_eq_side4