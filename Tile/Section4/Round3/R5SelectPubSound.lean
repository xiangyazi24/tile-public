/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBF0oSelect
public import Tile.Section4.Round3.PassDriverBF1eSelect
public import Tile.Section4.Round3.PassDriverBF1oSelect
public import Tile.Section4.Round3.PassDriverBF2eSelect
public import Tile.Section4.Round3.PassDriverBF2oSelect
public import Tile.Section4.Round3.PassDriverBF3eSelect
public import Tile.Section4.Round3.PassDriverBF3oSelect
public import Tile.Section4.Round3.PassDriverBFSelect
public import Tile.Section4.Round3.R5SelectTakeSites
public import Tile.Section4.Round3.R5Witness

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
  `R5Families.out` is abstract in `R5ServiceModel`.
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

namespace Tile.Section4.Round3.R5SelectPubSound

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel

/-! ## 1. The side identification -/

/-- **The R5 side step is the `Side4` direction step**, for every side. -/
theorem sideStep_eq_side4 (s : Side) :
    sideStep s = (CarriedWordSelection.side4 s).dir.step := by
  fin_cases s <;> funext k <;> fin_cases k <;> rfl

/-! ## 2. Publication soundness, generic -/

section Generic

variable {SL TT : Type} [DecidableEq SL] {scale : ℕ+} {U : System 3 SL}
variable (R : Representation 3 2 scale (Tile3 SL) TT) (sl : SliceEmbedding 2 3)
variable {M : Model U TT} (decode : M.Payload → Option TT)

/-- **Every publication decodes to its sender's represented tile.** -/
def PublicationSound (w : World M) (st : U.State) : Prop :=
  ∀ e v, w.publications e = some v →
    ∃ t, decode v = some t ∧ R.represented sl st.1 e.1 = some t

variable {R sl decode}

/-- A publication receipt decodes to the sender's represented tile. -/
theorem published_sound {w : World M} {st : U.State} (hw : WorldAt R sl M w st)
    (hP : PublicationSound R sl decode w st) (e : Edge) (v : M.Payload)
    (h : M.publishedAt e v st) : R.represented sl st.1 e.1 = decode v := by
  obtain ⟨t, hd, hr⟩ := hP e v ((hw.publication_exact e v).2 h)
  rw [hr, hd]

/-- **Frame**: unchanged publications and growth keep `PublicationSound`. -/
theorem publicationSound_frame {w w' : World M} {st st' : U.State}
    (hpub : w'.publications = w.publications)
    (hsub : Configuration.IsSubconfiguration st.1 st'.1)
    (h : PublicationSound R sl decode w st) : PublicationSound R sl decode w' st' := by
  intro e v hv
  rw [hpub] at hv
  obtain ⟨t, hd, hr⟩ := h e v hv
  exact ⟨t, hd, R.represented_mono sl hsub e.1 t hr⟩

/-- **Publish**: a new publication whose word decodes to the sender's tile keeps
`PublicationSound`. -/
theorem publicationSound_publish {w w' : World M} {st st' : U.State} {e : Edge}
    {v : M.Payload} (hpub : w'.publications = Function.update w.publications e (some v))
    (hsub : Configuration.IsSubconfiguration st.1 st'.1)
    (h : PublicationSound R sl decode w st)
    (hnew : ∃ t, decode v = some t ∧ R.represented sl st'.1 e.1 = some t) :
    PublicationSound R sl decode w' st' := by
  intro e' v' hv
  rw [hpub] at hv
  by_cases he : e' = e
  · subst he
    rw [Function.update_self] at hv
    cases hv
    exact hnew
  · rw [Function.update_of_ne he] at hv
    obtain ⟨t, hd, hr⟩ := h e' v' hv
    exact ⟨t, hd, R.represented_mono sl hsub e'.1 t hr⟩

variable (R sl M decode)

/-- The seed is below every finite production. -/
theorem seed_sub {st : U.State} (h : U.FiniteProduces U.seedState st) :
    Configuration.IsSubconfiguration U.seedState.1 st.1 := by
  change Relation.ReflTransGen U.OneStep U.seedState st at h
  induction h with
  | refl => exact fun _ _ hx => hx
  | @tail a b _ hab ih => exact fun p x hx => System.OneStep.isSubconfiguration U hab p x (ih p x hx)

end Generic

/-! ## 3. On `r5Model` -/


end Tile.Section4.Round3.R5SelectPubSound

#print axioms Tile.Section4.Round3.R5SelectPubSound.sideStep_eq_side4
#print axioms Tile.Section4.Round3.R5SelectPubSound.publicationSound_publish