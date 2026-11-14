/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Replay
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.Transitivity
public import Tile.ATAM.TerminalExtension

@[expose] public section


/-!
# The shared-center competition kernel, parametrically

## The source sentence this module formalizes

Meunier et al. §4.2.3 (paper p. 29, extracted text lines 1351–1356) describes
the probe competition:

> each probe attempts … to place a tile in the center … Exactly one probe
> will win the competition to reach that center location first

**Certified reimplementation, not a transcription**, per the labelling rule of
`UNDERSTANDING.md`. The source supplies neither these statements nor a tile
table, and nothing here is offered as an erratum against the paper: the
sentence is a correct informal summary, and what follows is a decomposition of
it into the quantifiers the aTAM dynamics actually supports.

## The corrected quantifiers

Read literally, "exactly one probe will win" bundles two claims of very
different strength. The aTAM dynamics gives one of them universally and the
other only existentially, and conflating them would be an overclaim:

* **Universal — at most one, in every schedule.** A lattice cell is occupied
  at most once, so any run contains at most one center placement, and once the
  center is filled no tile attaches there in that state or in any
  finite-or-omega extension. Section 2.
* **Conditional — occupancy at a terminal descendant.** If a claimant is
  enabled at the center of `start` and `finish` is a *terminal* state produced
  from `start`, then `finish` has the center occupied: otherwise the original
  claimant would survive by monotonicity and contradict terminality.
  Section 5.
* **Existential — a schedule realizing each choice.** Every currently enabled
  claimant has a one-step placement and a terminal extension that still shows
  exactly that tile at the center. Section 5.

What is deliberately **not** proved, because the model does not support it:
that an arbitrary run eventually places a center tile. A finite run may stop
before the competition resolves, and an omega run may starve an enabled event
forever. No fairness hypothesis appears anywhere in this file, and no scheduler
is defined. "Exactly one wins" is therefore delivered as *at most one always*
plus *at least one at any terminal descendant* plus *each choice is
schedulable* — never as inevitability.

## The two birth routes, finite and omega

`CenterComplete` quantifies only over states **finitely** produced from the
start. That is not a weakening, and section 4 is the proof that it is not.

* *Finite route.* A finite production is a `PlacementRun`
  (`PlacementRun.exists_of_finiteProduces`). Applying
  `PlacementRun.exists_first_transition` to the predicate "the center is
  occupied" isolates the boundary step, which is by construction the placement
  that first fills the center; its prefix is a finitely produced state at which
  that exact tile was enabled.
* *Omega route.* Every occupied cell of a pointwise-union result has a finite
  birth event: `OmegaSequence.limitRaw_eq_some_iff` says a tile occurs in the
  limit exactly when it occurs at some finite stage, and
  `Dynamics.OmegaRun.finiteProduces_state` reaches that stage by a finite
  prefix. The finite route then applies there.

Consequently a premise about finite prefixes classifies the center occupant of
finite *and* omega descendants alike. No step assumes the omega result has
finite support, and no step invokes fairness.

## Premise versus conclusion

`CenterComplete` is a **local candidate classifier**: it constrains which tiles
may be *enabled* at the center along finite reachable prefixes. It deliberately
mentions no terminal state, no final occupant and no desired output — those are
the conclusions of sections 4 and 5, and assuming them here would make the
development circular. It is a plain predicate, not a structure field, so no
conclusion is stored as data.

The core is parameterized by an arbitrary `Winner : TileType … → Prop`. No core
proof uses finiteness of the winner family; the `Finset` interface later probe
layouts will want is derived at the end of each section by instantiating
`Winner := (· ∈ winners)`. No ambient `[Fintype Label]`, `[Finite Label]` or
`[Infinite Label]` is assumed anywhere.
-/

namespace Tile
namespace Gadgets
namespace Competition

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. The local completeness premise -/

/-- **The one local premise a probe layout has to discharge.**

`CenterComplete S start center Winner` says: at every state *finitely* produced
from `start`, every tile that can attach at `center` satisfies `Winner`.

It constrains *enabled candidates along reachable prefixes*, never outcomes. It
says nothing about terminal states and nothing about which tile ends up at the
center; those are conclusions, and assuming them here would be circular. -/
def CenterComplete (S : System d Label) (start : S.State)
    (center : Geometry.Position d)
    (Winner : TileType d (GluePort Label) → Prop) : Prop :=
  ∀ before : S.State, S.FiniteProduces start before →
    ∀ tile : TileType d (GluePort Label),
      S.CanAttach before center tile → Winner tile

/-- Weakening the classifier weakens the premise: if every enabled center
candidate satisfies `Winner`, and `Winner` implies `Winner'`, then every
enabled center candidate satisfies `Winner'`. -/
theorem CenterComplete.mono {S : System d Label} {start : S.State}
    {center : Geometry.Position d}
    {Winner Winner' : TileType d (GluePort Label) → Prop}
    (h : CenterComplete S start center Winner)
    (himp : ∀ tile, Winner tile → Winner' tile) :
    CenterComplete S start center Winner' :=
  fun before hprod tile hattach => himp tile (h before hprod tile hattach)

/-- The finite-family reading of the premise, for probe layouts that declare
their winners as an explicit `Finset`. This is an abbreviation over the
predicate core: finiteness is interface convenience and is used by no proof
below. -/
abbrev CenterCompleteOn (S : System d Label) (start : S.State)
    (center : Geometry.Position d)
    (winners : Finset (TileType d (GluePort Label))) : Prop :=
  CenterComplete S start center (fun tile => tile ∈ winners)

/-! ## 2. Irreversible same-cell exclusion, universal over schedules

Nothing in this section postulates a mutex, and nothing uses distinctness of
tile types. The entire content is that `System.CanAttach` demands
`Configuration.Vacant` and that a production never empties a cell — the
exclusion descends to one physical lattice cell. -/

/-- **An occupied cell admits no attachment.** The vacancy clause of
`System.CanAttach`, read contrapositively. -/
theorem not_canAttach_of_occupied (S : System d Label) {st : S.State}
    {p : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (hocc : (st : S.State).1 p = some t) : ¬ S.CanAttach st p u := by
  rintro ⟨-, hvac, -⟩
  unfold Configuration.Vacant at hvac
  rw [hocc] at hvac
  exact absurd hvac (by simp)

/-- **One cell holds one value.** Uniqueness of the occupant of a cell in a
fixed state; the arithmetic behind "exactly one" once occupancy is known. -/
theorem occupant_unique (S : System d Label) {st : S.State}
    {p : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (ht : (st : S.State).1 p = some t) (hu : (st : S.State).1 p = some u) :
    t = u :=
  Option.some.inj (ht.symm.trans hu)

/-- **The winner stays.** A cell occupied in `before` carries the same tile in
every finite-or-omega production from `before`. -/
theorem occupied_of_produces (S : System d Label) {before after : S.State}
    (h : S.Produces before after) {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (hocc : before.1 p = some t) :
    after.1 p = some t :=
  h.isSubconfiguration S p t hocc

/-- **Exclusion is irreversible.** Once a cell is occupied, no tile attaches
there in any produced descendant — finite or omega. -/
theorem not_canAttach_of_produces_occupied (S : System d Label)
    {before after : S.State} (h : S.Produces before after)
    {p : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (hocc : before.1 p = some t) : ¬ S.CanAttach after p u :=
  not_canAttach_of_occupied S (occupied_of_produces S h hocc)

/-- **One step already excludes.** Immediately after a legal placement, nothing
attaches at that cell. -/
theorem not_canAttach_after_attach (S : System d Label) {st : S.State}
    {p : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (h : S.CanAttach st p t) :
    ¬ S.CanAttach (S.attachState st p t h) p u := by
  refine not_canAttach_of_occupied S (t := t) ?_
  rw [S.attachState_val]
  exact Configuration.place_same _ _ _

/-! ### At most one center placement, in every run -/

/-- Two entries of one genuine `PlacementRun` at the same cell are the same
entry. This is single-cell occupancy via `PlacementRun.positions_nodup`, not an
assumption that the tiles differ. -/
theorem placement_eq_of_position_eq (S : System d Label)
    {before finish : S.State} {ps : List S.Placement}
    (run : S.PlacementRun before ps finish)
    {a b : S.Placement} (ha : a ∈ ps) (hb : b ∈ ps)
    (h : a.position = b.position) : a = b :=
  List.inj_on_of_nodup_map (run.positions_nodup S) ha hb h

/-- **At most one center placement in every run.** Universal over schedules:
any two recorded placements at the center are literally the same placement. -/
theorem at_most_one_center_placement (S : System d Label)
    {before finish : S.State} {ps : List S.Placement}
    (run : S.PlacementRun before ps finish)
    {center : Geometry.Position d} {a b : S.Placement}
    (ha : a ∈ ps) (hb : b ∈ ps)
    (hac : a.position = center) (hbc : b.position = center) : a = b :=
  placement_eq_of_position_eq S run ha hb (hac.trans hbc.symm)

/-- **Conditional at-most-one, read as a choice index.** *If* two center
placements by an injective family of entrant tiles are both recorded in one
run, their choice indices coincide.

This is the at-most-one half only. It does **not** assert that some probe wins
— that a competition resolves at all is the conditional and existential content
of section 5. The injectivity is used solely to read the index back off the
tile; the uniqueness itself comes from the single cell. -/
theorem choice_eq_of_center_placements (S : System d Label)
    {before finish : S.State} {ps : List S.Placement}
    (run : S.PlacementRun before ps finish)
    {center : Geometry.Position d} {Choice : Type*}
    {entrant : Choice → TileType d (GluePort Label)}
    (hinj : Function.Injective entrant) {c c' : Choice}
    (hc : (⟨center, entrant c⟩ : S.Placement) ∈ ps)
    (hc' : (⟨center, entrant c'⟩ : S.Placement) ∈ ps) : c = c' := by
  have heq :
      (⟨center, entrant c⟩ : S.Placement) = ⟨center, entrant c'⟩ :=
    placement_eq_of_position_eq S run hc hc' rfl
  exact hinj (congrArg System.Placement.tile heq)

/-! ## 3. Two claimants at distinct cells

The sharp companion of section 2. Note what is and is not claimed: this says
that two candidates *simultaneously enabled* at *distinct* cells admit a
two-step run placing both. It is not a claim that sharing a cell is the only
conceivable exclusion mechanism in general — only that these two placements do
not exclude each other. -/

/-- **Two placements at distinct cells are compatible.** If `t` at `p` and `u`
at `q` are both legal in one state and `p ≠ q`, then `u` at `q` is still legal
after `t` is placed: the supporting bond of `u` survives the extension and `q`
is still vacant. -/
theorem canAttach_attach_of_ne {S : System d Label} {st : S.State}
    {p q : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (hp : S.CanAttach st p t) (hq : S.CanAttach st q u) (hne : q ≠ p) :
    S.CanAttach (S.attachState st p t hp) q u := by
  refine ⟨hq.1, ?_⟩
  refine hq.2.mono ?_ ?_
  · rw [S.attachState_val]
    exact Configuration.isSubconfiguration_place hp.2.1
  · rw [S.attachState_val]
    change (st.1.place p t) q = none
    rw [Configuration.place_of_ne _ t hne]
    exact hq.2.1

/-- **The split-center counter-run, parametrically.** Two claimants
simultaneously enabled at *different* cells are both placed by one genuine
two-step `PlacementRun`, and both are present at its end.

This is the parametric negative control: a layout whose two claimants sit at
distinct cells does not implement mutual exclusion between them, however their
abstract claims are labelled. -/
theorem exists_two_step_run_of_distinct (S : System d Label) {st : S.State}
    {p q : Geometry.Position d} {t u : TileType d (GluePort Label)}
    (hp : S.CanAttach st p t) (hq : S.CanAttach st q u) (hne : q ≠ p) :
    ∃ finish : S.State,
      S.PlacementRun st [⟨p, t⟩, ⟨q, u⟩] finish ∧
        finish.1 p = some t ∧ finish.1 q = some u := by
  have hq2 : S.CanAttach (S.attachState st p t hp) q u :=
    canAttach_attach_of_ne hp hq hne
  refine ⟨S.attachState (S.attachState st p t hp) q u hq2, ?_, ?_, ?_⟩
  · exact System.PlacementRun.cons hp
      (System.PlacementRun.cons hq2 (System.PlacementRun.nil _))
  · rw [S.attachState_val, Configuration.place_of_ne _ u (Ne.symm hne),
      S.attachState_val]
    exact Configuration.place_same _ _ _
  · rw [S.attachState_val]
    exact Configuration.place_same _ _ _

/-! ## 4. Finite birth inside broad production

The bridge that makes a finite-prefix premise govern omega results. -/

/-- **Finite birth, finite route.** If the center is vacant at `start` and
occupied at a finitely produced `finish`, then some finitely produced state had
that exact tile enabled at the center.

The witness is extracted with `PlacementRun.exists_first_transition` applied to
the predicate "the center is occupied": its boundary step is, by construction,
the placement that first fills the center, and its prefix is the state we
want. -/
theorem exists_canAttach_of_finiteProduces_center (S : System d Label)
    {start finish : S.State} (h : S.FiniteProduces start finish)
    {center : Geometry.Position d} (hvac : start.1 center = none)
    {tile : TileType d (GluePort Label)} (hfin : finish.1 center = some tile) :
    ∃ before : S.State, S.FiniteProduces start before ∧
      S.CanAttach before center tile := by
  classical
  obtain ⟨ps, run⟩ := System.PlacementRun.exists_of_finiteProduces S h
  have hstart : ¬ (fun st : S.State => st.1 center ≠ none) start := by
    simp [hvac]
  have hfinish : (fun st : S.State => st.1 center ≠ none) finish := by
    simp [hfin]
  obtain ⟨leading, placement, trailing, before, enabled, -, hlead, hbefore,
    hafter, htrail⟩ :=
    run.exists_first_transition S (fun st => st.1 center ≠ none) hstart hfinish
  have hbeforeVac : before.1 center = none := by
    by_contra hc
    exact hbefore hc
  have hpos : placement.position = center := by
    by_contra hne
    apply hafter
    rw [S.attachState_val, Configuration.place_of_ne _ placement.tile
      (fun hcp => hne hcp.symm)]
    exact hbeforeVac
  have hmid : (S.attachState before placement.position placement.tile
      enabled).1 center = some placement.tile := by
    rw [S.attachState_val, hpos]
    exact Configuration.place_same _ _ _
  have hfinal : finish.1 center = some placement.tile :=
    (htrail.isSubconfiguration S) center placement.tile hmid
  have htile : placement.tile = tile := by
    rw [hfinal] at hfin
    exact Option.some.inj hfin
  refine ⟨before, hlead.toFiniteProduces S, ?_⟩
  rw [← hpos, ← htile]
  exact enabled

/-- **Finite birth, broad route.** The same conclusion for finite-or-omega
production. In the omega branch the occupant of the limit is already present at
some finite stage (`limitRaw_eq_some_iff` — finite birth, *not* a fairness
assertion), that stage is reached by a finite prefix
(`OmegaRun.finiteProduces_state`), and the finite route applies there. Nothing
assumes the omega result has finite support. -/
theorem exists_canAttach_of_produces_center (S : System d Label)
    {start finish : S.State} (h : S.Produces start finish)
    {center : Geometry.Position d} (hvac : start.1 center = none)
    {tile : TileType d (GluePort Label)} (hfin : finish.1 center = some tile) :
    ∃ before : S.State, S.FiniteProduces start before ∧
      S.CanAttach before center tile := by
  rcases h with hfinite | homega
  · exact exists_canAttach_of_finiteProduces_center S hfinite hvac hfin
  · obtain ⟨run, hresult⟩ := homega
    subst hresult
    rw [System.OmegaSequence.limitState_val] at hfin
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff S center tile).mp hfin
    exact exists_canAttach_of_finiteProduces_center S
      (run.finiteProduces_state n) hvac hn

/-- **The finite-prefix premise classifies every center occupant of every broad
descendant.** This is the payoff of section 4: a premise quantified over finite
*prefixes* governs finite *and* omega results. -/
theorem center_occupant_winner (S : System d Label)
    {start finish : S.State} {center : Geometry.Position d}
    {Winner : TileType d (GluePort Label) → Prop}
    (hcomplete : CenterComplete S start center Winner)
    (hvac : start.1 center = none) (h : S.Produces start finish)
    {tile : TileType d (GluePort Label)} (hfin : finish.1 center = some tile) :
    Winner tile := by
  obtain ⟨before, hprod, hattach⟩ :=
    exists_canAttach_of_produces_center S h hvac hfin
  exact hcomplete before hprod tile hattach

/-- The finite-family reading of the previous theorem. -/
theorem center_occupant_mem_winners (S : System d Label)
    {start finish : S.State} {center : Geometry.Position d}
    {winners : Finset (TileType d (GluePort Label))}
    (hcomplete : CenterCompleteOn S start center winners)
    (hvac : start.1 center = none) (h : S.Produces start finish)
    {tile : TileType d (GluePort Label)} (hfin : finish.1 center = some tile) :
    tile ∈ winners :=
  center_occupant_winner S hcomplete hvac h hfin

/-! ## 5. The liveness statements, separately

Read the quantifiers: the first is conditional on being handed a terminal
descendant, the rest *construct* one. None says an arbitrary run reaches the
center. -/

/-- **Terminal descendants have an occupied center.** Conditional, but
universal in the descendant: *if* some tile is enabled at the center of
`start`, then every terminal state produced from `start` has the center
occupied. Were it still vacant, `CanAttach.mono` would carry the original
claimant forward and contradict terminality. -/
theorem center_occupied_of_terminal (S : System d Label)
    {start finish : S.State} {center : Geometry.Position d}
    {t0 : TileType d (GluePort Label)} (hclaim : S.CanAttach start center t0)
    (hprod : S.Produces start finish) (hterm : S.Terminal finish) :
    ∃ tile : TileType d (GluePort Label), finish.1 center = some tile := by
  classical
  by_cases hocc : ∃ tile, finish.1 center = some tile
  · exact hocc
  · exfalso
    have hvac : Configuration.Vacant finish.1 center := by
      cases hf : finish.1 center with
      | none => exact hf
      | some t => exact absurd ⟨t, hf⟩ hocc
    exact (S.terminal_iff_no_canAttach finish).mp hterm center t0
      (System.CanAttach.mono S hclaim (hprod.isSubconfiguration S) hvac)

/-- **The one-step realization of a choice.** Every currently enabled center
claimant can simply be placed: the resulting state is produced from `start` and
has exactly that tile at the center. Exposed publicly because it is the
finite winning step the source sentence refers to, independently of any
terminal extension. -/
theorem center_one_step_realization (S : System d Label) {start : S.State}
    {center : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hclaim : S.CanAttach start center tile) :
    S.Produces start (S.attachState start center tile hclaim) ∧
      (S.attachState start center tile hclaim).1 center = some tile := by
  refine ⟨?_, ?_⟩
  · have hstepF :
        S.FiniteProduces start (S.attachState start center tile hclaim) :=
      Relation.ReflTransGen.single
        (S.canAttach_oneStep start center tile hclaim)
    exact hstepF.toProduces S
  · rw [S.attachState_val]
    exact Configuration.place_same _ _ _

/-- **A terminal winner exists, at the physical tile level.** The terminal
descendant is *constructed* by the library's `exists_terminalExtension`, never
assumed; the center occupant is produced by `center_occupied_of_terminal`; and
it is classified by the finite-prefix premise through section 4. The final
conjunct is one-cell value uniqueness, so the statement really does deliver
*one* winner and names the physical tile at the center.

Non-emptiness of the competition comes from an actual `CanAttach` witness, so
the statement cannot be satisfied by an uninhabited declaration. Vacancy of the
center is *not* a separate hypothesis: it is the vacancy clause of that same
witness. -/
theorem exists_terminal_center_winner (S : System d Label) {start : S.State}
    {center : Geometry.Position d}
    {Winner : TileType d (GluePort Label) → Prop}
    (hcomplete : CenterComplete S start center Winner)
    {t0 : TileType d (GluePort Label)} (hclaim : S.CanAttach start center t0) :
    ∃ finish : S.State, S.Produces start finish ∧ S.Terminal finish ∧
      ∃ tile : TileType d (GluePort Label),
        finish.1 center = some tile ∧ Winner tile ∧
          ∀ u : TileType d (GluePort Label),
            finish.1 center = some u → u = tile := by
  have hvac : start.1 center = none := hclaim.2.1
  obtain ⟨finish, hprod, hterm⟩ := S.exists_terminalExtension start
  obtain ⟨tile, hfin⟩ := center_occupied_of_terminal S hclaim hprod hterm
  exact ⟨finish, hprod, hterm, tile, hfin,
    center_occupant_winner S hcomplete hvac hprod hfin,
    fun u hu => occupant_unique S hu hfin⟩

/-- The finite-family reading of the constructed terminal winner. -/
theorem exists_terminal_center_winner_mem (S : System d Label)
    {start : S.State} {center : Geometry.Position d}
    {winners : Finset (TileType d (GluePort Label))}
    (hcomplete : CenterCompleteOn S start center winners)
    {t0 : TileType d (GluePort Label)} (hclaim : S.CanAttach start center t0) :
    ∃ finish : S.State, S.Produces start finish ∧ S.Terminal finish ∧
      ∃ tile : TileType d (GluePort Label),
        finish.1 center = some tile ∧ tile ∈ winners ∧
          ∀ u : TileType d (GluePort Label),
            finish.1 center = some u → u = tile :=
  exists_terminal_center_winner S hcomplete hclaim

/-- **Per-choice realizability.** For *every* tile currently enabled at the
center there is a schedule making it the winner: place it, take any terminal
extension, and irreversibility keeps it there.

This is existential scheduling. It does **not** say the choice is inevitable,
and it does not say every run realizes some choice. -/
theorem exists_terminal_with_chosen_center (S : System d Label)
    {start : S.State} {center : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hclaim : S.CanAttach start center tile) :
    ∃ finish : S.State, S.Produces start finish ∧ S.Terminal finish ∧
      finish.1 center = some tile := by
  obtain ⟨hstep, hmidOcc⟩ := center_one_step_realization S hclaim
  obtain ⟨finish, hprod, hterm⟩ :=
    S.exists_terminalExtension (S.attachState start center tile hclaim)
  exact ⟨finish, System.Produces.trans S hstep hprod, hterm,
    occupied_of_produces S hprod hmidOcc⟩

/-- **The realized winner excludes every rival, permanently.** Companion of the
previous theorem: in the schedule that realizes a choice, no other tile can
ever take the center afterwards. -/
theorem chosen_center_excludes_rivals (S : System d Label)
    {finish : S.State} {center : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hfin : finish.1 center = some tile)
    {later : S.State} (hlater : S.Produces finish later)
    (u : TileType d (GluePort Label)) : ¬ S.CanAttach later center u :=
  not_canAttach_of_produces_occupied S hlater hfin

end Competition
end Gadgets
end Tile
