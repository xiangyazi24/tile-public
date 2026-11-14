/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Terminal
import Tile.ATAM.Transitivity

/-!
# Local invariants survive the omega limit

`Producible` is `FiniteProduces ∨ OmegaProduces`, so a proof about every
producible assembly cannot just induct on a reflexive-transitive chain: it also
has to say something about a pointwise union of infinitely many stages.

For the properties that actually come up -- "every occupied cell has a
positively contributing occupied neighbour", "this tile type only ever appears
here", "an occupied cell of that row forces the centre" -- the omega case is
free, and for one reason: a cell occupied in the limit is occupied at a finite
stage (`OmegaSequence.limitRaw_eq_some_iff`, which the module calls finite
birth, not fairness).  So the whole statement reduces to the finite case at
that stage.

`producible_local_invariant` packages that once.  Its step premise is allowed
to use the full history so far, which is what makes it usable: the properties
above are all proved by looking at the attachment that placed the cell,
together with what is already known about the cells beneath it.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A local invariant along a finite history.**  If the starting assembly
satisfies `Q` at every occupied cell, and every legal attachment reachable from
the start lands on a cell satisfying `Q` whenever everything beneath it does,
then so does every cell of every finitely produced assembly. -/
theorem finiteProduces_local_invariant {S : System d Label}
    {Q : Position d → Prop} {start : S.State}
    (hstart : ∀ q, start.1 q ≠ none → Q q)
    (hstep : ∀ (before : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces start before → S.CanAttach before p t →
      (∀ q, before.1 q ≠ none → Q q) → Q p)
    {a : S.State} (ha : S.FiniteProduces start a) :
    ∀ q, a.1 q ≠ none → Q q := by
  induction ha with
  | refl => exact hstart
  | @tail b c hsb hbc ih =>
      intro q hq
      obtain ⟨p, t, hattach, hafter⟩ := OneStep.event S hbc
      have hc : c.1 = b.1.place p t := by
        rw [hafter]
        exact S.attachState_val b p t hattach
      rw [hc] at hq
      by_cases hqp : q = p
      · subst hqp
        exact hstep b q t hsb hattach ih
      · refine ih q ?_
        rwa [Configuration.place_of_ne b.1 t hqp] at hq

/-- **The same invariant, through the omega limit.**  A cell occupied in an
omega result is occupied at a finite stage, and that stage is finitely
produced from the seed, so the finite statement already covers it. -/
theorem producible_local_invariant {S : System d Label}
    {Q : Position d → Prop}
    (hseed : ∀ q, S.seedState.1 q ≠ none → Q q)
    (hstep : ∀ (before : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces S.seedState before → S.CanAttach before p t →
      (∀ q, before.1 q ≠ none → Q q) → Q p)
    {a : S.State} (ha : S.Producible a) :
    ∀ q, a.1 q ≠ none → Q q := by
  rcases ha with hfinite | ⟨run, hlimit⟩
  · exact finiteProduces_local_invariant hseed hstep hfinite
  · subst hlimit
    intro q hq
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff S q u).mp hu
    refine finiteProduces_local_invariant hseed hstep
      (run.finiteProduces_state n) q ?_
    rw [hn]
    exact Option.some_ne_none u

/-! ## A monotone invariant that may speak about the state -/

/-- **A monotone invariant along a finite history.**  The property may now
depend on the state as well as the cell -- "the centre of this block is
occupied", say -- provided it only ever grows.  Growth is measured by
subconfiguration, which is what the omega limit offers: a stage sits inside
the limit even though it does not finitely produce it.

The step premise sees the state the attachment produced, which is what lets it
say something about cells other than the one just filled. -/
theorem finiteProduces_state_invariant {S : System d Label}
    {Q : S.State → Position d → Prop} {start : S.State}
    (hmono : ∀ st st' : S.State, Configuration.IsSubconfiguration st.1 st'.1 →
      ∀ q, Q st q → Q st' q)
    (hstart : ∀ q, start.1 q ≠ none → Q start q)
    (hstep : ∀ (before after : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces start before → S.OneStep before after →
      S.CanAttach before p t → after.1 p = some t →
      (∀ q, before.1 q ≠ none → Q before q) → Q after p)
    {a : S.State} (ha : S.FiniteProduces start a) :
    ∀ q, a.1 q ≠ none → Q a q := by
  induction ha with
  | refl => exact hstart
  | @tail b c hsb hbc ih =>
      have hsub : Configuration.IsSubconfiguration b.1 c.1 :=
        OneStep.isSubconfiguration S hbc
      intro q hq
      obtain ⟨p, t, hattach, hafter⟩ := OneStep.event S hbc
      have hc : c.1 = b.1.place p t := by
        rw [hafter]
        exact S.attachState_val b p t hattach
      have hcp : c.1 p = some t := by
        rw [hc]; exact Configuration.place_same _ _ _
      by_cases hqp : q = p
      · subst hqp
        exact hstep b c q t hsb hbc hattach hcp ih
      · refine hmono b c hsub q (ih q ?_)
        rw [hc] at hq
        rwa [Configuration.place_of_ne b.1 t hqp] at hq

/-- **The monotone invariant, through the omega limit.**  A cell occupied in
the limit is occupied at a finite stage, and that stage sits inside the limit,
so monotonicity carries the property the rest of the way. -/
theorem producible_state_invariant {S : System d Label}
    {Q : S.State → Position d → Prop}
    (hmono : ∀ st st' : S.State, Configuration.IsSubconfiguration st.1 st'.1 →
      ∀ q, Q st q → Q st' q)
    (hseed : ∀ q, S.seedState.1 q ≠ none → Q S.seedState q)
    (hstep : ∀ (before after : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces S.seedState before → S.OneStep before after →
      S.CanAttach before p t → after.1 p = some t →
      (∀ q, before.1 q ≠ none → Q before q) → Q after p)
    {a : S.State} (ha : S.Producible a) :
    ∀ q, a.1 q ≠ none → Q a q := by
  rcases ha with hfinite | ⟨run, hlimit⟩
  · exact finiteProduces_state_invariant hmono hseed hstep hfinite
  · subst hlimit
    intro q hq
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff S q u).mp hu
    refine hmono (run.state n) (run.limitState S)
      (run.stage_le_limitRaw S n) q ?_
    refine finiteProduces_state_invariant hmono hseed hstep
      (run.finiteProduces_state n) q ?_
    rw [hn]
    exact Option.some_ne_none u

/-! ## The same two, watching the tile as well -/

/-- **A local invariant that reads the tile too.**  Same induction; the
property may now depend on what was placed, which is what statements like
"this tile type only ever appears in the seed" need. -/
theorem finiteProduces_tile_invariant {S : System d Label}
    {Q : Position d → TileType d (GluePort Label) → Prop} {start : S.State}
    (hstart : ∀ q t, start.1 q = some t → Q q t)
    (hstep : ∀ (before : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces start before → S.CanAttach before p t →
      (∀ q u, before.1 q = some u → Q q u) → Q p t)
    {a : S.State} (ha : S.FiniteProduces start a) :
    ∀ q t, a.1 q = some t → Q q t := by
  induction ha with
  | refl => exact hstart
  | @tail b c hsb hbc ih =>
      intro q u hq
      obtain ⟨p, t, hattach, hafter⟩ := OneStep.event S hbc
      have hc : c.1 = b.1.place p t := by
        rw [hafter]
        exact S.attachState_val b p t hattach
      rw [hc] at hq
      by_cases hqp : q = p
      · subst hqp
        rw [Configuration.place_same] at hq
        have hut : u = t := (Option.some.inj hq).symm
        subst hut
        exact hstep b q u hsb hattach ih
      · refine ih q u ?_
        rwa [Configuration.place_of_ne b.1 t hqp] at hq

/-- **The tile-watching invariant, through the omega limit.** -/
theorem producible_tile_invariant {S : System d Label}
    {Q : Position d → TileType d (GluePort Label) → Prop}
    (hseed : ∀ q t, S.seedState.1 q = some t → Q q t)
    (hstep : ∀ (before : S.State) (p : Position d)
      (t : TileType d (GluePort Label)),
      S.FiniteProduces S.seedState before → S.CanAttach before p t →
      (∀ q u, before.1 q = some u → Q q u) → Q p t)
    {a : S.State} (ha : S.Producible a) :
    ∀ q t, a.1 q = some t → Q q t := by
  rcases ha with hfinite | ⟨run, hlimit⟩
  · exact finiteProduces_tile_invariant hseed hstep hfinite
  · subst hlimit
    intro q u hu
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff S q u).mp hu
    exact finiteProduces_tile_invariant hseed hstep
      (run.finiteProduces_state n) q u hn

/-! ## Intended content, and never stealing it -/

/-- **A plan the growth never contradicts.**  `intent` is a partial map saying
what is supposed to stand at certain cells.  If the seed respects it, and every
single attachment at a planned cell places the planned tile, then no producible
assembly ever puts anything else there.

This is the general form of a "no steal" clause: a path hands in its own
content map and gets back that an occupied path cell holds the path's tile. -/
theorem producible_respects_intent {S : System d Label}
    (intent : Position d → Option (TileType d (GluePort Label)))
    (hseed : ∀ (q : Position d) (u t : TileType d (GluePort Label)),
      S.seedState.1 q = some u → intent q = some t → u = t)
    (hstep : ∀ (before : S.State) (p : Position d)
      (u t : TileType d (GluePort Label)),
      S.FiniteProduces S.seedState before → S.CanAttach before p u →
      intent p = some t → u = t)
    {a : S.State} (ha : S.Producible a) :
    ∀ (q : Position d) (u t : TileType d (GluePort Label)),
      a.1 q = some u → intent q = some t → u = t := by
  intro q u t hq ht
  have key : ∀ (r : Position d) (v : TileType d (GluePort Label)),
      a.1 r = some v → ∀ w, intent r = some w → v = w := by
    refine producible_tile_invariant ?_ ?_ ha
    · intro r v hr w hw
      exact hseed r v w hr hw
    · intro before p v hrun hattach _ih w hw
      exact hstep before p v w hrun hattach hw
  exact key q u hq t ht

/-- **No steal, for a planned cell.**  An occupied cell of the plan holds the
planned tile. -/
theorem occupied_eq_intent {S : System d Label}
    (intent : Position d → Option (TileType d (GluePort Label)))
    (hseed : ∀ (q : Position d) (u t : TileType d (GluePort Label)),
      S.seedState.1 q = some u → intent q = some t → u = t)
    (hstep : ∀ (before : S.State) (p : Position d)
      (u t : TileType d (GluePort Label)),
      S.FiniteProduces S.seedState before → S.CanAttach before p u →
      intent p = some t → u = t)
    {a : S.State} (ha : S.Producible a) (q : Position d)
    {t : TileType d (GluePort Label)} (hplan : intent q = some t)
    (hocc : a.1 q ≠ none) :
    a.1 q = some t := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hocc
  rw [hu, producible_respects_intent intent hseed hstep ha q u t hu hplan]

end System
end ATAM
end Tile
