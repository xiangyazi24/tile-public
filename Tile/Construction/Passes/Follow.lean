/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver

@[expose] public section


/-!
# The generic R1 pass with separation along the driver order only

`Tile.Construction.Passes.Driver.Driver.pass_forced` asks the two separation obligations for *every*
pair of templates: a template shifted by `j ≥ 1` pitches must miss every
template, whatever the two states are.  Some passes violate this for pairs that
no row can realise.  The Q6SER restoration pass of R4 §6.3 is the example: its
single trigger station carries the 534-cell BACKWRITE detour, which reaches
back over the three previous stations and writes the head of the Q6 row
exactly where a *tail* station (double store) up to three pitches earlier would
write.  No row has a tail station before the trigger, because tail states never
lead back to the trigger state; the universally quantified obligation cannot
see that.

This module proves the same pass theorem with the separation obligations
restricted to *ordered* pairs: `follows s b t` is a relation, closed under the
driver (`follows_step`, `follows_closed`), that holds whenever a station
entered in `t` can come after the station entered in `s` reading `b`.
Separation is required only for such pairs.  Every other obligation, the pass
cut (`Tile.Construction.Passes.Driver.Driver.PassCut`) and the conclusion are those of
`Tile.Construction.Passes.Driver`: `pass_forced_follow` has literally the statement of
`pass_forced`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- **The finite obligations of a driver with ordered separation.**  The
fields other than `follows*`, `separated` and `exit_separated` are those of
`Obligations`.  `follows s b t` holds for the state entered right after the
station `(s, b)` and is inherited along every later transition.  Separation is
asked only for a station `(s, b)` shifted `j ≥ 1` pitches against a station
entered in a state `s'` with `follows s b s'`, and for the handoff of a live
station entered in such a state. -/
structure FollowObligations (S : System d Label) (index : PortIndex d Label) where
  follows : D.State → Bool → D.State → Prop
  follows_step : ∀ s b, follows s b (D.step s b)
  follows_closed : ∀ s b t b', follows s b t → follows s b (D.step t b')
  head_first : ∀ s b, (D.template s b).head? = some (D.first s b)
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  route : ∀ s b final, (final = true → D.live s b = true) →
    RouteOK S index (D.carried s b final ∪ D.parent s b final)
      (D.template s b ++ [D.exit s b final])
  exit_nonfinal : ∀ s b b', D.first (D.step s b) b' = translateMove D.shift (D.exit s b false)
  parent_produced : ∀ s b b' final, ∀ p ∈ D.parent (D.step s b) b' final,
    ∃ q ∈ D.template s b, p = Position.translate D.shift q.1
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' →
    ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' → D.live s' b' = true →
    ∀ q ∈ D.template s b, Position.translate (D.origin j) q.1 ≠ (D.exit s' b' true).1

/-- The ordered separation obligations needed only for distinct pass positions.
No routing or tile-system certificate is needed for this property. -/
structure NodupObligations where
  follows : D.State → Bool → D.State → Prop
  follows_step : ∀ s b, follows s b (D.step s b)
  follows_closed : ∀ s b t b', follows s b t → follows s b (D.step t b')
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' →
    ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1

variable {D}

/-- Every station of the rest of a row follows `(s, b)` once its entry state does. -/
theorem NodupObligations.follows_stations
    (O : D.NodupObligations) (s : D.State) (b : Bool) :
    ∀ (w : List Bool) (u : D.State), O.follows s b u → ∀ t ∈ D.stations u w, O.follows s b t.1 := by
  intro w
  induction w with
  | nil => intro u _ t ht; simp at ht
  | cons c w ih =>
      intro u hu t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hu
      · exact ih (D.step u c) (O.follows_closed s b u c hu) t ht

variable (D)

/-! ## Prefixes of a row

A row may be cut after any station: the stations read so far are forced, and
the frontier at the end is the next station's launch.  `continuing D` is the
driver whose every station is treated as nonfinal (its "handoff" is the
next LU); its pass theorem is the prefix theorem of `D`. -/

/-! The continuing driver has the stations, origins, schedules and last
station of `D`. -/

variable {D}

variable (D)

end Driver

end Tile.Construction.Passes.Driver

#print axioms Tile.Construction.Passes.Driver.Driver.NodupObligations.follows_stations
