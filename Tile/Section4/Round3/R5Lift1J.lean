/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib
public import Tile.Section4.Round3.R5Lift1JBase
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.U4.LiftLft1R5Shear
public import Tile.Section4.U4.LiftCopyR5Family
public import Tile.Section4.U4.StringReplaceCertificate
import all Init.Data.Repr
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Prelude
import all Init.Core
import all Init.Data.List.Basic
import all Init.Data.List.FinRange
import all Init.Data.Option.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Algebra.Star.Basic
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The LIFT_1 stations in a joint system

`R5OutBtermLiftJ` ends at LIFT_1's first LU.  This file supplies what was
missing for LIFT_1 (its "Not covered" note): receiver facts for the LFT
station tiles, a step check over the whole sheared LIFT_1 station (reader with
the stored bit as blocker, store and return with their north17 bridges, the LO
tail, the 63-tile guide, the fork, the two +7 shear bridges), the station pass
at any offset, its J-form, and the station-shape and spelled seams to LIFT_2.

## Source data

The tiles are the structural family's: `LiftLft1R5Station.stationPiece`
sheared by `LiftLft1R5Shear.shearMoves` (`shearedStationPiece p s b`); no
generated stock (`PassDriverLFTGenerated*`) is used.  §2–3 mirror these source
definitions with context-free labels `LL`, and `shearedStationPiece_eq` proves
that the source station is the local station of shape `(p, b, written s b)`
spelled in the context `(p, s, b)` (the shear commutes with spelling,
`shearMoves_relabel`).

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Local check** (§4–5): `ents p b w` annotates the sheared local station
   with cells and receiving faces; `shapeOK` (one pass `stationCk`, distinct
   private labels, distinct cells, slab bounds) is kernel-checked once for each
   of the eight shapes `(p, b, w)` (§12, `allShapes`).
2. **Reference system** (§6–7): global labels `GLab` scoped exactly as the
   source spellings (state-scoped reader labels, next-state LO/guide/fork
   labels, transition-private store/return/shear labels); the stock is every
   station tile of every context `(p, s, b)` plus the keyed route's stand-in.
   `recv_in` (by cases on the label: private labels by search, state-scoped
   labels by their formula tile), `face_spec` and `recv_out`: every producing
   face of a station tile admits exactly the next tile.
3. **Route** (§8–9): `good_of_ck` turns the checked station into a good route
   in any system with these receivers; `routeOK_glob`.  The branch is steered by
   the stored bit (`readGuardC`), the fork by the exit guard (`exitGuardC`).
4. **J-form** (§10–11): `LiftLaw F U` (receiver law of the renamed station tiles
   on their non-receiving faces; `liftLaw_ref` non-vacuity), `routeOK_J`, the
   pass driver `liftDriver F p v` with `liftDriver_obligations`, and
   **`lift1_pass_forcedJ`** (`PassDriver.Driver.pass_forced`: any word, any
   offset).
5. **Source identification** (§13–14): `template_source` (with the source
   spelling `spellG` the templates are `shearedStationPiece`),
   **`shearedPass_source`** (the source pass `LiftLft1R5Shear.shearedPass` is the
   driver's station row followed by the sheared keyed route),
   `bterm_launch_first` (OUT → LIFT_1 seam), `final_reset_spell` (the last
   fork's exit label is the keyed route's reset input).
6. **LIFT_2/3** (§15–16): the copy passes' stations are the same driver's
   templates at the identity state with the copy spelling (`template_copy`), and
   `lift1_launch_eq_lift2_lu`: LIFT_1's keyed-route launch is LIFT_2's first LU.

## Not covered (stopped)

The LIFT_1 keyed return route itself (`LiftLft1R5Route.routePieceN`, sheared:
tail, lower/west/fork segments, head) has no RouteOK here: the station pass
ends at its declared handoff (the route stand-in `t0Tile` at the reset tail's
first cell `(31, 2, 0)`), and the LIFT_1 → LIFT_2 seam is proved at the
station-shape and launch-label level only.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell
  resetStartSpell transitionOf)

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)
open Tile.Section4.U4.FanStructuralGuide (toward thisPoint prevPoint)

/-! Sections 1–7 and 12 (the generator and the eight shapes) are in `R5Lift1JBase`. -/

attribute [local irreducible] stockG

/-! ## 8. The station route, in any system with the station receivers -/

open Tile.Section4.Round3.R5OutBtermLiftJ (GoodStep GoodRoute routeOK_of_good)

section Route

variable {L' : Type} [DecidableEq L']

/-- The blocker cells of a station: the read guard and the exit guard. -/
def guardSet (b final : Bool) : Finset (Position 3) := {P (readGuardC b), P (exitGuardC final)}

/-- **A checked station is a good route** in any system `S` in which every
producing face of a station tile admits exactly the next tile, every blank
non-receiving face admits nothing, and the fork's exit face admits exactly the
exit tile `X`. -/
theorem good_of_ck (S : System 3 L') (p : Parity) (b final : Bool) (M : Ent → PhysicalTile 3 L')
    (X : PhysicalTile 3 L') (Lall : List Ent)
    (hout : ∀ en ∈ Lall, ∀ en' ∈ Lall, en'.ind.opposite ≠ en.ind →
      en.t en'.ind.opposite = some (inLab en') →
      incomingTiles S (M en) en'.ind.opposite = {M en'})
    (hblank : ∀ en ∈ Lall, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en) e = ∅)
    (hexit : ∀ en ∈ Lall, exitDir final ≠ en.ind → en.t (exitDir final) = some (exitLab final) →
      incomingTiles S (M en) (exitDir final) = {X}) :
    ∀ (pred : Pt) (L : List Ent), (∀ x ∈ L, x ∈ Lall) → stationCk p b final pred L = true →
      GoodRoute S (guardSet b final) (P pred)
        (L.map (fun en => (P en.c, M en)) ++ [(P (exitCell final), X)])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩ := h
    refine ⟨⟨exitDir final, (by rw [nbr_P, hmv]), hexit en hen hne hlab, fun e he => ?_⟩, trivial⟩
    have := hall e (mem_dirs e)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
    rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
    · exact absurd h1 he
    · left; rw [nbr_P, h3]
    · right; right; exact hblank en hen e h4 h5
    · right; left
      rw [nbr_P]
      simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
      rcases h6 with h6 | h6
      · left; rw [h6]
      · right; rw [h6]
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, (by rw [nbr_P, hmv]),
      hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; rw [nbr_P, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        rw [nbr_P]
        simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with h6 | h6
        · left; rw [h6]
        · right; rw [h6]
    · have := good_of_ck S p b final M X Lall hout hblank hexit en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa using this

end Route

/-! ## 9. The station route in the reference system -/

/-- The exit tile of the station `(p, s, b)`: the next station's LU
(non-final), or the keyed route's stand-in (final). -/
def exitTile (p : Parity) (s : State) (b final : Bool) : PhysicalTile 3 GLab :=
  if final then t0Tile p (step s b) else relabel (tag p (step s b) false) (readerTileL false .lu)

/-- **The station route of context `(p, s, b)`** in the reference system:
the tagged sheared station, then its exit. -/
def routeG (p : Parity) (s : State) (b final : Bool) : List (PhysicalMove 3 GLab) :=
  (ents p b (written s b)).map (fun en => (P en.c, relabel (tag p s b) en.t)) ++
    [(P (exitCell final), exitTile p s b final)]

/-- The occupied cells a station reads: its guards and its parent fork cell. -/
def occSet (b final : Bool) : Finset (Position 3) := guardSet b final ∪ {P parentC}

theorem lu_mem_stock (hA : AllShapes) (p : Parity) (x : State) :
    relabel (tag p x false) (readerTileL false .lu) ∈ stockG := by
  obtain ⟨en, hh, -, ht⟩ := (hA p false (written x false)).head
  rw [← ht]
  exact mem_stockG_ctx p x false en (List.mem_of_mem_head? hh)

/-- The exit face of the fork admits exactly the exit tile. -/
theorem recv_exit (hA : AllShapes) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true)
    (en : Ent) (hlab : en.t (exitDir final) = some (exitLab final)) :
    incomingTiles globSys (relabel (tag p s b) en.t) (exitDir final) = {exitTile p s b final} := by
  cases final with
  | false =>
    refine recv_out hA _ zp (.rdr p (step s b) (.lo false 3)) _ ?_ rfl ?_
      (lu_mem_stock hA p (step s b)) ?_
    · simp only [exitDir, exitLab, Bool.false_eq_true, if_false] at hlab
      simp [relabel, hlab, tag, tag']
    · simp [recvTile, recvF, tagFor, exitTile]
    · simp [dirG, dirF, exitTile, relabel, readerTileL, tag, tag']
  | true =>
    refine recv_out hA _ yp (.rdr p (step s b) .reset) _ ?_ rfl rfl
      (mem_stockG_t0 _ _ (hlive rfl)) ?_
    · simp only [exitDir, exitLab, if_true] at hlab
      simp [relabel, hlab, tag, tag']
    · simp [dirG, dirF, exitTile, t0Tile]

/-- **The station route is a good route of the reference system.** -/
theorem good_glob (hA : AllShapes) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true) :
    GoodRoute globSys (guardSet b final) (P parentC) (routeG p s b final) :=
  good_of_ck globSys p b final (fun en => relabel (tag p s b) en.t) (exitTile p s b final)
    (ents p b (written s b))
    (fun en _ en' hen' _ hlab => recv_next hA p s b en en' hen' hlab)
    (fun en _ e _ hb => recvG_blank _ _ (by simp [relabel, hb]))
    (fun en _ _ hlab => recv_exit hA p s b final hlive en hlab)
    parentC _ (fun _ hx => hx) ((hA p b (written s b)).ck final)

theorem routeG_fst (p : Parity) (s : State) (b final : Bool) :
    (routeG p s b final).map Prod.fst =
      ((ents p b (written s b)).map Ent.c ++ [exitCell final]).map P := by
  simp [routeG, List.map_map, Function.comp_def]

/-- **From a good station route to `RouteOK`**, in any system: the station
cells are distinct and off the guards and the parent cell. -/
theorem routeOK_station {L' : Type} [DecidableEq L'] (S : System 3 L') (hA : AllShapes)
    (p : Parity) (s : State) (b final : Bool) (M : Ent → PhysicalTile 3 L')
    (X : PhysicalTile 3 L')
    (hgood : GoodRoute S (guardSet b final) (P parentC)
      ((ents p b (written s b)).map (fun en => (P en.c, M en)) ++ [(P (exitCell final), X)])) :
    RouteOK S (canonicalIndex S.tileSet) (occSet b final)
      ((ents p b (written s b)).map (fun en => (P en.c, M en)) ++ [(P (exitCell final), X)]) := by
  have hF := hA p b (written s b)
  have hfst : ((ents p b (written s b)).map (fun en => (P en.c, M en)) ++
      [(P (exitCell final), X)]).map Prod.fst =
      ((ents p b (written s b)).map Ent.c ++ [exitCell final]).map P := by
    simp [List.map_map, Function.comp_def]
  refine routeOK_of_good _ _ _ hgood
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [hfst]
    refine List.Nodup.map P_injective ?_
    refine List.nodup_append.mpr ⟨hF.cells, List.nodup_singleton _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp ha
    obtain ⟨-, h1, h2, -⟩ := hF.off en hen
    cases final <;> simp [exitCell] <;> assumption
  · intro m hm hocc
    have hm' : m.1 ∈ (((ents p b (written s b)).map (fun en => (P en.c, M en)) ++
        [(P (exitCell final), X)]).map Prod.fst) := List.mem_map_of_mem hm
    rw [hfst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    simp only [occSet, guardSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hocc
    have hinj := @P_injective
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h0, h1, h2, h3⟩ := hF.off en hen
      rcases hocc with (h | h) | h
      · exact h0 (hinj h)
      · have := hinj h; cases final <;> simp [exitGuardC] at this <;> contradiction
      · exact h3 (hinj h)
    · rw [List.mem_singleton] at hc
      subst hc
      rcases hocc with (h | h) | h <;> have := hinj h <;> cases final <;> cases b <;>
        simp [exitCell, readGuardC, exitGuardC, parentC] at this

/-- **The checked station route of the reference system**: `RouteOK` for the
canonical index, from the guards and the parent fork cell occupied. -/
theorem routeOK_glob (hA : AllShapes) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true) :
    RouteOK globSys (canonicalIndex globSys.tileSet) (occSet b final) (routeG p s b final) :=
  routeOK_station globSys hA p s b final _ _ (good_glob hA p s b final hlive)

/-! ## 10. The J-form: the LIFT_1 stations in a joint system

Decision D (`the transport plan` §0a): the stations run directly in
a joint system `U` (in the campaign, `D.simulator`) under a receiver law
relative to the reference system, on the renamed station tiles and their
non-receiving faces, exactly as `R5OutBtermLiftJ.BtLaw` does for the keyed
return.  `liftLaw_ref` is its non-vacuity. -/

section Joint

variable {L' : Type} [DecidableEq L']

/-- **The receiver law of the LIFT_1 stations in a joint system `U`**:
temperature one, and every non-receiving face of every renamed station tile
(every context `(p, s, b)`) has, in `U`, exactly the renamed reference
receivers.  (Receiving faces are exempt: they look at the cell placed just
before; `F` maps the route stand-in `t0Tile` to the actual keyed route's first
tile.) -/
structure LiftLaw (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the station tiles. -/
  recv : ∀ (p : Parity) (s : State) (b : Bool), ∀ en ∈ ents p b (written s b), ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tag p s b) en.t)) e =
      (incomingTiles globSys (relabel (tag p s b) en.t) e).image F

/-- **Non-vacuity**: the reference system obeys its own law. -/
theorem liftLaw_ref : LiftLaw id globSys := ⟨rfl, fun _ _ _ _ _ _ _ => by simp⟩

/-- The renamed station route of context `(p, s, b)` in `U`. -/
def routeJ (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity) (s : State)
    (b final : Bool) : List (PhysicalMove 3 L') :=
  (ents p b (written s b)).map (fun en => (P en.c, F (relabel (tag p s b) en.t))) ++
    [(P (exitCell final), F (exitTile p s b final))]

theorem good_J (hA : AllShapes) {F : PhysicalTile 3 GLab → PhysicalTile 3 L'} {U : System 3 L'}
    (hL : LiftLaw F U) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true) :
    GoodRoute U (guardSet b final) (P parentC) (routeJ F p s b final) :=
  good_of_ck U p b final (fun en => F (relabel (tag p s b) en.t)) (F (exitTile p s b final))
    (ents p b (written s b))
    (fun en hen en' hen' hne hlab => by
      rw [hL.recv p s b en hen _ hne, recv_next hA p s b en en' hen' hlab,
        Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hL.recv p s b en hen e he, recvG_blank _ _ (by simp [relabel, hb]),
        Finset.image_empty])
    (fun en hen hne hlab => by
      rw [hL.recv p s b en hen _ hne, recv_exit hA p s b final hlive en hlab,
        Finset.image_singleton])
    parentC _ (fun _ hx => hx) ((hA p b (written s b)).ck final)

/-- **The checked LIFT_1 station route in `U`**: `RouteOK` for the canonical
index of `U`, from the guards (stored bit, exit guard) and the parent fork
cell occupied. -/
theorem routeOK_J (hA : AllShapes) {F : PhysicalTile 3 GLab → PhysicalTile 3 L'}
    {U : System 3 L'} (hL : LiftLaw F U) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true) :
    RouteOK U (canonicalIndex U.tileSet) (occSet b final) (routeJ F p s b final) :=
  routeOK_station U hA p s b final _ _ (good_J hA hL p s b final hlive)

end Joint

/-! ## 11. The LIFT_1 pass driver in a joint system

The stations of a LIFT_1 pass are the driver `liftDriver F p v`: control
`LiftLft1R5Control.step`, station `(s, b)` the renamed sheared station of
shape `(p, b, written s b)`, pitch `-32` along `x`, offset `v`; carried
blockers the stored bit's cell and the exit guard, parent the previous fork.
`liftDriver_obligations` discharges `PassDriver.Driver.Obligations` in `U`
from the law, and `lift1_pass_forcedJ` is `Driver.pass_forced` for it. -/

section Driver

open Tile.Section4.Round3.PassDriver (Driver)

variable {L' : Type} [DecidableEq L']

/-- **The LIFT_1 pass driver** of parity `p` at offset `v`, tiles renamed by `F`. -/
def liftDriver (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity) (v : Position 3) :
    Driver 3 L' where
  State := State
  step := step
  shift := P (-32, 0, 0)
  template s b := ((ents p b (written s b)).map fun en =>
    (P en.c, F (relabel (tag p s b) en.t))).map (translateMove v)
  first s b := translateMove v (P (-1, 1, 1), F (relabel (tag p s b) (readerTileL false .lu)))
  exit s b final := translateMove v (P (exitCell final), F (exitTile p s b final))
  carried _ b final := (guardSet b final).image (Position.translate v)
  parent _ _ _ := {Position.translate v (P parentC)}
  live s b := (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome

theorem station_nodup (hA : AllShapes) (p : Parity) (b w final : Bool) :
    ((ents p b w).map Ent.c ++ [exitCell final]).Nodup := by
  have hF := hA p b w
  refine List.nodup_append.mpr ⟨hF.cells, List.nodup_singleton _, ?_⟩
  intro a ha c hc
  rw [List.mem_singleton] at hc
  subst hc
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp ha
  obtain ⟨-, h1, h2, -⟩ := hF.off en hen
  cases final <;> simp [exitCell] <;> assumption

theorem P_add (a b : Pt) : Position.translate (P a) (P b) = P (a + b) := by
  funext i
  fin_cases i <;> simp [P, Position.translate]

theorem translate_P_shift (v : Position 3) (c : Pt) :
    Position.translate (P (-32, 0, 0)) (Position.translate v (P c)) =
      Position.translate v (P (c.1 - 32, c.2.1, c.2.2)) := by
  rw [Position.translate_commute, P_add]
  congr 2
  obtain ⟨x, y, z⟩ := c
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The slab of the stations along `x`, for the separation obligations. -/
def liftExtent (hA : AllShapes) (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity)
    (v : Position 3) : (liftDriver F p v).Extent where
  axis := 0
  lo := v 0 + -1
  hi := v 0 + 31
  Lo := fun q => ∃ c : Pt, q = Position.translate v (P c) ∧
    (10 ≤ c.2.1 ∨ c.2.2 ≤ 2) ∧ c ≠ parentC
  Hi := fun q => ∃ c : Pt, q = Position.translate v (P c) ∧
    (c = (31, 1, 0) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9))
  lo_lt_hi := by omega
  shift_axis := by simp [liftDriver, P]
  extent := by
    intro s b q hq
    simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have := ((hA p b (written s b)).slab en hen).1
    simp only [translateMove, Position.translate_apply, P]
    simp
    omega
  lo_face := by
    intro s b q hq hlo
    simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = -1 := by
      simp only [translateMove, Position.translate_apply, P] at hlo
      simp at hlo
      omega
    exact ⟨en.c, rfl, ((hA p b (written s b)).slab en hen).2.1 hx⟩
  hi_face := by
    intro s b q hq hhi
    simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = 31 := by
      simp only [translateMove, Position.translate_apply, P] at hhi
      simp at hhi
      omega
    exact ⟨en.c, rfl, ((hA p b (written s b)).slab en hen).2.2 hx⟩
  faces_apart := by
    rintro q ⟨c, rfl, hc⟩ ⟨c', hc', h1, h2⟩
    have hs : (liftDriver F p v).shift = P (-32, 0, 0) := rfl
    rw [hs, translate_P_shift] at hc'
    have he := P_injective ((Position.translate_injective v) hc')
    subst he
    rcases hc with hc | ⟨hz, hy⟩
    · subst hc; exact h2 rfl
    · rcases h1 with h1 | h1 <;> simp at h1 <;> omega
  exit_extent := by
    intro s b _
    simp [liftDriver, translateMove, P, exitCell]
  exit_lo := by
    intro s b _ h
    simp [liftDriver, translateMove, P, exitCell] at h

/-- **The obligations of the LIFT_1 pass driver in `U`**, from the receiver law. -/
theorem liftDriver_obligations (hA : AllShapes) {F : PhysicalTile 3 GLab → PhysicalTile 3 L'}
    {U : System 3 L'} (hL : LiftLaw F U) (p : Parity) (v : Position 3) :
    (liftDriver F p v).Obligations U (canonicalIndex U.tileSet) where
  head_first s b := by
    obtain ⟨en, hh, hc, ht⟩ := (hA p b (written s b)).head
    simp only [liftDriver, List.head?_map, hh, Option.map_some, hc, ht]
  nodup s b final _ := by
    have h := (station_nodup hA p b (written s b) final).map
      ((Position.translate_injective v).comp P_injective)
    simpa [liftDriver, List.map_map, Function.comp_def, translateMove] using h
  route s b final hlive := by
    have h := RouteOK.translate _ _ (routeOK_J hA hL p s b final hlive) v
    have hocc : (occSet b final).image (Position.translate v) =
        (liftDriver F p v).carried s b final ∪ (liftDriver F p v).parent s b final := by
      simp [occSet, liftDriver]
    rw [hocc] at h
    simpa [liftDriver, routeJ, List.map_append] using h
  exit_nonfinal s b b' := by
    simp only [liftDriver, exitTile, Bool.false_eq_true, if_false, translateMove, exitCell,
      Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [translate_P_shift]; rfl
    · rw [tag, tag, relabel_tag'_cur (readerTile_cur false .lu) p (step s b) b' false
        (step (step s b) b') (step (step s b) false)]
  parent_produced s b b' final q hq := by
    obtain ⟨en, hl, hc⟩ := (hA p b (written s b)).last
    simp only [liftDriver, Finset.mem_singleton] at hq
    subst hq
    refine ⟨translateMove v (P en.c, F (relabel (tag p s b) en.t)), ?_, ?_⟩
    · simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨en, List.mem_of_getLast? hl, rfl⟩
    · simp only [translateMove, liftDriver, hc]
      rw [translate_P_shift]
      rfl
  separated := (liftExtent hA F p v).separated
  exit_separated := (liftExtent hA F p v).exit_separated

/-- **The LIFT_1 station pass in a joint system** (any word, any offset): from
a pass cut the system has one forced prefix placing exactly the driver's pass
schedule (the renamed sheared stations), whose endpoint frontier is exactly the
declared handoff (the keyed route's first tile, renamed). -/
theorem lift1_pass_forcedJ (hA : AllShapes) {F : PhysicalTile 3 GLab → PhysicalTile 3 L'}
    {U : System 3 L'} (hL : LiftLaw F U) (p : Parity) (v : Position 3) :
    ∀ (w : List Bool) (s : State) (b : Bool) (st : U.State),
      (liftDriver F p v).live ((liftDriver F p v).lastStation s b w).1
        ((liftDriver F p v).lastStation s b w).2 = true →
      (liftDriver F p v).PassCut U st s b w →
      ∃ (L : ℕ) (Fp : ForcedPrefix U L),
        Fp.state 0 = st ∧
        List.ofFn (fun i : Fin L =>
          ({ position := Fp.pos i, tile := Fp.tile i } : U.Placement)) =
          (liftDriver F p v).passSchedule U s (b :: w) ∧
        ∃ fr : EnabledFrontier U (Fp.state (Fin.last L)),
          fr.moves = {(liftDriver F p v).finalExit s b w} :=
  (liftDriver F p v).pass_forced U (canonicalIndex U.tileSet) (liftDriver_obligations hA hL p v)
    (canonicalIndex_checkB U.tileSet) hL.temp

end Driver

/-! ## 13. The renamed stations are the source stations

With the renaming `relabel spellG` (the source spelling of the global
labels), the driver's station templates are exactly the source sheared
stations `LiftLft1R5Shear.shearedStationPiece p s b`, translated. -/

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

/-- **The source spelling of the global labels.** -/
def spellG : GLab → String
  | .rdr p x (.lo _ n) => northPortSpell (.lo p x n)
  | .rdr p x (.guide g) => guidePortSpell p x g
  | .rdr p x .reset => resetStartSpell p x
  | .rdr p x l => spellC p x false l
  | .prv p s b l => spellC p s b l

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The driver's stations are the source stations**: with the source
spelling, the template of `(s, b)` is `LiftLft1R5Shear.shearedStationPiece p s b`
translated by `v`. -/
theorem template_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).template s b =
      (Tile.Section4.U4.LiftLft1R5Shear.shearedStationPiece p s b).map (translateMove v) := by
  rw [shearedStationPiece_eq, ← ents_map]
  simp only [liftDriver, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

/-- The first move of a station is the source reader LU. -/
theorem first_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).first s b =
      translateMove v (pos (-1) 1 1, Tile.Section4.U4.LiftLft1R5Reader.readerTile p s b .lu) := by
  simp only [liftDriver, relabel_relabel, spellG_comp_tag, readerTile_eq]
  rfl

/-- **The OUT → LIFT_1 seam, spelled**: the first move of the LIFT_1 pass
(state `initial`, parity `liftParity parity`) is the LU whose `zm` face is the
`bterm` launch that `R5OutBtermLiftJ.out_bterm_lift1J` exposes. -/
theorem bterm_launch_first (side : Fin 4) (parity : Bool) (v : Position 3) (b : Bool) :
    ((liftDriver (relabel spellG) (R5OutBtermLiftJ.liftParity parity) v).first initial b).2 zm =
      some (Tile.Section4.U4.FamilySelectKeyedRouteStructural.launchSpell side parity .bterm) := by
  rw [first_source]
  exact R5OutBtermLiftJ.bterm_launch_eq_lift1_lu side parity b

/-- **The final exit is the keyed route's reset input**: at a productive final
state, the label the last fork produces on `yp` is the source reset-start
label `LiftLft1R5Route.resetStart p k` received by the route's first tile. -/
theorem final_reset_spell (p : Parity) (q : State)
    (k : Tile.Section4.U4.LiftLft1R5Route.RouteKey)
    (hk : Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey q = some k) :
    spellG (.rdr p q .reset) = Tile.Section4.U4.LiftLft1R5Route.resetStart p k := by
  unfold Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey at hk
  cases hf : finalKey q with
  | none => rw [hf] at hk; cases hk
  | some f =>
    rw [hf] at hk
    cases f <;> cases hk <;>
      (change resetStartSpell p q = _
       delta resetStartSpell Tile.Section4.U4.LiftLft1R5Spelling.resetTokenSpell
       rw [hf]
       rfl)

/-! ## 14. The whole source pass

`LiftLft1R5Shear.shearedPass p k bits` shears the concatenation of the
stations (station `i` at `x + 32 i`) and the keyed route once.  The shear is
local (it compares consecutive cells), every station starts and ends at
`y = 1` and the route starts at `y = 2`, so the shear of the concatenation is
the concatenation of the shears; it commutes with `x`-translations.  Hence the
station part of the source pass is exactly the driver's station sequence
(`passMoves`) at offset `32 (n - 1)`. -/

section SourcePass

open Tile.Section4.U4.LiftLft1R5Shear (shearGo shearMoves shifted crossesUp crossesDown
  crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass
  orderedPass)

/-- The last move of `o :: A`. -/
def lastOf (o : SMove) : List SMove → SMove
  | [] => o
  | a :: A => lastOf a A

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

/-- Translation along `x`. -/
def tx (d : ℤ) (m : SMove) : SMove := (pos (m.1 0 + d) (m.1 1) (m.1 2), m.2)

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl
@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl
@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Section4.U4.LiftLft1R5Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Section4.U4.LiftLft1R5Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem stationAt_ends (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    ∃ a A, stationAt p s b i = a :: A ∧ a.1 1 = 1 ∧ (lastOf a A).1 1 = 1 := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p s b
  refine ⟨tx (32 * (i : ℤ)) a, A.map (tx (32 * (i : ℤ))), ?_, ?_, ?_⟩
  · simp only [stationAt, h, List.map_cons]
    rfl
  · simpa [tx] using ha
  · rw [lastOf_map_tx]
    simpa [tx] using hl

theorem shearMoves_stationAt (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    shearMoves (stationAt p s b i) =
      (Tile.Section4.U4.LiftLft1R5Shear.shearedStationPiece p s b).map (tx (32 * (i : ℤ))) := by
  have : stationAt p s b i =
      (Tile.Section4.U4.LiftLft1R5Station.stationPiece p s b).map (tx (32 * (i : ℤ))) := rfl
  rw [this, shearMoves_tx]
  rfl

/-- The source keyed route starts at the reset tail's first cell, `y = 2`. -/
theorem routePieceN_head (p : Parity) (k : Tile.Section4.U4.LiftLft1R5Route.RouteKey) (n : ℕ) :
    ∃ r R, Tile.Section4.U4.LiftLft1R5Route.routePieceN p k n = r :: R ∧ r.1 1 = 2 := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.routePieceN,
    Tile.Section4.U4.LiftLft1R5Route.tailPiece, Tile.Section4.U4.LiftLft1R5Route.serialPiece,
    Tile.Section4.U4.DelayStructuralRouteGeometry.tailPoints,
    Tile.Section4.U4.FanStructuralGuide.polyline]
  simp only [List.length_cons, List.length_append, List.finRange_succ, List.map_cons,
    List.cons_append]
  exact ⟨_, _, rfl, by simp [Tile.Section4.U4.LiftLft1R5Route.point]⟩

/-- The station moves of a driver's row: one placed station per symbol. -/
def passMoves {L' : Type} [DecidableEq L'] (D : Tile.Section4.Round3.PassDriver.Driver 3 L') :
    D.State → List Bool → List (PhysicalMove 3 L')
  | _, [] => []
  | s, b :: w => D.placed s b w.length ++ passMoves D (D.step s b) w

theorem passSchedule_eq {L' : Type} [DecidableEq L']
    (D : Tile.Section4.Round3.PassDriver.Driver 3 L') (S : System 3 L') :
    ∀ (s : D.State) (w : List Bool),
      D.passSchedule S s w = (passMoves D s w).map (Move.toPlacement S)
  | _, [] => rfl
  | s, b :: w => by
    rw [Tile.Section4.Round3.PassDriver.Driver.passSchedule_cons, passMoves, List.map_append,
      passSchedule_eq D S (D.step s b) w]
    rfl

theorem translate_tx (p : Parity) (v : Position 3) (k : ℕ) (d : ℤ) (m : SMove)
    (hv : v = P (d + 32 * (k : ℤ), 0, 0)) :
    translateMove ((liftDriver (relabel spellG) p v).origin k) (translateMove v m) =
      tx d m := by
  have ho : ∀ a, (liftDriver (relabel spellG) p v).origin k a = (k : ℤ) * P (-32, 0, 0) a :=
    fun a => Tile.Section4.Round3.PassDriver.Driver.origin_apply _ k a
  simp only [translateMove, tx, Prod.mk.injEq, and_true]
  funext a
  rw [Position.translate_apply, Position.translate_apply, ho, hv]
  fin_cases a <;> simp [P] <;> ring

/-- **The station part of the source pass is the driver's row.**  For a word
`bits` read from state `s`, with station `j` at `x + 32 (i + j)`, the shear of
the station sequence is the driver's station moves at offset
`32 (i + |bits| - 1)`. -/
theorem shear_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : State) (i : ℕ) (v : Position 3), bits ≠ [] →
      v = P (32 * ((i : ℤ) + bits.length - 1), 0, 0) →
      shearMoves (stationRun p s i bits).1 = passMoves (liftDriver (relabel spellG) p v) s bits
  | [], _, _, _, h, _ => absurd rfl h
  | [b], s, i, v, _, hv => by
    simp only [stationRun, List.append_nil, passMoves, List.length_nil]
    rw [shearMoves_stationAt]
    simp only [Tile.Section4.Round3.PassDriver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v 0 (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
  | b :: b' :: w, s, i, v, _, hv => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hr1, -⟩ := stationAt_ends p (step s b) b' (i + 1)
    have hrest : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
        r :: (R ++ (stationRun p (step (step s b) b') (i + 1 + 1) w).1) := by
      simp only [stationRun, hr, List.cons_append]
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 from rfl, ha, hrest,
      shearMoves_append A _ a r (by rw [hl]; norm_num) (by rw [hr1]; norm_num), ← ha, ← hrest,
      shear_stationRun p (b' :: w) (step s b) (i + 1) v (by simp)
        (by rw [hv]; congr 2; simp; ring)]
    show _ = (liftDriver (relabel spellG) p v).placed s b (b' :: w).length ++ _
    congr 1
    rw [shearMoves_stationAt]
    simp only [Tile.Section4.Round3.PassDriver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v (b' :: w).length (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
    ring

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

theorem stationRun_ends (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    ∃ a A, (stationRun p s i bits).1 = a :: A ∧ (lastOf a A).1 1 = 1
  | [], _, _, h => absurd rfl h
  | [b], s, i, _ => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    exact ⟨a, A, by simp [stationRun, ha], hl⟩
  | b :: b' :: w, s, i, _ => by
    obtain ⟨a, A, ha, -, -⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hl⟩ := stationRun_ends p (b' :: w) (step s b) (i + 1) (by simp)
    refine ⟨a, A ++ r :: R, ?_, by rw [lastOf_append_cons]; exact hl⟩
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 from rfl, ha, hr]
    rfl

/-- **The source LIFT_1 pass is the driver's row followed by the keyed route**:
`LiftLft1R5Shear.shearedPass p k bits` (read from `initial`, stations at
`x = 32 j`, one shear of the whole sequence) is the driver's station moves at
offset `32 (|bits| - 1)` followed by the sheared keyed route. -/
theorem shearedPass_source (p : Parity) (k : Tile.Section4.U4.LiftLft1R5Route.RouteKey)
    (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      passMoves (liftDriver (relabel spellG) p (P (32 * ((bits.length : ℤ) - 1), 0, 0)))
          initial bits ++
        shearMoves (Tile.Section4.U4.LiftLft1R5Route.routePieceN p k bits.length) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨r, R, hr, hr1⟩ := routePieceN_head p k (b :: w).length
  obtain ⟨a', A', hA', hl⟩ := stationRun_ends p (b :: w) initial 0 hb
  rw [shearedPass, orderedPass, hA', hr,
    shearMoves_append A' R a' r (by rw [hl]; norm_num) (by rw [hr1]; norm_num),
    ← hA', ← hr, shear_stationRun p (b :: w) initial 0
      (P (32 * (((b :: w).length : ℤ) - 1), 0, 0)) hb (by simp)]

end SourcePass

/-! ## 15. LIFT_2 and LIFT_3 share the station shape

`LiftCopyR5Family` builds the copy passes from the LIFT_1 station at the
absorbing identity state, relabelled by `copySpell j mu` before the shear.
Their sheared stations are therefore the same local stations, spelled by
`spellW (copySpell j mu ∘ baseL p identityState b)`; with the renaming
`relabel (spellG2 j mu)` the LIFT_1 driver's templates at `identityState` are
exactly the copy stations, so `lift1_pass_forcedJ` applies verbatim to them
under `LiftLaw (relabel (spellG2 j mu)) U`. -/

/-- Labels that are not shear-bridge labels. -/
def noShearL : LL → Bool
  | .shear _ _ => false
  | .missing => false
  | _ => true

theorem comp_spellW_of_noShear (h : String → String) (g : LL → String) (l : LL)
    (hl : noShearL l = true) : h (spellW g l) = spellW (h ∘ g) l := by
  cases l <;> first | rfl | simp [noShearL] at hl

/-- The unsheared local stations carry no shear labels. -/
def noShearOK (p : Parity) (b w : Bool) : Bool :=
  (stationPieceL p b w).all fun m => allLab noShearL m.2

theorem noShear_all : ∀ (p : Parity) (b w : Bool), noShearOK p b w = true := by decide

/-- **The copy stations are the local stations, copy-spelled.** -/
theorem copyStation_eq (p : Parity) (j : Tile.Section4.U4.LiftCopyR5Family.Pass)
    (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) (b : Bool) :
    Tile.Section4.U4.LiftCopyR5Family.shearedStationPiece p j mu b =
      (stationL p b b).map (relabelMove (spellW (Tile.Section4.U4.LiftCopyR5Family.copySpell j mu ∘
        baseL p Tile.Section4.U4.LiftCopyR5Family.identityState b))) := by
  rw [stationL, ← shearMoves_relabel]
  unfold Tile.Section4.U4.LiftCopyR5Family.shearedStationPiece
    Tile.Section4.U4.LiftCopyR5Family.copyStationPiece
  rw [stationPiece_eq, Tile.Section4.U4.LiftCopyR5Family.identity_written, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hns := (List.all_eq_true.mp (noShear_all p b b)) m hm
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Section4.U4.LiftCopyR5Family.copyTile, relabel, Option.map_map]
  cases ht : m.2 e with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Function.comp_apply]
    exact congrArg some (comp_spellW_of_noShear _ _ l (allLab_sound hns e l ht))

/-- The copy spelling of the global labels. -/
def spellG2 (j : Tile.Section4.U4.LiftCopyR5Family.Pass)
    (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) : GLab → String
  | .rdr p x l => Tile.Section4.U4.LiftCopyR5Family.copySpell j mu (spellG (.rdr p x l))
  | .prv p s b l => spellW (Tile.Section4.U4.LiftCopyR5Family.copySpell j mu ∘ baseL p s b) l

theorem spellG2_tag (j : Tile.Section4.U4.LiftCopyR5Family.Pass)
    (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG2 j mu (tag p s b l) =
      spellW (Tile.Section4.U4.LiftCopyR5Family.copySpell j mu ∘ baseL p s b) l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- **LIFT_2/LIFT_3 stations are LIFT_1 driver templates**: at the identity
state, with the copy spelling, the driver's template is the copy pass's
sheared station, translated. -/
theorem template_copy (p : Parity) (j : Tile.Section4.U4.LiftCopyR5Family.Pass)
    (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) (v : Position 3) (b : Bool) :
    (liftDriver (relabel (spellG2 j mu)) p v).template
        Tile.Section4.U4.LiftCopyR5Family.identityState b =
      (Tile.Section4.U4.LiftCopyR5Family.shearedStationPiece p j mu b).map (translateMove v) := by
  rw [copyStation_eq, ← ents_map]
  simp only [liftDriver, Tile.Section4.U4.LiftCopyR5Family.identity_written, List.map_map]
  congr 1
  funext en
  simp only [Function.comp_apply, relabelMove, relabel_relabel]
  congr 3
  funext l
  exact spellG2_tag j mu p _ b l

/-- The copy passes stay in the identity state and are always live. -/
theorem copy_live (p : Parity) (j : Tile.Section4.U4.LiftCopyR5Family.Pass)
    (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) (v : Position 3) (b : Bool) :
    (liftDriver (relabel (spellG2 j mu)) p v).step
        Tile.Section4.U4.LiftCopyR5Family.identityState b =
      Tile.Section4.U4.LiftCopyR5Family.identityState ∧
    (liftDriver (relabel (spellG2 j mu)) p v).live
        Tile.Section4.U4.LiftCopyR5Family.identityState b = true := by
  refine ⟨Tile.Section4.U4.LiftCopyR5Family.identity_step b, ?_⟩
  simp only [liftDriver, Tile.Section4.U4.LiftCopyR5Family.identity_step]
  decide

/-! ## 16. The spelled LIFT_1 → LIFT_2 seam

The keyed route of LIFT_1 ends with the head path's `zp` face
`LiftLft1R5Route.nextLaunch p k`; it is exactly the `zm` face of the first LU
of the LIFT_2 copy pass at the opposite parity in mode `k`
(`copySpell 0 (k = T)` of the LU label at the identity state).  The two
`String.replace`s of `copySpell` are evaluated through the bounded semantic
certificates of `StringReplaceCertificate`. -/

section Seam

open Tile.Section4.U4.StringReplaceCertificate

private def luText (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++
    ":kLFT1.END.LFT1D,3]]]"

private def luHead (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":k"

def luCopied (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kLFT.2,3]]]"

private theorem lu_spell (p : Parity) :
    northPortSpell (.lo p Tile.Section4.U4.LiftCopyR5Family.identityState 3) = luText p := by
  cases p <;> decide

private theorem lu_replace1 (p : Parity) :
    (luText p).replace "LFT1.END.LFT1D" "LFT.2" = luCopied p := by
  let s := luText p
  let a : s.toSlice.Pos := s.toSlice.pos ⟨34⟩ (by cases p <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨48⟩ (by cases p <;> decide)
  have cert : OneMatchCert s "LFT1.END.LFT1D" (luHead p) ",3]]]" :=
    ⟨a, c, by cases p <;> decide, by cases p <;> decide,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel⟩
  rw [replace_of_oneMatch s "LFT1.END.LFT1D" "LFT.2" (luHead p) ",3]]]" (by decide) cert]
  cases p <;> decide +kernel

private theorem lu_replace2 (p : Parity) :
    (luCopied p).replace "LFT1D" "LFT2" = luCopied p := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases p <;> decide
  · cases p <;> decide +kernel

/-- The LIFT_2 copy pass's first LU label (parity `p`, mode `mu`). -/
theorem copy_lu_spell (p : Parity) (mu : Tile.Section4.U4.LiftCopyR5Family.Mode) :
    Tile.Section4.U4.LiftCopyR5Family.copySpell 0 mu
        (northPortSpell (.lo p Tile.Section4.U4.LiftCopyR5Family.identityState 3)) =
      luCopied p ++ "~" ++ Tile.Section4.U4.LiftCopyR5Family.modeName mu := by
  rw [lu_spell]
  simp only [Tile.Section4.U4.LiftCopyR5Family.copySpell,
    Tile.Section4.U4.LiftCopyR5Family.modeSpell, Tile.Section4.U4.LiftCopyR5Family.copyBaseSpell,
    Tile.Section4.U4.LiftCopyR5Family.passName, Tile.Section4.U4.LiftCopyR5Family.passKey,
    Tile.Section4.U4.LiftCopyR5Family.passNumber]
  rw [show (toString ((0 : Fin 2).val + 2)) = "2" from rfl]
  rw [show ("LFT." ++ "2" : String) = "LFT.2" from rfl, show ("LFT" ++ "2" : String) = "LFT2" from rfl,
    lu_replace1, lu_replace2]

/-- **The spelled LIFT_1 → LIFT_2 seam**: the launch `nextLaunch p k` that
ends LIFT_1's keyed route is the `zm` face of the first LU of the LIFT_2 copy
stations (driver `liftDriver (relabel (spellG2 0 mu)) p.flip v`, state
`identityState`, `mu = (k = T)`). -/
theorem lift1_launch_eq_lift2_lu (p : Parity) (k : Tile.Section4.U4.LiftLft1R5Route.RouteKey)
    (v : Position 3) (b : Bool) :
    ((liftDriver (relabel (spellG2 0 (decide (k = .T)))) p.flip v).first
        Tile.Section4.U4.LiftCopyR5Family.identityState b).2 zm =
      some (Tile.Section4.U4.LiftLft1R5Route.nextLaunch p k) := by
  simp only [liftDriver, translateMove, relabel, readerTileL, if_true, Option.map_some]
  show some (spellG2 0 (decide (k = .T)) (.rdr p.flip _ (.lo false 3))) = _
  simp only [spellG2, spellG, Bool.false_eq_true, if_false]
  rw [copy_lu_spell]
  cases p <;> cases k <;> decide

end Seam

/-! ## 17. Headlines with the shapes discharged -/

/-- **The checked LIFT_1 station route in a joint system**, all shapes checked. -/
theorem lift1_station_routeOK_J {L' : Type} [DecidableEq L']
    {F : PhysicalTile 3 GLab → PhysicalTile 3 L'} {U : System 3 L'} (hL : LiftLaw F U)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey (step s b)).isSome = true) :
    RouteOK U (canonicalIndex U.tileSet) (occSet b final) (routeJ F p s b final) :=
  routeOK_J allShapes hL p s b final hlive

/-- **The LIFT_1 station pass in a joint system**, all shapes checked. -/
theorem lift1_pass_forced {L' : Type} [DecidableEq L']
    {F : PhysicalTile 3 GLab → PhysicalTile 3 L'} {U : System 3 L'} (hL : LiftLaw F U)
    (p : Parity) (v : Position 3) (w : List Bool) (s : State) (b : Bool) (st : U.State)
    (hlive : (liftDriver F p v).live ((liftDriver F p v).lastStation s b w).1
        ((liftDriver F p v).lastStation s b w).2 = true)
    (hcut : (liftDriver F p v).PassCut U st s b w) :
    ∃ (L : ℕ) (Fp : ForcedPrefix U L),
      Fp.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := Fp.pos i, tile := Fp.tile i } : U.Placement)) =
        (liftDriver F p v).passSchedule U s (b :: w) ∧
      ∃ fr : EnabledFrontier U (Fp.state (Fin.last L)),
        fr.moves = {(liftDriver F p v).finalExit s b w} :=
  lift1_pass_forcedJ allShapes hL p v w s b st hlive hcut

#print axioms shearedStationPiece_eq
#print axioms allShapes
#print axioms liftLaw_ref
#print axioms routeOK_glob
#print axioms routeOK_J
#print axioms liftDriver_obligations
#print axioms lift1_pass_forcedJ
#print axioms lift1_station_routeOK_J
#print axioms lift1_pass_forced
#print axioms template_source
#print axioms shearedPass_source
#print axioms bterm_launch_first
#print axioms final_reset_spell
#print axioms template_copy
#print axioms copy_live
#print axioms lift1_launch_eq_lift2_lu

end Tile.Section4.Round3.R5Lift1J
