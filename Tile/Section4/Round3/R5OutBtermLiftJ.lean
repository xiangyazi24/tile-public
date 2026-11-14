/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib
public import Tile.Section4.Round3.R5OutBtermLiftJCell
public import Tile.Section4.Round3.PassDriverFupFanTables
public import Tile.Section4.Round3.PassDriverFupStage
public import Tile.Section4.Round3.R5FupFanJForm
public import Tile.Section4.U4.FamilySelectKeyedRouteStructural
public import Tile.Section4.U4.LiftLft1R5Reader
public import Tile.Section4.Round3.R5CheckedPieceJ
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
import all Init.Ext
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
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
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Tactic.Abel
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Data.Set.CoeSort
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Mathlib.Data.Finite.Defs
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Prod
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# OUT's `bterm` return in a joint system, and its handoff to LIFT_1

an earlier analysis (archived at the repository root) located the first
missing run segment of the outgoing chains OUT → LIFT×3 → TRAVEL… → TDN: the
certified OUT station theorem `PassDriverBFOutTable.out_stage_physical` stops at
the `bterm` head (the last station's handoff, leg-frame cell
`(32(m+1) - 1, 2, 0)`), and the `bterm` keyed return from there back west to
the gate below LIFT_1's first LU had generated cells
(`PassDriverLiftOutGenerated.out*`, positions only) but no Lean route driver
(`R5ChainLiftOutBox.lean:43-49`).  This file supplies that driver and its
J-form (decision D, `the transport plan` §0a).

## Source data

The tiles are the source-primary keyed-return constructors
`U4.FamilySelectKeyedRouteStructural.sourceFaces` (`cbp_stock.keyed_route`:
`seam.continue_tail`, then `c43_r1_restart_concrete`'s lower/west/fork/head
paths), with their semantic ports as labels; the geometry is their own
polylines (`walk` of `tailStep`, `lowerStep`, `headStep`).  The route over
`m + 1` stations is

  tail (12 cells + first fork) · first lower path · west chain · fork ·
  (middle lower path · west chain · fork) × m · head (51 cells) · LIFT_1's LU,

which is the cell order `R5ChainLiftOutBox.outRoute` assembles from the
generated tables (`pre`, `segE`, `segW`, `head`; frames `x - (32n - 1)`,
`x - (32jj - 1)`, `x + 1`).  The first tail cell is a BF station extra, not
in this family: it is the head `t0` of `out_bterm_lift1J`.

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Receivers, structurally** (§1): `face_spec` — every face of a reference
   tile is either the receiving face `inDir p` of its port `p` (on the role
   `recvR p`) or points `(inDir p).opposite`; hence `recv_out`: a producing
   face admits exactly `recvR p`.  Proved by cases on the role constructors.
2. **Good routes** (§3): `GoodStep`/`GoodRoute` look only one cell back
   (predecessor) and at blockers; `GoodRoute.append` glues pieces at a shared
   move; `routeOK_of_good` turns a good route with distinct, unoccupied cells
   into `RouteOK` for the canonical index.
3. **Kernel-checked step grammar** (§4–5): `stepB`/`routeB` read the faces of
   two source roles and integer cell arithmetic; `routeB_sound` gives a
   `GoodRoute` at any shift.  Four fixed local pieces are checked once
   (`tail_checked`, `seg_checked_cont/last`, `head_checked`).
4. **Assembly for every `m`** (§6): `good_route` by induction over the
   segments; the forks are steered by the blockers: every fork but the last is
   blocked upward by a station guide cell `(32k - 1, 8, 6)`
   (`FanStructuralStation.guidePoints` passes `(31, 8, 6)`), the last fork
   downward by the head guard `(-1, 8, 4)` (`restart.initial_state`,
   `cbp_replay.row_seed`).
5. **Geometry for every `m`** (§7): `cellsM_nodup`, `cellsM_off` from bounded
   facts of the local pieces and integer bands of the shifts `32k - 1`.
6. **J-form** (§8): `BtLaw f U` (receiver law of the renamed source roles in a
   joint system `U`; `btLaw_ref` non-vacuity), `routeOK_J` (translate, then
   `routeOK_transportX`), **`bterm_route_regionalJ`** (the return as a window
   run of `U` beside pending moves, ending with LIFT_1's LU the only attachment
   in `V` besides them) and **`out_bterm_lift1J`** (the same run started by
   placing OUT's `bterm` head: the OUT → `bterm` → LIFT_1 handoff).
7. **Spelled seam** (§9): `bterm_launch_eq_lift1_lu` — the head's spelled
   launch is the `zm` face of LIFT_1's reader LU at the header state.

## Not covered (stopped; see the report)

LIFT_1, LIFT_2, LIFT_3 have ordered tile-valued source passes
(`U4.LiftLft1R5Shear.shearedPass`, `U4.LiftCopyR5Family`) but no receiver
(fibre) theory and no route/station check: no `incomingTiles` statement for
any LFT tile exists, and the LFT stock is `PassDriverLFTGenerated*`.  A LIFT
J-form needs that first; this file ends at LIFT_1's launch.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5OutBtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilySelectKeyedRouteStructural
open Tile.Section4.Round3.R5CheckedPieceJ (LF route_pendingR)
open Tile.Section4.U4.TravelTdnJ (RRunJ)

/-! ## 1. The reference stock of the keyed return -/

/-- The receiving stand-in for LIFT_1's first LU: its `zm` face is the
`launch` port, nothing else. -/
def luTile : PhysicalTile 3 Port := fun d => if d = zm then some .launch else none

/-- A tile of the reference stock: a source role of the keyed return, or the
LU stand-in. -/
inductive RT
  | role (r : Role)
  | lu
  | stand
  deriving DecidableEq, Fintype

/-- The stand-in for the last OUT station's `bterm` head (the first tail cell,
exported with the BF station extras, not with this family): its `zp` face
carries the tail's edge `0`. -/
def standTile : PhysicalTile 3 Port := fun d => if d = zp then some (.tailEdge 0) else none

/-- The tile of a reference-stock entry. -/
def tileOf : RT → PhysicalTile 3 Port
  | .role r => sourceFaces r
  | .lu => luTile
  | .stand => standTile

/-- The unique receiver of a port: the role whose incoming face carries it. -/
def recvR : Port → RT
  | .tailEdge i => .role (.tailRest i)
  | .tailFork => .role .tailFork
  | .resetLower ph => .role (.lower ph 0)
  | .lowerEdge ph i => .role (.lower ph i.succ)
  | .resetWestIn => .role (.west 0)
  | .westEdge i => .role (.west i.succ)
  | .resetArrive => .role .middleFork
  | .resetUpper => .role (.head 0)
  | .headEdge i => .role (.head i.succ)
  | .launch => .lu

/-- The face on which the receiver of a port carries it. -/
def inDir : Port → Direction 3
  | .tailEdge i => (tailStep i).opposite
  | .tailFork => xp
  | .resetLower _ => zp
  | .lowerEdge ph i => (lowerStep ph i).opposite
  | .resetWestIn => xp
  | .westEdge _ => xp
  | .resetArrive => xp
  | .resetUpper => zm
  | .headEdge i => (headStep i).opposite
  | .launch => zm

/-- The receiver of a port carries it on its receiving face. -/
theorem recv_face (p : Port) : tileOf (recvR p) (inDir p) = some p := by
  cases p with
  | tailEdge i => simp [recvR, inDir, tileOf, sourceFaces, serial]
  | tailFork => rfl
  | resetLower ph => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | lowerEdge ph i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp
  | resetWestIn => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | westEdge i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp [Direction.opposite, AxisSign.opposite]
  | resetArrive => rfl
  | resetUpper => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | headEdge i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp
  | launch => rfl

/-- Opposite of `xp` etc., by computation. -/
theorem opp_xp : (xp : Direction 3).opposite = xm := rfl
theorem opp_xm : (xm : Direction 3).opposite = xp := rfl
theorem opp_zp : (zp : Direction 3).opposite = zm := rfl
theorem opp_zm : (zm : Direction 3).opposite = zp := rfl

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

/-- Unit-strength glue on the source ports. -/
def refPh : GluePhysics Port := ⟨fun _ => 1⟩

/-- The reference stock: every source role of the keyed return (both lower
phases), the LU stand-in and the `bterm`-head stand-in. -/
def refStock : Finset (PhysicalTile 3 Port) := (Finset.univ : Finset RT).image tileOf

theorem tileOf_mem (t : RT) : tileOf t ∈ refStock :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- **The reference system of the keyed return** (one-tile seed; only its
receivers are used). -/
def refSys : System 3 Port :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem refPh refStock luTile (tileOf_mem .lu)

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem refSys_temp : refSys.temperature = 1 := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

/-! ## 2. Integer cells: `R5OutBtermLiftJCell` -/


/-! ## 3. Good routes: local steps that only look one cell back -/

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

/-- **A good step** `a → b` behind the predecessor cell `pred`, against the
blockers `B`: `a`'s face toward `b` admits exactly `b`, and every other face of
`a` either looks at `pred`, looks at a blocker, or admits nothing. -/
def GoodStep (B : Finset (Position 3)) (pred : Position 3)
    (a b : PhysicalMove 3 L) : Prop :=
  ∃ out, nbr a.1 out = b.1 ∧ incomingTiles S a.2 out = {b.2} ∧
    ∀ e, e ≠ out → nbr a.1 e = pred ∨ nbr a.1 e ∈ B ∨ incomingTiles S a.2 e = ∅

/-- **A good route**: every step good behind the cell placed just before. -/
def GoodRoute (B : Finset (Position 3)) : Position 3 → List (PhysicalMove 3 L) → Prop
  | _, [] => True
  | _, [_] => True
  | pred, a :: b :: rest => GoodStep S B pred a b ∧ GoodRoute B a.1 (b :: rest)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

/-! ## 4. A kernel-checked step grammar on the source roles

`stepB` reads only the faces of the two source roles involved and integer
cell arithmetic: no stock, no generated table.  `stepB_sound` turns it into
a `GoodStep` of the reference system through `recv_out` / `recv_blank`. -/

/-- An entry `(cell, tile)` placed at shift `s`. -/
def toMove (s : Pt) (x : Pt × RT) : PhysicalMove 3 Port := (P (x.1 + s), tileOf x.2)

/-- The checked step grammar: some face of `a` carries a port producing
toward `b`'s cell, whose receiver is `b`'s tile; every other non-blank face of
`a` looks at `pred` or at a blocker in `Bl`. -/
def stepB (Bl : List Pt) (pred : Pt) (a b : Pt × RT) : Bool :=
  dirs.any fun d =>
    match tileOf a.2 d with
    | some p => decide (d = (inDir p).opposite) && decide (recvR p = b.2) &&
        decide (mv a.1 d = b.1) &&
        dirs.all fun e => decide (e = d) || (tileOf a.2 e).isNone ||
          decide (mv a.1 e = pred) || decide (mv a.1 e ∈ Bl)
    | none => false

/-- The checked route grammar. -/
def routeB (Bl : List Pt) : Pt → List (Pt × RT) → Bool
  | _, [] => true
  | _, [_] => true
  | pred, a :: b :: rest => stepB Bl pred a b && routeB Bl a.1 (b :: rest)

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

/-- The global blocker set of a list of local blockers at shift `s`. -/
def blk (s : Pt) (Bl : List Pt) : Finset (Position 3) := (Bl.map fun c => P (c + s)).toFinset

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-! ## 5. The pieces of the keyed return, in their local frames -/

/-- The cells of an axis walk. -/
def walk (c : Pt) : List (Direction 3) → List Pt
  | [] => [c]
  | d :: ds => c :: walk (mv c d) ds

/-- Tail: the twelve `tailRest` cells after the station's handoff head `(0,2,0)`,
then the first reset fork `(0,8,5)`. -/
def tailPiece : List (Pt × RT) :=
  ((walk (0, 2, 0) (List.ofFn tailStep)).drop 1).zip
      (List.ofFn fun i : Fin 12 => RT.role (.tailRest i)) ++
    [((0, 8, 5), .role .tailFork)]

/-- A lower reset path from `(0,8,4)` (below the fork at `(0,8,5)`). -/
def lowerPiece (ph : Phase) : List (Pt × RT) :=
  (walk (0, 8, 4) (List.ofFn (lowerStep ph))).zip
    (List.ofFn fun i : Fin 47 => RT.role (.lower ph i))

/-- The west chain `(-2..-31, 8, 5)`. -/
def westPiece : List (Pt × RT) :=
  (walk (-2, 8, 5) (List.replicate 29 xm)).zip
    (List.ofFn fun i : Fin 30 => RT.role (.west i))

/-- One segment: lower path, west chain, and the next fork at `(-32,8,5)`. -/
def segPiece (ph : Phase) : List (Pt × RT) :=
  lowerPiece ph ++ westPiece ++ [((-32, 8, 5), .role .middleFork)]

/-- The head path from `(0,8,6)` (above the last fork) to the gate `(0,18,0)`. -/
def headPiece : List (Pt × RT) :=
  (walk (0, 8, 6) (List.ofFn headStep)).zip
    (List.ofFn fun i : Fin 51 => RT.role (.head i))

/-- LIFT_1's first LU, receiving the launch: `(0,18,1)` in the head frame. -/
def luEntry : Pt × RT := ((0, 18, 1), .lu)

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

/-! ## 6. The whole keyed return over `m + 1` stations

Leg frame of `R5ChainLiftOutBox`: station `k` (from the west) has origin
`32 k`; the fork above lower path `k` sits at `(32 k - 1, 8, 5)`, i.e. the
piece frames are shifted by `sh k = (32 k - 1, 0, 0)`.  The return is

  tail (`sh (m+1)`) ++ first segment (`sh (m+1)`) ++ middle segments `m, …, 1`
  ++ head (`sh 0`) ++ LIFT_1's LU,

and the blockers are the station handoff head `(32(m+1) - 1, 2, 0)`, the head
guard `(-1, 8, 4)` (blocking the last fork's lower branch) and the cells
`(32 k - 1, 8, 6)`, `k = 1 … m+1` (each station's guide, blocking the upper
branch of every fork but the last; `FanStructuralStation.guidePoints` passes
`(31, 8, 6)`). -/

/-- The frame shift of piece `k`. -/
def sh (k : ℕ) : Pt := (32 * (k : ℤ) - 1, 0, 0)

/-- The middle segments `k, k - 1, …, 1`. -/
def segsM : ℕ → List (PhysicalMove 3 Port)
  | 0 => []
  | k + 1 => (segPiece .middle).map (toMove (sh (k + 1))) ++ segsM k

/-- The head path and the LU it launches. -/
def headM : List (PhysicalMove 3 Port) := (headPiece ++ [luEntry]).map (toMove (sh 0))

/-- **The keyed return over `m + 1` stations, ending with LIFT_1's LU**
(reference tiles, leg frame). -/
def routeM (m : ℕ) : List (PhysicalMove 3 Port) :=
  tailPiece.map (toMove (sh (m + 1))) ++
    ((segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM))

/-- The handoff head of the last OUT station (the `bterm` head, leg frame). -/
def headCell (m : ℕ) : Pt := (0, 2, 0) + sh (m + 1)

/-- The blockers of the return over `m + 1` stations. -/
def blockersL (m : ℕ) : List Pt :=
  headCell m :: ((0, 8, 4) + sh 0) :: (List.range (m + 1)).map fun j => (0, 8, 6) + sh (j + 1)

/-- The blocker set. -/
def blockers (m : ℕ) : Finset (Position 3) := ((blockersL m).map P).toFinset

theorem lowerPiece_cons (ph : Phase) :
    lowerPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (lowerPiece ph).tail := by
  cases ph <;> rfl

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem tailPiece_cons : tailPiece = ((0, 2, 1), .role (.tailRest 0)) :: tailPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

/-! ## 7. Geometry: the return visits distinct cells, all off the blockers

Bounded facts about the fixed local pieces (`tail_geom`, `seg_geom`,
`head_geom`: path geometry of the source polylines, at most 79 cells each)
plus integer bands for the shifts `32 k - 1`, for every `m`. -/

/-- Local cells. -/
def tailC : List Pt := tailPiece.map Prod.fst
/-- Local cells. -/
def segC (ph : Phase) : List Pt := (segPiece ph).map Prod.fst
/-- Local cells (head and LU). -/
def headC : List Pt := (headPiece ++ [luEntry]).map Prod.fst

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

/-- The middle segments' cells. -/
def segsC : ℕ → List Pt
  | 0 => []
  | k + 1 => (segC .middle).map (· + sh (k + 1)) ++ segsC k

/-- All cells of the return (and the LU). -/
def cellsM (m : ℕ) : List Pt :=
  tailC.map (· + sh (m + 1)) ++
    ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0)))

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh (c c' : Pt) (k k' : ℕ) :
    c + sh k = c' + sh k' ↔ c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2 = c'.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

/-- Two segment cells at shifts `k > j` never meet: the bands overlap only in
the fork/west corner of `k` (`y, z = 8, 5`) and the lower-path corner of `j`
(never `8, 5`). -/
theorem seg_sep {ph ph' : Phase} {c c' : Pt} (hc : c ∈ segC ph) (hc' : c' ∈ segC ph')
    {j k : ℕ} (hjk : j < k) : c + sh k ≠ c' + sh j := by
  intro h
  rw [eq_add_sh] at h
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨b1', b2', -, b4'⟩ := (seg_geom ph').2.1 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have e1 := b3 (by omega)
  exact b4' (by omega) (h.2 ▸ e1)

/-- A segment cell at shift `k ≥ 1` never meets a head cell. -/
theorem seg_head_sep {ph : Phase} {c h : Pt} (hc : c ∈ segC ph) (hh : h ∈ headC)
    {k : ℕ} (hk : 1 ≤ k) : c + sh k ≠ h + sh 0 := by
  intro he
  rw [eq_add_sh] at he
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  exact h3 (he.2 ▸ b3 (by omega))

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

theorem segsC_nodup : ∀ k, (segsC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [segsC]
    refine (nodup_shift _ _ (seg_geom .middle).1).append (segsC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he

theorem cellsM_nodup (m : ℕ) : (cellsM m).Nodup := by
  have hT := nodup_shift _ (sh (m + 1)) tail_geom.1
  have hF := nodup_shift _ (sh (m + 1)) (seg_geom .first).1
  have hH := nodup_shift _ (sh 0) head_geom.1
  have hSH : (segsC m ++ headC.map (· + sh 0)).Nodup := by
    refine (segsC_nodup m).append hH ?_
    intro a ha hb
    obtain ⟨j, hj, -, c, hc, rfl⟩ := mem_segsC ha
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    exact seg_head_sep hc hh hj he.symm
  have hFSH : ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0))).Nodup := by
    refine hF.append hSH ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
      exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he
    · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
      exact seg_head_sep hc hh (by omega) he.symm
  refine hT.append hFSH ?_
  intro a ha hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    have := add_right_cancel he
    subst this
    exact tail_geom.2.2.2.2 c hc ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    rw [eq_add_sh] at he
    obtain ⟨-, b2, -⟩ := (seg_geom .middle).2.1 c' hc'
    have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
    push_cast at he
    omega
  · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    rw [eq_add_sh] at he
    obtain ⟨-, h2, -⟩ := head_geom.2.1 h hh
    push_cast at he
    omega

/-- A segment cell at shift `k ≥ 1` is no blocker. -/
theorem seg_not_blocker {ph : Phase} {c : Pt} (hc : c ∈ segC ph) (m k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m + 1) (hfirst : k = m + 1 → ph = .first) : c + sh k ∉ blockersL m := by
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℤ) ≤ m + 1 := by exact_mod_cast hkm
  simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
    not_exists, not_and]
  refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
  · rw [eq_add_sh] at he
    push_cast at he
    have hkm1 : k = m + 1 := by omega
    have hc0 : c = (0, 2, 0) := Prod.ext (by simp; omega) he.2
    subst hc0
    exact (seg_geom ph).2.2.2 (hfirst hkm1 ▸ hc)
  · rw [eq_add_sh] at he
    push_cast at he
    have := b3 (by omega)
    rw [this] at he
    simp at he
  · rw [eq_add_sh] at he
    push_cast at he
    have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
    by_cases hjk : (j : ℤ) + 1 = k
    · have hc0 : c = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact (seg_geom ph).2.2.1 hc
    · have := b3 (by omega)
      rw [this] at he
      simp at he

theorem cellsM_off (m : ℕ) : ∀ c ∈ cellsM m, c ∉ blockersL m := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · exact tail_geom.2.2.1 (add_right_cancel he ▸ ht)
    · rw [eq_add_sh] at he; push_cast at he; omega
    · rw [eq_add_sh] at he
      push_cast at he
      have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
      have hjm : (j : ℤ) = m := by omega
      have hc0 : t = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact tail_geom.2.2.2.1 ht
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact seg_not_blocker hc0 m (m + 1) (by omega) le_rfl (fun _ => rfl)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_segsC hc
    exact seg_not_blocker hc0 m j hj1 (by omega) (fun h => by omega)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · rw [eq_add_sh] at he; push_cast at he; omega
    · exact head_geom.2.2 (add_right_cancel he ▸ hh)
    · rw [eq_add_sh] at he; push_cast at he; omega

/-- **The keyed return is a checked route of the reference system**:
`RouteOK` for the canonical index, from the blockers occupied. -/
theorem routeOK_ref (m : ℕ) :
    RouteOK refSys (canonicalIndex refSys.tileSet) (blockers m) (routeM m) := by
  refine routeOK_of_good _ _ _ (good_route m) ?_ le_rfl ?_ ?_
  · rw [mem_blockers]; simp [blockersL]
  · rw [routeM_fst]
    exact (cellsM_nodup m).map P_injective
  · intro mv hmv hB
    have : mv.1 ∈ (routeM m).map Prod.fst := List.mem_map_of_mem hmv
    rw [routeM_fst] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
    rw [← hce, mem_blockers] at hB
    exact cellsM_off m c hc hB

/-! ## 8. The J-form: the keyed return in a joint system

Decision D (`the transport plan` §0a): the return runs directly in
a joint system `U` (in the campaign, `D.simulator`) under a receiver law
relative to the reference stock, exactly as `R5CheckedPieceJ.FanLaw` /
`TravelTdnJ.Cert` do for FAN and TDN. -/

section Joint

variable {L' : Type} [DecidableEq L']

/-- **The receiver law of the keyed return in a joint system `U`**: temperature
one, and every face of every renamed source role has, in `U`, exactly the
renamed reference receivers.  (The stand-ins `lu`/`stand` are not constrained:
they are never the producing tile of a route step; `f` maps them to the
actual LIFT_1 LU and the actual OUT `bterm` head of `U`.) -/
structure BtLaw (f : PhysicalTile 3 Port → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the source roles. -/
  recv : ∀ (r : Role) (e : Direction 3),
    incomingTiles U (f (sourceFaces r)) e = (incomingTiles refSys (sourceFaces r) e).image f

/-- **Non-vacuity**: the reference system obeys its own law. -/
theorem btLaw_ref : BtLaw id refSys := ⟨rfl, fun r e => by simp⟩

/-- The return without its final LU move. -/
def bodyM (m : ℕ) : List (PhysicalMove 3 Port) :=
  tailPiece.map (toMove (sh (m + 1))) ++
    ((segPiece .first).map (toMove (sh (m + 1))) ++
      (segsM m ++ headPiece.map (toMove (sh 0))))

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

/-- Role entries. -/
def isRole : RT → Bool
  | .role _ => true
  | _ => false

theorem isRole_iff {t : RT} (h : isRole t = true) : ∃ r, t = .role r := by
  cases t with
  | role r => exact ⟨r, rfl⟩
  | lu => simp [isRole] at h
  | stand => simp [isRole] at h

theorem pieces_role : (tailPiece.all fun x => isRole x.2) = true ∧
    ((segPiece .first).all fun x => isRole x.2) = true ∧
    ((segPiece .middle).all fun x => isRole x.2) = true ∧
    (headPiece.all fun x => isRole x.2) = true := by
  decide

theorem role_of_piece {l : List (Pt × RT)} (h : (l.all fun x => isRole x.2) = true) (s : Pt) :
    ∀ mv ∈ l.map (toMove s), ∃ r, mv.2 = sourceFaces r := by
  intro mv hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := isRole_iff (List.all_eq_true.mp h x hx)
  exact ⟨r, by simp [toMove, hr, tileOf]⟩

theorem segsM_role : ∀ k, ∀ mv ∈ segsM k, ∃ r, mv.2 = sourceFaces r
  | 0, mv, h => by simp [segsM] at h
  | k + 1, mv, h => by
    rw [segsM, List.mem_append] at h
    rcases h with h | h
    · exact role_of_piece pieces_role.2.2.1 _ mv h
    · exact segsM_role k mv h

theorem bodyM_role (m : ℕ) : ∀ mv ∈ bodyM m, ∃ r, mv.2 = sourceFaces r := by
  intro mv h
  simp only [bodyM, List.mem_append] at h
  rcases h with h | h | h | h
  · exact role_of_piece pieces_role.1 _ mv h
  · exact role_of_piece pieces_role.2.1 _ mv h
  · exact segsM_role m mv h
  · exact role_of_piece pieces_role.2.2.2 _ mv h

/-- The renamed, translated return (moves of `U`), without the LU. -/
def routeJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    List (PhysicalMove 3 L') :=
  (bodyM m).map fun x => mapMove f (translateMove v x)

/-- The renamed, translated LU of LIFT_1 (the exit of the return). -/
def exitJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) : PhysicalMove 3 L' :=
  mapMove f (translateMove v (toMove (sh 0) luEntry))

omit [DecidableEq L'] in
theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    routeJ f v m ++ [exitJ f v] = ((routeM m).map (translateMove v)).map (mapMove f) := by
  simp [routeJ, exitJ, routeM_eq, List.map_map, Function.comp_def]

omit [DecidableEq L'] in
theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    (routeJ f v m ++ [exitJ f v]).map Prod.fst =
      (cellsM m).map fun c => Position.translate v (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map (Position.translate v)) (routeM_fst m)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapMove, translateMove] using h

/-- **The checked route in `U`**: reference `RouteOK`, translated by `v`, then
transported through the receiver law. -/
theorem routeOK_J {f : PhysicalTile 3 Port → PhysicalTile 3 L'} {U : System 3 L'}
    (hL : BtLaw f U) (v : Position 3) (m : ℕ) :
    RouteOK U (canonicalIndex U.tileSet) ((blockers m).image (Position.translate v))
      (routeJ f v m ++ [exitJ f v]) := by
  rw [routeJ_append]
  refine Tile.Section4.U4.TravelTdnTransport.routeOK_transportX refSys
    (canonicalIndex refSys.tileSet) (canonicalIndex_checkB _) U f (fun _ _ => False) _ _ ?_
    (fun _ _ _ h => h.elim) (RouteOK.translate _ _ (routeOK_ref m) v)
  intro mv hmv e _
  rw [routeM_eq, List.map_append, List.map_singleton, List.dropLast_concat] at hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := bodyM_role m x hx
  simp only [translateMove]
  rw [hr]
  exact hL.recv r e

theorem cells_nodupJ (v : Position 3) (m : ℕ) :
    ((cellsM m).map fun c => Position.translate v (P c)).Nodup :=
  (cellsM_nodup m).map ((Position.translate_injective v).comp P_injective)

theorem mem_blockers_image {v : Position 3} {m : ℕ} {q : Position 3}
    (hq : q ∈ (blockers m).image (Position.translate v)) :
    ∃ c ∈ blockersL m, q = Position.translate v (P c) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ⟨c, hc, rfl⟩

/-- **OUT's `bterm` return in a joint system, regionally** (the route driver
of the keyed return; the J-form of a `checked_piece_pendingJ` piece, built on
`route_pendingR`).  Over `m + 1` OUT stations, at any offset `v`: if the
blockers are occupied, every cell of the return and LIFT_1's LU cell vacant,
the return inside the window `W`, and inside `V ⊇ W` the attachments are
exactly the first return move and pending moves `Pend` (outside `W`, off the
return), then the renamed return is one window run of `U` in `W`, after which
the attachments inside `V` are exactly **LIFT_1's renamed LU** and `Pend`. -/
theorem bterm_route_regionalJ {f : PhysicalTile 3 Port → PhysicalTile 3 L'} {U : System 3 L'}
    (hL : BtLaw f U) (m : ℕ) (v : Position 3) (W V : Set (Position 3)) (hWV : W ⊆ V)
    (Pend : Finset (Position 3 × TileType 3 (GluePort L'))) (st : U.State)
    (hocc : ∀ c ∈ blockersL m, ¬ Configuration.Vacant st.1 (Position.translate v (P c)))
    (hvac : ∀ c ∈ cellsM m, Configuration.Vacant st.1 (Position.translate v (P c)))
    (hin : ∀ mv ∈ routeJ f v m, mv.1 ∈ W)
    (hPW : ∀ q ∈ Pend, q.1 ∉ W)
    (hPoff : ∀ q ∈ Pend, ∀ c ∈ cellsM m, q.1 ≠ Position.translate v (P c))
    (hlf : LF U V st (insert ((routeJ f v m).headD (exitJ f v)) Pend)) :
    ∃ st' : U.State,
      RRunJ U W st st' ((routeJ f v m).map (Move.toPlacement U)) ∧
      LF U V st' (insert (exitJ f v) Pend) := by
  obtain ⟨run, h0, hpl, hlf'⟩ :=
    route_pendingR (canonicalIndex U.tileSet) (canonicalIndex_checkB U.tileSet) hL.temp W V hWV
      Pend (exitJ f v) (routeJ f v m) st ((blockers m).image (Position.translate v)) hin hPW
      (by
        intro q hq hmem
        rw [routeJ_cells] at hmem
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
        exact hPoff q hq c hc he.symm)
      (by rw [routeJ_cells]; exact cells_nodupJ v m)
      ⟨fun q hq => by
          obtain ⟨c, hc, rfl⟩ := mem_blockers_image hq
          exact hocc c hc,
        fun mv hmv => by
          have : mv.1 ∈ (routeJ f v m ++ [exitJ f v]).map Prod.fst := List.mem_map_of_mem hmv
          rw [routeJ_cells] at this
          obtain ⟨c, hc, he⟩ := List.mem_map.mp this
          rw [← he]
          exact hvac c hc⟩
      (routeOK_J hL v m) hlf
  exact ⟨_, R5CheckedPieceJ.RRunJ.of_run (fun _ h => h) run h0 hpl
    (fun pl hpl0 => by
      obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl0
      exact hin mv hmv), hlf'⟩

/-- The cell of the last OUT station's `bterm` head, in `U`'s frame. -/
def headJ (v : Position 3) (m : ℕ) : Position 3 := Position.translate v (P (headCell m))

/-- The blockers other than the head (occupied before the head is placed). -/
def occ0 (v : Position 3) (m : ℕ) : Finset (Position 3) :=
  (((blockersL m).tail).map fun c => Position.translate v (P c)).toFinset

/-- The first move of the return in `U`. -/
def firstJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    PhysicalMove 3 L' :=
  mapMove f (translateMove v (toMove (sh (m + 1)) ((0, 2, 1), .role (.tailRest 0))))

omit [DecidableEq L'] in
theorem routeJ_cons (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    routeJ f v m = firstJ f v m :: (routeJ f v m).tail := by
  simp only [routeJ, bodyM]
  conv_lhs => rw [tailPiece_cons]
  rfl

theorem insert_occ0 (v : Position 3) (m : ℕ) :
    insert (headJ v m) (occ0 v m) = (blockers m).image (Position.translate v) := by
  ext q
  simp only [Finset.mem_insert, occ0, headJ, blockers, blockersL, List.tail_cons,
    List.mem_toFinset, List.mem_map, Finset.mem_image, List.mem_cons]
  constructor
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨P (headCell m), ⟨headCell m, Or.inl rfl, rfl⟩, rfl⟩
    · exact ⟨P c, ⟨c, Or.inr hc, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨c, hc | hc, rfl⟩, rfl⟩
    · exact Or.inl (by rw [hc])
    · exact Or.inr ⟨c, hc, rfl⟩

omit [DecidableEq L'] in
theorem nbr_headJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (v : Position 3) (m : ℕ) :
    nbr (headJ v m) zp = (firstJ f v m).1 := by
  simp only [headJ, firstJ, mapMove, translateMove, toMove, route_nbr_translate, nbr_P]
  congr 2
  simp [mv, dv, headCell, sh]

/-- **The OUT → `bterm` → LIFT_1 handoff in a joint system.**  The last OUT
station leaves its `bterm` head `t0` (a BF station extra, outside the keyed
return family) as the move at the head cell, beside pending moves `Pend`
(this is the frontier `PassDriverBFOutTable.out_stage_physical` certifies in
the BF reference system).  If in `U` that head admits exactly the renamed
first tail tile on `zp`, and every other face of it looks at an occupied
blocker or admits nothing, then placing the head and the whole keyed return is
one window run of `U` in `W`, ending with **LIFT_1's renamed LU** (launched
by the head path's `zp` face) the only attachment inside `V` besides `Pend`:
the entry frontier of LIFT_1's first station. -/
theorem out_bterm_lift1J {f : PhysicalTile 3 Port → PhysicalTile 3 L'} {U : System 3 L'}
    (hL : BtLaw f U) (m : ℕ) (v : Position 3) (W V : Set (Position 3)) (hWV : W ⊆ V)
    (Pend : Finset (Position 3 × TileType 3 (GluePort L'))) (st : U.State)
    (t0 : PhysicalTile 3 L')
    (ht0 : incomingTiles U t0 zp = {f (sourceFaces (.tailRest 0))})
    (ht0o : ∀ e, e ≠ zp → nbr (headJ v m) e ∈ occ0 v m ∨ incomingTiles U t0 e = ∅)
    (hocc : ∀ c ∈ (blockersL m).tail, ¬ Configuration.Vacant st.1 (Position.translate v (P c)))
    (hvac0 : Configuration.Vacant st.1 (headJ v m))
    (hvac : ∀ c ∈ cellsM m, Configuration.Vacant st.1 (Position.translate v (P c)))
    (hin0 : headJ v m ∈ W) (hin : ∀ mv ∈ routeJ f v m, mv.1 ∈ W)
    (hPW : ∀ q ∈ Pend, q.1 ∉ W)
    (hPoff0 : ∀ q ∈ Pend, q.1 ≠ headJ v m)
    (hPoff : ∀ q ∈ Pend, ∀ c ∈ cellsM m, q.1 ≠ Position.translate v (P c))
    (hlf : LF U V st (insert (headJ v m, t0) Pend)) :
    ∃ st' : U.State,
      RRunJ U W st st' (((headJ v m, t0) :: routeJ f v m).map (Move.toPlacement U)) ∧
      LF U V st' (insert (exitJ f v) Pend) := by
  have hcells := routeJ_cells f v m
  have hhead_off : headJ v m ∉ (routeJ f v m ++ [exitJ f v]).map Prod.fst := by
    rw [hcells]
    intro hmem
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
    have := (Position.translate_injective v).comp P_injective he
    rw [this] at hc
    exact cellsM_off m _ hc (by simp [blockersL])
  have hroute : RouteOK U (canonicalIndex U.tileSet) (occ0 v m)
      ((headJ v m, t0) :: routeJ f v m ++ [exitJ f v]) := by
    have hidx := indexedIncoming_eq_incomingTiles U (canonicalIndex U.tileSet)
      (canonicalIndex_checkB U.tileSet)
    have hr : routeJ f v m ++ [exitJ f v] =
        firstJ f v m :: ((routeJ f v m).tail ++ [exitJ f v]) := by
      conv_lhs => rw [routeJ_cons]
      rfl
    rw [List.cons_append, hr]
    refine ⟨⟨zp, nbr_headJ f v m, ?_, ?_, fun e he => ?_⟩, ?_⟩
    · intro hmem
      obtain ⟨c, hc, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have hc' : c ∈ blockersL m := List.mem_of_mem_tail hc
      have hfirst : (firstJ f v m).1 ∈ (routeJ f v m ++ [exitJ f v]).map Prod.fst := by
        rw [routeJ_cons]; simp
      rw [hcells] at hfirst
      obtain ⟨c', hc'm, he'⟩ := List.mem_map.mp hfirst
      have := (Position.translate_injective v).comp P_injective (he.trans he'.symm)
      subst this
      exact cellsM_off m c hc'm hc'
    · rw [hidx, ht0]; rfl
    · rcases ht0o e he with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hidx]; exact h)
    · rw [insert_occ0, ← hr]
      exact routeOK_J hL v m
  obtain ⟨run, h0, hpl, hlf'⟩ :=
    route_pendingR (canonicalIndex U.tileSet) (canonicalIndex_checkB U.tileSet) hL.temp W V hWV
      Pend (exitJ f v) ((headJ v m, t0) :: routeJ f v m) st (occ0 v m)
      (by
        intro mv hmv
        rcases List.mem_cons.mp hmv with rfl | hmv
        · exact hin0
        · exact hin mv hmv)
      hPW
      (by
        intro q hq hmem
        rw [List.cons_append, List.map_cons] at hmem
        rcases List.mem_cons.mp hmem with h | hmem
        · exact hPoff0 q hq h
        · rw [hcells] at hmem
          obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
          exact hPoff q hq c hc he.symm)
      (by
        rw [List.cons_append, List.map_cons]
        exact List.nodup_cons.mpr ⟨hhead_off, by rw [hcells]; exact cells_nodupJ v m⟩)
      ⟨fun q hq => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
          exact hocc c hc,
        fun mv hmv => by
          rw [List.cons_append] at hmv
          rcases List.mem_cons.mp hmv with rfl | hmv
          · exact hvac0
          · have : mv.1 ∈ (routeJ f v m ++ [exitJ f v]).map Prod.fst := List.mem_map_of_mem hmv
            rw [hcells] at this
            obtain ⟨c, hc, he⟩ := List.mem_map.mp this
            rw [← he]
            exact hvac c hc⟩
      hroute hlf
  exact ⟨_, R5CheckedPieceJ.RRunJ.of_run (fun _ h => h) run h0 hpl
    (fun pl hpl0 => by
      obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl0
      rcases List.mem_cons.mp hmv with rfl | hmv
      · exact hin0
      · exact hin mv hmv), hlf'⟩

end Joint

/-! ## 9. The spelled seam: the `bterm` launch is LIFT_1's first LU

In the spelled families, the head path's `zp` face (`launchSpell side parity
.bterm`, no side namespace) is exactly the `zm` face of LIFT_1's reader LU
(`LiftLft1R5Reader`, role `.lu`) at the LFT1 header state `initial` and the
opposite parity: the renamed LU that `out_bterm_lift1J` exposes is the first
station move of LIFT_1. -/

/-- LIFT_1's parity after a `bterm` return of parity `parity`. -/
def liftParity (parity : Bool) : Tile.Section4.U4.LiftLft1R5Spelling.Parity :=
  if parity then .even else .odd

theorem bterm_launch_eq_lift1_lu (side : Fin 4) (parity : Bool) (b : Bool) :
    Tile.Section4.U4.LiftLft1R5Reader.readerTile (liftParity parity)
        Tile.Section4.U4.LiftLft1R5Control.initial b .lu zm =
      some (launchSpell side parity .bterm) := by
  cases parity <;> rfl

#print axioms routeOK_ref
#print axioms btLaw_ref
#print axioms routeOK_J
#print axioms bterm_route_regionalJ
#print axioms out_bterm_lift1J
#print axioms bterm_launch_eq_lift1_lu

end Tile.Section4.Round3.R5OutBtermLiftJ
