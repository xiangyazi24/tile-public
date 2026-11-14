/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5RetNativeJ
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.U4.CDprimeString
import all Tile.Section4.Round3.PassDriverReturnGenerated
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
import all Init.Data.List.Basic
import all Init.Data.Repr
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
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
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
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# Route C′/D′ in the native frame, and its seam into SELECT

`R5FamNativeSelected` builds the native selected slot as one regional declared pass over
`retcd b a ++ schedJ D b a` and carries `RetCdRun D frame`: the RET → C′/D′ run from the claim
to SELECT's entry cut.  This file supplies the **C′/D′ half** of that run and the **seam into
SELECT**, in the native frame of block `b` on side `a.d` (the affine placement `rhoSel D b a.d`
of the SELECT row, one quarter turn per side).

## Source data

The tiles are the structural C′/D′ roles `U4.CDprimeStructural` (`c i`, `fork`, `cont i`,
`stop`; their exact source faces `sourceFaces`, semantic ports `Port`), not the generated stock
`PassDriverCDprimeGenerated`.  The geometry is the source polylines: C′ walks `cStep` from
`KONN + (-1,0,0) = (-3,-4,-2)` to `(-1,4,0)`, the fork sits at `(-1,3,0)`, a D′ period walks
`contStep` from `(-1,3,-1)` to `(-33,4,0)` into the fork of the next station west, DSTOP sits at
`(-1,2,0)` and the B_GATE cell is `(-1,1,0)` (all relative to the station anchor
`a_i = (32 i, 0, 0)`; `PassDriverCDprime` module docstring).  The route over entry station `k`
is C′ and the fork of `a_k`, `k` periods, DSTOP at `a_0`, the gate: `36 k + 15` cells and the
gate.

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Receivers, structurally** (§1): `face_spec` — every face of a reference tile is the
   receiving face of its port or points the opposite way; `recv_out`: a producing face admits
   exactly the port's receiver.  By cases on the role constructors.
2. **Five fixed local pieces** (§2), kernel-checked once by the step grammar `routeB` (copied
   from `R5OutBtermLiftJ` for these roles): C′ + fork followed by a period (fork's stop branch
   blocked by `s = (-1,2,0)`) or by DSTOP (cont branch blocked by `c = (-1,3,-1)`); a period
   followed by a period or by DSTOP (same blockers one station west); DSTOP and the gate.
3. **Assembly for every `k`** (§3): `good_route` by induction over the periods
   (`R5OutBtermLiftJ.GoodRoute.append`).
4. **Geometry for every `k`** (§4): `cellsK_nodup`, `cellsK_off` from bounded facts of the local
   pieces and `x`-bands of the shifts `32 i`.
5. **J-form** (§5–6): `CdLaw f σ U` (receiver law of the renamed roles, faces turned by `σ`;
   `cdLaw_ref` non-vacuity), `routeOK_transportR` (route certificates move under an injective
   position map `ρ` commuting with neighbours through `σ`: translations *and* quarter turns),
   `route_regional` (a checked route is a `RegionalDeclRun` on any window, ending with the exit
   the only attachment there) and **`cd_regionalJ`**: the C′/D′ walk as a regional declared run
   in any affine frame, ending with the B_GATE move the only attachment in the window.
6. **The seam into SELECT** (§7): `cd_select_seam` — in any C′/D′ frame `ρ` coherent with the
   transported SELECT row `drvJ D b a` (two equations: the gate's `+z` neighbour `ρ (-1,1,1)` is
   SELECT's first cell, the gate cell `ρ (-1,1,0)` is SELECT's parent cell), from the C′ entry
   cut `CdEntryJ`, the C′/D′ walk and the B_GATE placement are one `RegionalDeclRun` on the
   window, ending in SELECT's **regional** entry cut `ChoiceRegionalCut (drvJ D b a) (VJ D b a)`
   (the entry of `R5SelectRegionalRun.regionalRunJ_of_cut`).  `rhoCd D b a` (the anchor `a_0`
   at SELECT's first station, placed by SELECT's own `rhoSel D b a.d`) satisfies both equations
   (`launch_eq_first`, `gate_eq_parent`, `cd_select_seam_sel`).
7. **Consuming RET's exit** (§8): `cdFrame D frame b s n m k` = the native RET frame
   `frameN D frame b s n m` shifted by `cdOff k = (-32k, 0, 14)` (`cd_entry_position`: C′ at
   station `k` is RET's `cprimeIn`).  `cdEntry_of_retExit`: `RetExitN` (RET's exit) + the C′
   spelling seam `CdSeam` + the residue `CdResidue` give `CdEntryJ` (KONN occupied from the
   placed RET walk, the frontier is RET's).  `ret_cd_select`: RET's exit → SELECT's regional cut,
   with the two frame-coherence equations as hypotheses.
8. **The composite pass** (§9): `composite_regional` (any prefix ending in SELECT's regional cut,
   then `regionalRunJ_of_cut`, widened) and `ret_cd_select_run`: `retNative ++ cdFullJ ++ schedJ`
   as one regional run to SELECT's exit, indexed by `(b, s, n, m, k, a)` as `R5RetNativeJ`
   requires.

## The C′ entry cut (`CdEntryJ`, at the state where KONN is placed)

* the blockers KONN, `c` at `a_0`, `s` at `a_1 … a_k` are occupied;
* every C′/D′ cell and the gate cell are vacant;
* inside the window `V`, the only attachment is the first C′ tile `c 0` (`cdFirstJ`);
* SELECT's positional clauses: its first cell vacant, its carried guards occupied, its station
  cells and final exit vacant and off the C′/D′ cells.

From RET's exit only the KONN blocker and the frontier come for free; the rest is `CdResidue`.

## What is false as carried in `R5FamNativeSelected`

`RetCdRun.run` ends in `(freeCut (cutJ D b a)).Holds mid`, i.e. `PassCut.frontier`: the
**global** enabled frontier at `mid` is the single SELECT launch.  A run inside one block's
window gives only the frontier inside that window (`cd_select_seam`); the global singleton fails
at any state where another job has an enabled move.  `composite_regional` is the repair: the
same composite pass with the regional cut.

No `sorry`, `axiom` or `native_decide`.  `decide` is used only on the five fixed local pieces,
on bounded geometry facts of those pieces, and once on RET's 29-cell BSTOP piece (`konnR_mem_walk`:
KONN is its last cell).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.CDprimeStructural
open Tile.Section4.Round3.R5OutBtermLiftJ (Pt dv mv P P_injective nbr_P GoodStep GoodRoute
  routeOK_of_good walk blk blk_sub mv_add getLast_map_append)

/-! ## 1. The reference stock of route C′/D′ -/

/-- The stand-in for RET's KONN (the last RET tile): its `-x` face carries `konn` to `c 0`. -/
def konnTile : PhysicalTile 3 Port := fun d => if d = xm then some .konn else none

/-- The stand-in for the B_GATE tile: its `+y` face receives the gate glue. -/
def gateTile : PhysicalTile 3 Port := fun d => if d = yp then some .dGate else none

/-- A tile of the reference stock: a source role, KONN or the gate. -/
inductive RT
  | role (r : Role)
  | konn
  | gate
  deriving DecidableEq, Fintype

/-- The tile of a reference entry. -/
def tileOf : RT → PhysicalTile 3 Port
  | .role r => sourceFaces r
  | .konn => konnTile
  | .gate => gateTile

/-- The unique receiver of a port. -/
def recvR : Port → RT
  | .konn => .role (.c 0)
  | .cEdge i => .role (.c i.succ)
  | .dEntry => .role .fork
  | .dCont => .role (.cont 0)
  | .dStop => .role .stop
  | .contEdge i => .role (.cont i.succ)
  | .dGate => .gate

/-- The face on which the receiver of a port carries it. -/
def inDir : Port → Direction 3
  | .konn => xp
  | .cEdge i => (cStep i).opposite
  | .dEntry => yp
  | .dCont => zp
  | .dStop => yp
  | .contEdge i => (contStep i).opposite
  | .dGate => yp

/-- The receiver of a port carries it on its receiving face. -/
theorem recv_face (p : Port) : tileOf (recvR p) (inDir p) = some p := by
  cases p with
  | konn => exact c_first
  | cEdge i => exact c_edge_in i
  | dEntry => rfl
  | dCont => exact cont_first
  | dStop => rfl
  | contEdge i => exact cont_edge_in i
  | dGate => rfl

/-- **Every face of the reference stock is the receiving face of its port, or points the
opposite way** (the source paths are serial; the fork's two outputs point opposite to their
receivers' faces). -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | konn =>
    simp only [tileOf, konnTile] at h
    split_ifs at h with he
    cases h
    right; rw [he]; rfl
  | gate =>
    simp only [tileOf, gateTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | role r =>
    cases r with
    | c i =>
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
    | cont i =>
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
    | fork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | stop =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · subst he hp; exact Or.inl ⟨rfl, rfl⟩
      · subst he hp; right; rfl

/-- Unit-strength glue on the source ports. -/
def refPh : GluePhysics Port := ⟨fun _ => 1⟩

/-- The reference stock: every C′/D′ role, the KONN and the gate stand-ins. -/
def refStock : Finset (PhysicalTile 3 Port) := (Finset.univ : Finset RT).image tileOf

theorem tileOf_mem (t : RT) : tileOf t ∈ refStock :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- **The reference system of route C′/D′** (one-tile seed; only its receivers are used). -/
def refSys : System 3 Port :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem refPh refStock konnTile (tileOf_mem .konn)

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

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

/-- **The receivers of a producing face are exactly the port's receiver** (no stock
enumeration: `face_spec` decides every candidate by its face). -/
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

/-! ## 2. The step grammar and the five local pieces -/

/-- The six directions. -/
def dirs : List (Direction 3) := [xp, xm, yp, ym, zp, zm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

/-- An entry `(cell, tile)` placed at shift `s`. -/
def toMove (s : Pt) (x : Pt × RT) : PhysicalMove 3 Port := (P (x.1 + s), tileOf x.2)

/-- The checked step grammar (as `R5OutBtermLiftJ.stepB`, on the C′/D′ roles). -/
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

/-- C′: the thirteen chain cells from `KONN + (-1,0,0)`, then the fork of the station. -/
def headPiece : List (Pt × RT) :=
  (walk (-3, -4, -2) (List.ofFn cStep)).zip (List.ofFn fun i : Fin 13 => RT.role (.c i)) ++
    [((-1, 3, 0), .role .fork)]

/-- One D′ period: the 35 continuation cells from below the fork, then the fork of the next
station west. -/
def perPiece : List (Pt × RT) :=
  (walk (-1, 3, -1) (List.ofFn contStep)).zip (List.ofFn fun i : Fin 35 => RT.role (.cont i)) ++
    [((-33, 3, 0), .role .fork)]

/-- DSTOP. -/
def stopPiece : List (Pt × RT) := [((-1, 2, 0), .role .stop)]

/-- The B_GATE stand-in. -/
def gateEntry : Pt × RT := ((-1, 1, 0), .gate)

/-- KONN, the predecessor of the first C′ cell. -/
def konnC : Pt := (-2, -4, -2)

/-- The writer-reset cell `s` below every fork but the last. -/
def sC : Pt := (-1, 2, 0)

/-- The writer-head cell `c` below the last fork. -/
def cC : Pt := (-1, 3, -1)

/-- The fork cell. -/
def forkC : Pt := (-1, 3, 0)

/-- C′ and the fork of `a_k`, `k ≥ 1`: the fork's stop face is blocked by `s`. -/
theorem head_checked_cont :
    routeB [sC] konnC (headPiece ++ [((-1, 3, -1), .role (.cont 0))]) = true := by
  decide

/-- C′ and the fork of `a_0`: the fork's cont face is blocked by `c`. -/
theorem head_checked_stop :
    routeB [cC] konnC (headPiece ++ [((-1, 2, 0), .role .stop)]) = true := by
  decide

/-- A period into a station `≥ 1`: its fork's stop face is blocked by that station's `s`. -/
theorem per_checked_cont :
    routeB [(-33, 2, 0)] forkC (perPiece ++ [((-33, 3, -1), .role (.cont 0))]) = true := by
  decide

/-- A period into `a_0`: its fork's cont face is blocked by `c`. -/
theorem per_checked_stop :
    routeB [(-33, 3, -1)] forkC (perPiece ++ [((-33, 2, 0), .role .stop)]) = true := by
  decide

/-- DSTOP and the gate. -/
theorem stop_checked : routeB [] forkC (stopPiece ++ [gateEntry]) = true := by
  decide

/-! ## 3. The whole route over entry station `k`

Station `i` has anchor `a_i = sh i = (32 i, 0, 0)`.  The route is C′ and the fork at `a_k`, the
periods at `a_k, …, a_1` (each ending at the fork of the station west of it), DSTOP at `a_0`
and the gate.  The blockers are KONN, `c` at `a_0` and `s` at `a_1 … a_k`. -/

/-- The anchor of station `i`. -/
def sh (i : ℕ) : Pt := (32 * (i : ℤ), 0, 0)

/-- The periods at `a_k, …, a_1`. -/
def persM : ℕ → List (PhysicalMove 3 Port)
  | 0 => []
  | i + 1 => perPiece.map (toMove (sh (i + 1))) ++ persM i

/-- DSTOP and the gate at `a_0`. -/
def tailM : List (PhysicalMove 3 Port) := (stopPiece ++ [gateEntry]).map (toMove (sh 0))

/-- **Route C′/D′ over entry station `k`, ending with the gate** (reference tiles, writer
frame). -/
def routeM (k : ℕ) : List (PhysicalMove 3 Port) :=
  headPiece.map (toMove (sh k)) ++ (persM k ++ tailM)

/-- The blockers: KONN, the writer head `c` at `a_0`, the writer resets `s` at `a_1 … a_k`. -/
def blockersL (k : ℕ) : List Pt :=
  (konnC + sh k) :: (cC + sh 0) :: (List.range k).map fun j => sC + sh (j + 1)

/-- The blocker set. -/
def blockers (k : ℕ) : Finset (Position 3) := ((blockersL k).map P).toFinset

theorem perPiece_cons : perPiece = ((-1, 3, -1), .role (.cont 0)) :: perPiece.tail := rfl

theorem headPiece_cons : headPiece = ((-3, -4, -2), .role (.c 0)) :: headPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-33, y, z), t) = toMove (sh k) ((-1, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem persM_tailM_cons (k : ℕ) : ∃ C, persM k ++ tailM =
    (if k = 0 then toMove (sh 0) ((-1, 2, 0), .role .stop)
      else toMove (sh k) ((-1, 3, -1), .role (.cont 0))) :: C := by
  cases k with
  | zero => exact ⟨[toMove (sh 0) gateEntry], rfl⟩
  | succ k =>
    refine ⟨(perPiece.tail).map (toMove (sh (k + 1))) ++ persM k ++ tailM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), persM]
    conv_lhs => rw [perPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One period in front of a good remainder**: the period at `a_(k+1)`, then the good
remainder behind the fork of `a_k`.  That fork is steered by `s` at `a_k` (`k ≥ 1`) or by `c`
at `a_0` (`k = 0`). -/
theorem good_per_step (k : ℕ) (B : Finset (Position 3))
    (hBs : 1 ≤ k → P (sC + sh k) ∈ B) (hBc : k = 0 → P (cC + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P (forkC + sh k)) (persM k ++ tailM)) :
    GoodRoute refSys B (P (forkC + sh (k + 1)))
      (perPiece.map (toMove (sh (k + 1))) ++ (persM k ++ tailM)) := by
  obtain ⟨C, hC⟩ := persM_tailM_cons k
  rw [hC] at hrest ⊢
  refine R5OutBtermLiftJ.GoodRoute.append _ _ (P (forkC + sh k)) _ _ ?_ hrest
    (by simp [perPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ per_checked_stop
      rw [List.map_append, List.map_singleton, toMove_shift 2 0 _ 0] at h
      rw [if_pos rfl]
      refine R5OutBtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hBc rfl using 2
      simp only [sh, cC]
      ext <;> simp
    · have h := routeB_sound _ (sh (k + 1)) _ _ per_checked_cont
      rw [List.map_append, List.map_singleton, toMove_shift 3 (-1) _ k] at h
      rw [if_neg hk]
      refine R5OutBtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hBs (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh, sC]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [perPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh, forkC]
    congr 1
    ext <;> simp <;> ring

/-- The periods at `a_k, …, a_1`, DSTOP and the gate are a good route behind the fork of `a_k`. -/
theorem good_pers (B : Finset (Position 3)) (hBc : P (cC + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P (sC + sh j) ∈ B) →
      GoodRoute refSys B (P (forkC + sh k)) (persM k ++ tailM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ stop_checked
    exact R5OutBtermLiftJ.GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hBs => by
    rw [persM, List.append_assoc]
    exact good_per_step k B (fun hk => hBs k hk (Nat.le_succ k)) (fun _ => hBc)
      (good_pers B hBc k fun j h1 h2 => hBs j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (k : ℕ) (c : Pt) : P c ∈ blockers k ↔ c ∈ blockersL k := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Route C′/D′ is a good route of the reference system** behind KONN, against the
blockers, for every entry station `k`. -/
theorem good_route (k : ℕ) : GoodRoute refSys (blockers k) (P (konnC + sh k)) (routeM k) := by
  have hBc : P (cC + sh 0) ∈ blockers k := by
    rw [mem_blockers]; simp [blockersL]
  have hBs : ∀ j : ℕ, 1 ≤ j → j ≤ k → P (sC + sh j) ∈ blockers k := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hrest := good_pers (blockers k) hBc k hBs
  obtain ⟨C, hC⟩ := persM_tailM_cons k
  rw [routeM]
  rw [hC] at hrest ⊢
  refine R5OutBtermLiftJ.GoodRoute.append _ _ (P (forkC + sh k)) _ _ ?_ hrest
    (by simp [headPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 0) _ _ head_checked_stop
      rw [List.map_append, List.map_singleton] at h
      rw [if_pos rfl]
      refine R5OutBtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact hBc
    · have h := routeB_sound _ (sh k) _ _ head_checked_cont
      rw [List.map_append, List.map_singleton] at h
      rw [if_neg hk]
      refine R5OutBtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact hBs k (Nat.one_le_iff_ne_zero.mpr hk) le_rfl
  · intro A0 x hx
    rw [headPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

/-! ## 4. Geometry: distinct cells, all off the blockers, for every `k`

Bounded facts of the three local cell lists (`head_geom`, `per_geom`, `tail_geom`: at most 36
cells each) and `x`-bands of the anchors `32 i`.  A period spans `x ∈ [-33, -1]`, one more than
the pitch: it meets the period one station west only at `x = -33` (its last two cells, `z = 0`)
against `x = -1` (the first cont cell, `z = -1`). -/

/-- Local cells of C′ and the fork. -/
def headC : List Pt := headPiece.map Prod.fst
/-- Local cells of a period. -/
def perC : List Pt := perPiece.map Prod.fst
/-- Local cells of DSTOP and the gate. -/
def tailC : List Pt := (stopPiece ++ [gateEntry]).map Prod.fst

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -3 ≤ c.1 ∧ c.1 ≤ -1 ∧ c.2.2 ≤ 0) ∧
    konnC ∉ headC ∧ cC ∉ headC ∧ sC ∉ headC ∧ (∀ c ∈ headC, c ∉ perC) ∧
    (∀ c ∈ headC, c ∉ tailC) := by
  decide

theorem per_geom : perC.Nodup ∧ ∀ c ∈ perC, -33 ≤ c.1 ∧ c.1 ≤ -1 ∧ 3 ≤ c.2.1 ∧ c.2.2 ≤ 0 ∧
    (c.1 = -33 → c.2.2 = 0) ∧ (c.1 = -1 → c.2.2 = -1) := by
  decide

theorem tail_geom : tailC.Nodup ∧ ∀ c ∈ tailC, c.1 = -1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 2 ∧ c.2.2 = 0 := by
  decide

/-- The periods' cells. -/
def persC : ℕ → List Pt
  | 0 => []
  | i + 1 => perC.map (· + sh (i + 1)) ++ persC i

/-- All cells of route C′/D′ over entry station `k`, the gate cell last. -/
def cellsK (k : ℕ) : List Pt := headC.map (· + sh k) ++ (persC k ++ tailC.map (· + sh 0))

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh {c c' : Pt} {k k' : ℕ} (h : c + sh k = c' + sh k') :
    c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h
  exact ⟨by omega, h.2.1, h.2.2⟩

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

/-- Two period cells at anchors `k > j` never meet. -/
theorem per_sep {c c' : Pt} (hc : c ∈ perC) (hc' : c' ∈ perC) {j k : ℕ} (hjk : j < k) :
    c + sh k ≠ c' + sh j := by
  intro h
  obtain ⟨e1, -, e3⟩ := eq_add_sh h
  obtain ⟨b1, b2, -, -, b5, -⟩ := per_geom.2 c hc
  obtain ⟨b1', b2', -, -, -, b6'⟩ := per_geom.2 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have f1 := b5 (by omega)
  have f2 := b6' (by omega)
  omega

/-- A head cell at anchor `k` never meets a period cell at anchor `j ≤ k`. -/
theorem head_per_sep {h c : Pt} (hh : h ∈ headC) (hc : c ∈ perC) {j k : ℕ} (hjk : j ≤ k) :
    h + sh k ≠ c + sh j := by
  intro he
  rcases Nat.lt_or_ge j k with hjk' | hjk'
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨b1, b2, -⟩ := per_geom.2 c hc
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk'
    omega
  · have hjk2 : j = k := le_antisymm hjk hjk'
    subst hjk2
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.1 h hh hc

/-- A head cell never meets a tail cell. -/
theorem head_tail_sep {h t : Pt} (hh : h ∈ headC) (ht : t ∈ tailC) (k : ℕ) :
    h + sh k ≠ t + sh 0 := by
  intro he
  by_cases hk : k = 0
  · subst hk
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.2 h hh ht
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨t1, -⟩ := tail_geom.2 t ht
    have : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    push_cast at e1
    omega

/-- A period cell never meets a tail cell. -/
theorem per_tail_sep {c t : Pt} (hc : c ∈ perC) (ht : t ∈ tailC) (j : ℕ) :
    c + sh j ≠ t + sh 0 := by
  intro he
  obtain ⟨-, e2, -⟩ := eq_add_sh he
  obtain ⟨-, -, b3, -⟩ := per_geom.2 c hc
  obtain ⟨-, -, t3, -⟩ := tail_geom.2 t ht
  omega

theorem persC_nodup : ∀ k, (persC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [persC]
    refine (nodup_shift _ _ per_geom.1).append (persC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_persC hb
    exact per_sep hc hc' (Nat.lt_succ_of_le hj) he

/-- **The route visits distinct cells** (the gate included), for every `k`. -/
theorem cellsK_nodup (k : ℕ) : (cellsK k).Nodup := by
  have hH := nodup_shift _ (sh k) head_geom.1
  have hT := nodup_shift _ (sh 0) tail_geom.1
  have hPT : (persC k ++ tailC.map (· + sh 0)).Nodup := by
    refine (persC_nodup k).append hT ?_
    intro a ha hb
    obtain ⟨j, -, -, c, hc, rfl⟩ := mem_persC ha
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact per_tail_sep hc ht j he.symm
  refine hH.append hPT ?_
  intro a ha hb
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c, hc, he⟩ := mem_persC hb
    exact head_per_sep hh hc hj he
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact head_tail_sep hh ht k he.symm

theorem not_mem_blockersL {c : Pt} {k : ℕ} (h1 : c ≠ konnC + sh k) (h2 : c ≠ cC + sh 0)
    (h3 : ∀ j, j < k → sC + sh (j + 1) ≠ c) : c ∉ blockersL k := by
  simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists,
    not_and]
  exact ⟨h1, h2, h3⟩

/-- **No route cell is a blocker**, for every `k`. -/
theorem cellsK_off (k : ℕ) : ∀ c ∈ cellsK k, c ∉ blockersL k := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun j hj he => ?_)
    · exact head_geom.2.2.1 (add_right_cancel he ▸ hh)
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [cC] at e1 e2 e3
      push_cast at e1
      have hk : (k : ℤ) = 0 := by omega
      have hc0 : h = cC := by
        obtain ⟨x, y, z⟩ := h
        simp only [cC, Prod.mk.injEq]
        simp at e1 e2 e3
        omega
      exact head_geom.2.2.2.1 (hc0 ▸ hh)
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [sC] at e1 e2 e3
      push_cast at e1
      have hj' : (j : ℤ) < k := by exact_mod_cast hj
      have hc0 : h = sC := by
        obtain ⟨x, y, z⟩ := h
        simp only [sC, Prod.mk.injEq]
        simp at e1 e2 e3
        omega
      exact head_geom.2.2.2.2.1 (hc0 ▸ hh)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_persC hc
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := per_geom.2 c0 hc0
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun i hi he => ?_)
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [konnC] at e2
      omega
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [cC] at e1 e2 e3
      push_cast at e1
      have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
      have f := b5 (by omega)
      omega
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [sC] at e2
      omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨t1, t2, t3, t4⟩ := tail_geom.2 t ht
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun i hi he => ?_)
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [konnC] at e2
      omega
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [cC] at e2
      omega
    · obtain ⟨e1, -, -⟩ := eq_add_sh he
      simp only [sC] at e1
      push_cast at e1
      omega

/-- **Route C′/D′ is a checked route of the reference system**: `RouteOK` for the canonical
index, from the blockers occupied, for every entry station `k`. -/
theorem routeOK_ref (k : ℕ) :
    RouteOK refSys (canonicalIndex refSys.tileSet) (blockers k) (routeM k) := by
  refine routeOK_of_good _ _ _ (good_route k) ?_ le_rfl ?_ ?_
  · rw [mem_blockers]; simp [blockersL]
  · rw [routeM_fst]
    exact (cellsK_nodup k).map P_injective
  · intro mv hmv hB
    have : mv.1 ∈ (routeM k).map Prod.fst := List.mem_map_of_mem hmv
    rw [routeM_fst] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
    rw [← hce, mem_blockers] at hB
    exact cellsK_off k c hc hB

/-! ## 5. Transport under a position map that may turn, and regional forced routes -/

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

/-- Relocate a move's cell by `ρ` and rename its tile by `f`. -/
def mapM (ρ : Position 3 → Position 3) (f : PhysicalTile 3 La → PhysicalTile 3 L')
    (m : PhysicalMove 3 La) : PhysicalMove 3 L' := (ρ m.1, f m.2)

/-- **One checked step transports** under an injective position map `ρ` that carries
neighbours along the direction map `σ` (a translation, or a quarter turn followed by a
translation), with the receiver law at every face of the placed tile. -/
theorem localStepOK_transportR (S : System 3 La) (index : PortIndex 3 La)
    (hindex : index.checkB S.tileSet = true) (U : System 3 L')
    (ρ : Position 3 → Position 3) (hρ : Function.Injective ρ) (σ : Direction 3 → Direction 3)
    (hσ : Function.Surjective σ) (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile 3 La → PhysicalTile 3 L') (occupied : Finset (Position 3))
    (row : SingletonRow 3 La)
    (hinc : ∀ e, incomingTiles U (f row.current.2) (σ e) =
      (incomingTiles S row.current.2 e).image f)
    (h : LocalStepOK S index occupied row) :
    LocalStepOK U (canonicalIndex U.tileSet) (occupied.image ρ)
      ⟨mapM ρ f row.current, σ row.out, mapM ρ f row.next⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
  have hS := indexedIncoming_eq_incomingTiles S index hindex
  refine ⟨?_, ?_, ?_, ?_⟩
  · show nbr (ρ row.current.1) (σ row.out) = ρ row.next.1
    rw [← hstep, h1]
  · intro hmem
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hmem
    exact h2 (hρ hae ▸ ha)
  · show indexedIncoming U _ (f row.current.2) (σ row.out) = {f row.next.2}
    rw [hU, hinc, ← hS, h3, Finset.image_singleton]
  · intro e' he'
    obtain ⟨e, rfl⟩ := hσ e'
    have hne : e ≠ row.out := fun h' => he' (by rw [h'])
    rcases h4 e hne with hocc | hempty
    · left
      show nbr (ρ row.current.1) (σ e) ∈ occupied.image ρ
      rw [← hstep]
      exact Finset.mem_image_of_mem ρ hocc
    · right
      show indexedIncoming U _ (f row.current.2) (σ e) = ∅
      rw [hU, hinc, ← hS, hempty, Finset.image_empty]

/-- **A checked route transports** under `(ρ, σ, f)`, the receiver law required at the
producing tiles (all but the exit). -/
theorem routeOK_transportR (S : System 3 La) (index : PortIndex 3 La)
    (hindex : index.checkB S.tileSet = true) (U : System 3 L')
    (ρ : Position 3 → Position 3) (hρ : Function.Injective ρ) (σ : Direction 3 → Direction 3)
    (hσ : Function.Surjective σ) (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile 3 La → PhysicalTile 3 L') :
    ∀ (route : List (PhysicalMove 3 La)) (occupied : Finset (Position 3)),
      (∀ m ∈ route.dropLast, ∀ e, incomingTiles U (f m.2) (σ e) =
        (incomingTiles S m.2 e).image f) →
      RouteOK S index occupied route →
      RouteOK U (canonicalIndex U.tileSet) (occupied.image ρ) (route.map (mapM ρ f))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, h => by
      obtain ⟨⟨out, hst⟩, hrest⟩ := h
      have hmem : current ∈ (current :: next :: rest).dropLast := by
        simp [List.dropLast_cons_cons]
      refine ⟨⟨σ out, localStepOK_transportR S index hindex U ρ hρ σ hσ hstep f occupied
        ⟨current, out, next⟩ (hinc current hmem) hst⟩, ?_⟩
      have heq : insert (ρ current.1) (occupied.image ρ) =
          (insert current.1 occupied).image ρ :=
        (Finset.image_insert ρ current.1 occupied).symm
      show RouteOK U _ (insert (ρ current.1) (occupied.image ρ)) ((next :: rest).map (mapM ρ f))
      rw [heq]
      exact routeOK_transportR S index hindex U ρ hρ σ hσ hstep f (next :: rest)
        (insert current.1 occupied)
        (fun m hm => hinc m (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hm))
        hrest
open Tile.Section4.Round3.R5CheckedPieceJ (LF)

open Tile.Section4.Round3.PassDriverChoice (Entry)

theorem entry_moves_none (m : PhysicalMove 3 L') :
    Entry.moves ((m, none) : Entry 3 L') = {m} := by
  simp [Entry.moves, Entry.tiles]

end Transport

/-! ## 6. The J-form: route C′/D′ in a joint system, in any affine frame -/

section Joint

variable {L' : Type} [DecidableEq L']
open Tile.Section4.Round3.R5CheckedPieceJ (LF)

open Tile.Section4.Round3.PassDriverChoice (Entry)

/-- **The receiver law of route C′/D′ in a joint system `U`**, in a frame whose faces are
turned by `σ`: temperature one, and every face of every renamed C′/D′ role has, in `U`,
exactly the renamed reference receivers.  (The stand-ins KONN and gate are not constrained:
they never produce a route step; `f` maps them to RET's KONN and the B_GATE tile of `U`.)
In particular the gate face of DSTOP has exactly one receiver, `f gateTile`. -/
structure CdLaw (f : PhysicalTile 3 Port → PhysicalTile 3 L') (σ : Direction 3 → Direction 3)
    (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the C′/D′ roles. -/
  recv : ∀ (r : Role) (e : Direction 3),
    incomingTiles U (f (sourceFaces r)) (σ e) = (incomingTiles refSys (sourceFaces r) e).image f

/-- **Non-vacuity**: the reference system obeys its own law in the untransformed frame. -/
theorem cdLaw_ref : CdLaw id id refSys := ⟨rfl, fun r e => by simp⟩

/-- The route without the gate. -/
def bodyM (k : ℕ) : List (PhysicalMove 3 Port) :=
  headPiece.map (toMove (sh k)) ++ (persM k ++ stopPiece.map (toMove (sh 0)))

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

/-- Role entries. -/
def isRole : RT → Bool
  | .role _ => true
  | _ => false

theorem isRole_iff {t : RT} (h : isRole t = true) : ∃ r, t = .role r := by
  cases t with
  | role r => exact ⟨r, rfl⟩
  | konn => simp [isRole] at h
  | gate => simp [isRole] at h

theorem pieces_role : (headPiece.all fun x => isRole x.2) = true ∧
    (perPiece.all fun x => isRole x.2) = true ∧ (stopPiece.all fun x => isRole x.2) = true := by
  decide

theorem role_of_piece {l : List (Pt × RT)} (h : (l.all fun x => isRole x.2) = true) (s : Pt) :
    ∀ mv ∈ l.map (toMove s), ∃ r, mv.2 = sourceFaces r := by
  intro mv hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := isRole_iff (List.all_eq_true.mp h x hx)
  exact ⟨r, by simp [toMove, hr, tileOf]⟩

theorem persM_role : ∀ k, ∀ mv ∈ persM k, ∃ r, mv.2 = sourceFaces r
  | 0, mv, h => by simp [persM] at h
  | k + 1, mv, h => by
    rw [persM, List.mem_append] at h
    rcases h with h | h
    · exact role_of_piece pieces_role.2.1 _ mv h
    · exact persM_role k mv h

theorem bodyM_role (k : ℕ) : ∀ mv ∈ bodyM k, ∃ r, mv.2 = sourceFaces r := by
  intro mv h
  simp only [bodyM, List.mem_append] at h
  rcases h with h | h | h
  · exact role_of_piece pieces_role.1 _ mv h
  · exact persM_role k mv h
  · exact role_of_piece pieces_role.2.2 _ mv h

/-- **The C′/D′ walk in `U`** at the frame `ρ` (entry station `k`), without the gate. -/
def routeJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3)
    (k : ℕ) : List (PhysicalMove 3 L') := (bodyM k).map (mapM ρ f)

/-- The renamed B_GATE move at `a_0 + (-1, 1, 0)` (the exit of the walk). -/
def gateJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3) :
    PhysicalMove 3 L' := mapM ρ f (toMove (sh 0) gateEntry)

/-- The first C′ move in `U` (`c 0` at `a_k + (-3, -4, -2)`). -/
def cdFirstJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3)
    (k : ℕ) : PhysicalMove 3 L' := mapM ρ f (toMove (sh k) ((-3, -4, -2), .role (.c 0)))

/-- **The native C′/D′ schedule**: the walk as declared entries (no alternatives). -/
def cdSchedJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3)
    (k : ℕ) : List (Entry 3 L') := (routeJ f ρ k).map fun m => (m, none)

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

theorem routeJ_headD (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k).headD (gateJ f ρ) = cdFirstJ f ρ k := by
  simp only [routeJ, bodyM]
  conv_lhs => rw [headPiece_cons]
  rfl

/-- **The checked C′/D′ route in `U`**: reference `RouteOK`, carried by `(ρ, σ, f)`. -/
theorem routeOK_J {f : PhysicalTile 3 Port → PhysicalTile 3 L'} {σ : Direction 3 → Direction 3}
    {U : System 3 L'} (hL : CdLaw f σ U) (ρ : Position 3 → Position 3)
    (hρ : Function.Injective ρ) (hσ : Function.Surjective σ)
    (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e)) (k : ℕ) :
    RouteOK U (canonicalIndex U.tileSet) ((blockers k).image ρ) (routeJ f ρ k ++ [gateJ f ρ]) := by
  rw [routeJ_append]
  refine routeOK_transportR refSys (canonicalIndex refSys.tileSet) (canonicalIndex_checkB _) U ρ
    hρ σ hσ hstep f (routeM k) (blockers k) ?_ (routeOK_ref k)
  intro mv hmv e
  rw [routeM_eq, List.dropLast_concat] at hmv
  obtain ⟨r, hr⟩ := bodyM_role k mv hmv
  rw [hr]
  exact hL.recv r e

end Joint

/-! ## 7. The seam into SELECT, in any C′/D′ frame

The SELECT row of argument `a` reads the header `(true, false)` then the word `w = a.word`; its
first station has source origin `origin |w| = (-32 |w|, 0, 0)`, first move `(-1, 1, 1)` (the
LU) and parent `(-1, 1, 0)`.  The C′/D′ gate sits at `a_0 + (-1, 1, 0)` and launches on `+z`.
The seam needs exactly two coherence equations of the C′/D′ frame `ρ` with the transported row
`drvJ D b a`: the gate's `+z` neighbour `ρ (-1,1,1)` is SELECT's first cell (`hlaunch`), and the
gate cell `ρ (-1,1,0)` is SELECT's parent cell (`hparent`). -/

noncomputable section

section Native

open Tile.Simulation Tile.Blocks
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.Round3.PassDriverChoice (Entry)
open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

theorem add_sh_zero (c : Pt) : c + sh 0 = c := by
  obtain ⟨x, y, z⟩ := c
  simp [sh]

theorem cellsK_z (k : ℕ) : ∀ c ∈ cellsK k, c.2.2 ≤ 0 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.2
    obtain ⟨x, y, z⟩ := h
    simpa [sh] using this
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.2.2.1
    obtain ⟨x, y, z⟩ := c0
    simpa [sh] using this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

theorem nbr_gate_zp : nbr (P (((-1, 1, 0) : Pt) + sh 0)) zp = P (-1, 1, 1) := by
  rw [nbr_P]
  congr 1

theorem nbr_gate_yp : nbr (P (((-1, 1, 0) : Pt) + sh 0)) yp = P (((-1, 2, 0) : Pt) + sh 0) := by
  rw [nbr_P]
  congr 1

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

/-- The native C′/D′ schedule followed by the B_GATE entry. -/
def cdFullJ (f : PhysicalTile 3 Port → PhysicalTile 3 String) (ρ : Position 3 → Position 3)
    (k : ℕ) : List (Entry 3 String) :=
  cdSchedJ f ρ k ++ [(gateJ f ρ, none)]

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

theorem cells_cdFull (f : PhysicalTile 3 Port → PhysicalTile 3 String)
    (ρ : Position 3 → Position 3) (k : ℕ) :
    ∀ c ∈ cellsK k, ρ (P c) ∈ PassDriverChoice.cells (cdFullJ f ρ k) := by
  intro c hc
  have h := routeJ_cells f ρ k
  have hm : ρ (P c) ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst := by
    rw [h]; exact List.mem_map_of_mem (f := fun c => ρ (P c)) hc
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hm
  simp only [PassDriverChoice.cells, List.mem_toFinset, List.mem_map]
  rcases List.mem_append.mp hm with hm | hm
  · exact ⟨(m, none), List.mem_append_left _ (List.mem_map_of_mem hm), he⟩
  · rw [List.mem_singleton] at hm
    subst hm
    exact ⟨(gateJ f ρ, none), List.mem_append_right _ (by simp), he⟩

/-! ### The SELECT-native frame `rhoCd`

`rhoCd D b a = rhoSel D b a.d ∘ translate (origin |w|) ∘ translate a.u`: the C′/D′ anchor `a_0`
at SELECT's first station, placed by SELECT's own affine map.  Both coherence equations hold
(`launch_eq_first`, `gate_eq_parent`). -/

/-! ## 8. Consuming RET's exit: the C′/D′ frame of the native RET run

`R5RetNativeJ` ends in `RetExitN D frame b s n m V fin` (claim side `s`, `n + 1` bit anchors,
`m + 1` row anchors; frame `frameN D frame b s n m = retFrame (centre b) frame s n m`, spelling
`fN frame s`): the RET walk placed, inside `V` the only attachment the transported `cprimeIn` at
RET-frame `KONN + (-1,0,0) = (-3,-4,12)`.  The C′/D′ frame of entry station `k` is the RET frame
shifted by `cdOff k = (-32 k, 0, 14)` (`R5NativeRetLaunch.cd_entry_position`: C′/D′ station
`k` of the writer frame sits at RET's `retBase`, `k = C - M`): C′/D′ `a_k + (-3,-4,-2)` is
RET's `(-3,-4,12)`, C′/D′ KONN `a_k + (-2,-4,-2)` is RET's last BSTOP tile `(-2,-4,12)`. -/

open Tile.Section4.Round3.PassDriverReturnGenerated (inventoryTileAt cprimeIn bstopT)

/-- The shift from the C′/D′ writer frame of entry station `k` to the RET frame. -/
def cdOff (k : ℕ) : Position 3 := ![-(32 * (k : ℤ)), 0, 14]

/-- RET's KONN: the last BSTOP tile, at `(-2, -4, 12)` of the RET frame. -/
def konnR : PassDriverReturnGenerated.Entry := ((-2), (-4), 12, 299)

theorem konnR_mem_walk (n m : ℕ) : konnR ∈ PassDriverReturn.walk n m :=
  List.mem_append_right _ (by decide)

theorem cdOff_konn (k : ℕ) :
    Position.translate (cdOff k) (P (konnC + sh k)) =
      PassDriverReturnGenerated.cellPos konnR.cell := by
  funext i
  fin_cases i <;> simp [Position.translate, cdOff, P, konnC, sh, konnR,
    PassDriverReturnGenerated.cellPos, PassDriverReturnGenerated.pos,
    PassDriverReturnGenerated.Entry.cell]

theorem cdOff_first (k : ℕ) :
    Position.translate (cdOff k) (P (((-3, -4, -2) : Pt) + sh k)) =
      PassDriverReturnGenerated.cellPos cprimeIn.cell := by
  funext i
  fin_cases i <;> simp [Position.translate, cdOff, P, sh, cprimeIn,
    PassDriverReturnGenerated.cellPos, PassDriverReturnGenerated.pos,
    PassDriverReturnGenerated.Entry.cell]

/-! ## 9. The composite selected pass with SELECT's regional entry

`RetCdRun.run` (`R5FamNativeSelected`) ends in `freeCut (cutJ D b a)`, whose
`PassCut.frontier` asks the **global** enabled frontier to be the SELECT launch; a run inside
one block's window cannot give that while any other job has an enabled move.  The composite
run only needs the regional cut: `composite_regional` is `R5FamNativeSelected.runSel` with
`regionalRunJ_of_cut`, for any prefix `L` (RET, C′/D′, B_GATE), however `L` is indexed. -/

end Native

end

#print axioms routeOK_ref
end Tile.Section4.Round3.R5CdNativeJ
