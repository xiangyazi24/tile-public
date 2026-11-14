/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AttributionSlots2
public import Tile.Section4.Round3.R5NativeSeedCerts
public import Tile.Section4.Round3.R5NativeRetLaunch
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.U4.ReturnSideStructural
public import Tile.Section4.Round3.R5CheckedPieceJ
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.PassDriverTRVRouteGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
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
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Data.Multiset.Filter
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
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
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Tactic.Abel
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Order.RelIso.Basic
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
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
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Finset.Option
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Core

@[expose] public section


/-!
# The native RET run: the RET half of `R5FamNativeSelected.RetCdRun.run`

`PassDriverReturn.ret_forced` is the winner return on the **source** RET stock: from the entry
cut `RetCut` (claim and readers occupied, walk and C′ entry vacant, the first RET_START tile the
only move) it is one forced prefix of length `50(n+1)+53(m+1)+61` (`walk n m`) ending with the
C′ input `cprimeIn` the only move.  This file transports it to an arbitrary joint system `U`
through an affine grid frame and a tile renaming, as a **regional declared run**
(`RegionalDeclRun`, the run form of the selected slot), and instantiates it in the native frame of
block `b` (claim at the centre, RET_START above it), for every frame and every claim side.

## Proof architecture

1. **Engine** (§1, any system): `route_regionalDecl` — a checked forced route (`RouteOK`, cut
   `RouteCut`) whose first move is the only attachment inside a window `V` runs as a
   `RegionalDeclRun V` of its moves (no alternatives) and ends with its exit the only attachment
   inside `V`.  The regional twin of `route_forcedPrefix_handoff` (the induction of
   `R5CheckedPieceJ.route_pendingR` with no pending moves, producing the declared-run type).
2. **Reference system** (§2): `refRet`, the RET stock at temperature one (one-tile seed, the
   pattern of `TravelTdnJ.refSys`).  `walk_routeOK` is the whole-stock route certificate there.
   `walk_row`: every walk entry's stock row is a row of one of the seven templates (`retRows`).
3. **Receiver law and J-form** (§3): `RetLaw σ f U X` — temperature one, and on every face `e`
   outside the exception set `X` of every template tile `t`, the receivers in `U` of the face
   `σ e` of `f t` are the `f`-images of the reference receivers.  `RetXSafe X`: every exception
   face of a walk tile faces a blocker.  `retLaw_ref`/`retXSafe_bot`: the reference system obeys
   its own law (non-vacuity).  `ret_regionalJ`: for every `n m`, every affine frame `Fr` with
   direction map `σ`, every window `V` containing the frame image of the walk, from
   `RetEntryJ` (frame images of the blockers occupied, of the walk and C′ entry vacant, the first
   move the only attachment in `V`) the transported walk is a `RegionalDeclRun V`, ending in
   `RetExitJ` (every walk cell carries its transported tile, the blockers stay occupied, and the
   transported C′ input is the only attachment in `V`).  Transport by
   `R5RotationJ.routeOK_mapTilesRX` (rotate-and-rename off `X`).
4. **A genuine instance** (§4): `ret_regionalJ_N1M1` — in the seeded system of
   `PassDriverReturnInstance` (claim and blank readers, `(n,m) = (1,1)`), with the identity frame
   and window `Set.univ`, all hypotheses hold (`RetCut` gives `RetEntryJ`).
5. **The native frame** (§5): `retFrame c frame s n m` — the affine frame sending the source claim
   cell `a_n + (49,39,0)` to `c` with linear part the two quarter turns of the claim side `s` and
   the frozen frame (`rotP`, direction map `rotD`); `fN frame s` — the native spelling of a RET
   tile as installed: the frame-zero repair name (`ReturnStructural.repairName`), the side image
   (`ReturnSideStructural.sideTile s` for `s ≠ 0`, the installed `sideFamily`; unchanged for
   `s = 0`, the installed `retFamily`), the frozen frame (`FrozenFrames.tile frame`).
   `fN_face`: the face `rotD frame s e` of `fN frame s t` is the renamed face `e` of `t`, so
   `rotD` is the direction map the native stock realizes.  `retFrame_claim` (the claim cell goes
   to the centre), `retFrame_start` (RET_START's first cell goes to the cell above the centre).
6. **The native RET run** (§6): `retNative D frame b s n m` (the schedule; `retNative_head`: its
   first entry is the native RET_START move at `vcell b zp`, `retNative_first_cell`: the cell
   above the centre is a cell of it; `walk_mem_cells`, `first_of_prefix`: the `hV` premise and
   the `first` field for any `retcd = retNative ++ L`); `retNative_run`: from `retEntry` (the
   selected slot's entry), the claim side `s` at the centre, the spelling seam `StartSeam`
   (carried: it is an equation of literal strings through `String.replace`, which the kernel
   does not reduce, so `decide` cannot check it), and the RET residue
   `RetResidue` (readers occupied, the rest of the walk and the C′ entry vacant, nothing else
   attachable inside `V`), the regional run to the **C′-input exit cut** `RetExitN`.  The first
   move's enabledness is not assumed: it is `R5NativeRetLaunch.start_attach_iff_vacant`.
7. **`RetCdRun` side obstruction** (§7): `retcd_head_serves` — any `RetCdRun` must offer, at
   the first entry of `retcd b a`, the native RET_START of *every* claim side that occurs at a
   producible entry state; `startTile_injective`; `retcd_three_sides_false`: three pairwise
   distinct such sides contradict the entry having at most two tiles.  So `RetCdRun.retcd b a`
   must be indexed by the claim side (and by the probe dimensions `n m`), not by `(b, a)` alone.

## Carried (exactly)

* `RetLaw (rotD frame s) (fN frame s) D.simulator X` and `RetXSafe X` — the native receiver law
  of the RET walker tiles (one law per frame and side, independent of block and `n m`); with
  `X = ⊥` the safety is free (`retXSafe_bot`).
* `StartSeam frame s` — the spelling equation `fN frame s (RET_START head) = startTile frame s`.
* `RetResidue` — readers occupied, walk and C′ entry vacant, nothing but RET_START attachable
  inside `V`, at the claim state.  Not derivable from `retEntry`: `retEntry` mentions only the
  claim and the cell above it, while `ret_forced`'s route certificate reads the probe rulers.

No `sorry`, `axiom` or `native_decide`; the only `decide` is `0 < stockCount` for the
reference seed; four-element `Fin` case splits are closed by `rfl`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5RetNativeJ

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice (Entry)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)

/-! ## 1. Engine: a checked forced route is a regional declared run -/

section Engine

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- A singleton regional frontier is the frontier of a forced entry. -/
theorem lf_entry {V : Set (Position 3)} {st : U.State} {m : PhysicalMove 3 L'}
    (h : LF U V st {m}) :
    (⟨V, Entry.moves ((m, none) : Entry 3 L')⟩ : LocalFrontier U).Holds st := by
  intro p hp t
  rw [Entry.moves_none]
  exact h p hp t

end Engine

/-! ## 2. The reference RET system and the walk's rows -/

section Source

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn

/-- **The RET reference system**: the RET stock and physics at temperature one (one-tile seed;
the seed is irrelevant to receivers and route certificates). -/
def refRet : System 3 Label :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem physics tileSet (inventoryTileAt 0)
    (inventoryTileAt_mem 0 (by decide))

theorem refRet_tileSet : refRet.tileSet = tileSet := rfl
theorem refRet_glue : refRet.glue = physics := rfl

/-- The stock rows of the seven RET templates (start, first AIN/fork, A period, ASTOP, first
BIN/fork, B period, BSTOP). -/
def retRows : List ℕ :=
  (startT ++ ainFork ++ aPeriod ++ astopT ++ binFork ++ bPeriod ++ bstopT).map Entry.row

theorem row_atL {v : Cell} {L : List Entry} {en : Entry} (h : en ∈ atL v L) :
    ∃ e0 ∈ L, en.row = e0.row := by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
  exact ⟨e0, he0, rfl⟩

theorem row_aTail (m : ℕ) : ∀ k, ∀ en ∈ aTail m k, ∃ e0 ∈ aPeriod, en.row = e0.row
  | 0, en, h => by simp [aTail] at h
  | k + 1, en, h => by
      rw [aTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_aTail m k en h

theorem row_bTail : ∀ k, ∀ en ∈ bTail k, ∃ e0 ∈ bPeriod, en.row = e0.row
  | 0, en, h => by simp [bTail] at h
  | k + 1, en, h => by
      rw [bTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_bTail k en h

/-- **Every walk entry's stock row is a template row.** -/
theorem walk_row (n m : ℕ) (en : Entry) (h : en ∈ walk n m) : en.row ∈ retRows := by
  have key : ∃ e0, (e0 ∈ startT ∨ e0 ∈ ainFork ∨ e0 ∈ aPeriod ∨ e0 ∈ astopT ∨ e0 ∈ binFork ∨
      e0 ∈ bPeriod ∨ e0 ∈ bstopT) ∧ en.row = e0.row := by
    simp only [walk, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inl h0, hr⟩
      · exact ⟨e0, Or.inr (Or.inl h0), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_aTail m n en h
      exact ⟨e0, Or.inr (Or.inr (Or.inl he0)), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inl h0))), hr⟩
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_bTail m en h
      exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he0))))), hr⟩
    · exact ⟨en, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))), rfl⟩
  obtain ⟨e0, h0, hr⟩ := key
  rw [hr, retRows, List.mem_map]
  refine ⟨e0, ?_, rfl⟩
  simp only [List.mem_append]
  tauto

/-- The walk followed by the C′ input, as moves. -/
def retRoute (n m : ℕ) : List (Position 3 × PhysicalTile) := mv (walk n m) ++ [decodeEntry cprimeIn]

/-- The certificate of the walk in the reference system. -/
theorem retRoute_ok (n m : ℕ) : RouteOK refRet portIndex (blockerSet n m) (retRoute n m) :=
  walk_routeOK refRet rfl n m

end Source

/-! ## 3. The receiver law and the J-form of the winner return -/

section JForm

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)

variable {L' : Type} [DecidableEq L']

/-- **The receiver law of the RET walker in a joint system `U`** through the direction map `σ`
and the renaming `f`: temperature one, and on every non-exception face `e` of every template
tile `t`, the receivers in `U` of the face `σ e` of `f t` are the `f`-images of the reference
receivers of the face `e` of `t`. -/
structure RetLaw (σ : Direction 3 → Direction 3) (f : PhysicalTile → PhysicalTile 3 L')
    (U : System 3 L') (X : PhysicalTile → Direction 3 → Prop) : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law off the exception faces. -/
  recv : ∀ r ∈ retRows, ∀ e, ¬ X (inventoryTileAt r) e →
    incomingTiles U (f (inventoryTileAt r)) (σ e) =
      (incomingTiles refRet (inventoryTileAt r) e).image f

/-- **Exception safety**: an exception face of a walk tile faces a blocker. -/
structure RetXSafe (X : PhysicalTile → Direction 3 → Prop) : Prop where
  /-- Every exception face of a placed walk tile points at a blocker cell. -/
  safe : ∀ n m, ∀ en ∈ walk n m, ∀ e, X (inventoryTileAt en.row) e →
    nbr (cellPos en.cell) e ∈ blockerSet n m

/-- The identity frame. -/
def idFrame : AffineFrame where
  ρ := id
  σ := id
  L := id
  inj := Function.injective_id
  surj := Function.surjective_id
  step _ _ := rfl
  lin _ _ := rfl

/-- **Non-vacuity of the law**: the reference system obeys it with the identity renaming and no
exception faces. -/
theorem retLaw_ref : RetLaw id id refRet (fun _ _ => False) :=
  ⟨rfl, fun _ _ _ _ => by simp⟩

/-- The empty exception set is safe. -/
theorem retXSafe_bot : RetXSafe (fun _ _ => False) := ⟨fun _ _ _ _ _ h => h.elim⟩

/-- Any system with the RET stock and physics at temperature one obeys the law with the
identity. -/
theorem retLaw_of_stock (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hglue : S.glue = physics) (hτ : S.temperature = 1) :
    RetLaw id id S (fun _ _ => False) := by
  refine ⟨hτ, fun r _ e _ => ?_⟩
  simp only [id, Finset.image_id]
  unfold incomingTiles
  rw [hstock, hglue]
  rfl

/-- The transported walk (as moves). -/
def schedR (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L') (n m : ℕ) :
    List (PhysicalMove 3 L') :=
  (mv (walk n m)).map (mapMoveR Fr.ρ f)

/-- **The transported RET schedule** (forced entries, no alternatives). -/
def retSched (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L') (n m : ℕ) :
    List (Entry 3 L') :=
  (schedR Fr f n m).map fun m => ((m, none) : Entry 3 L')

/-- The transported C′ input move. -/
def exitR (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L') : PhysicalMove 3 L' :=
  mapMoveR Fr.ρ f (decodeEntry cprimeIn)

/-- The transported first RET_START move. -/
def firstR (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L') (n m : ℕ) :
    PhysicalMove 3 L' :=
  mapMoveR Fr.ρ f (decodeEntry (atE (aAnchor m n) startHead))

theorem schedR_headD (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L') (n m : ℕ) :
    (schedR Fr f n m).headD (exitR Fr f) = firstR Fr f n m := by
  rw [schedR, walk_cons' n m]
  rfl

/-- **The RET entry cut in `U`** (the J-form of `RetCut`, frontier regional on `V`). -/
structure RetEntryJ (U : System 3 L') (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L')
    (V : Set (Position 3)) (n m : ℕ) (st : U.State) : Prop where
  /-- The claim and the readers are occupied. -/
  blocked : ∀ c ∈ blockers n m, ¬ Configuration.Vacant st.1 (Fr.ρ (cellPos c))
  /-- The walk and the C′ entry are vacant. -/
  vacant : ∀ en ∈ walk n m ++ [cprimeIn], Configuration.Vacant st.1 (Fr.ρ (cellPos en.cell))
  /-- Inside `V` the only attachment is RET_START's first tile. -/
  frontier : LF U V st {firstR Fr f n m}

/-- **The C′-input exit cut** (the J-form of `ret_forced`'s endpoint): every walk cell carries its
transported tile, the claim and the readers are still occupied, and inside `V` the only
attachment is the transported C′ input. -/
structure RetExitJ (U : System 3 L') (Fr : AffineFrame) (f : PhysicalTile → PhysicalTile 3 L')
    (V : Set (Position 3)) (n m : ℕ) (fin : U.State) : Prop where
  /-- The walk is placed with its transported tiles. -/
  tiles : ∀ en ∈ walk n m, fin.1 (Fr.ρ (cellPos en.cell)) = some (f (inventoryTileAt en.row))
  /-- The claim and the readers stay occupied. -/
  blocked : ∀ c ∈ blockers n m, ¬ Configuration.Vacant fin.1 (Fr.ρ (cellPos c))
  /-- Inside `V` the only attachment is the C′ input. -/
  frontier : LF U V fin {exitR Fr f}

end JForm

/-! ## 4. A genuine instance: the seeded RET system of `PassDriverReturnInstance` -/

section Instance

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.PassDriverReturnInstance

/-- `RetCut` (global frontier) gives the regional entry cut with the identity frame, any window. -/
theorem retEntryJ_of_retCut {S : System 3 Label} {st : S.State} {n m : ℕ} (h : RetCut S st n m)
    (V : Set (Position 3)) : RetEntryJ S idFrame id V n m st where
  blocked c hc := h.blocked c hc
  vacant en hen := h.vacant en hen
  frontier := by
    obtain ⟨F, hF⟩ := h.frontier
    intro q _ t
    rw [← (F.exact q t)]
    show (q, t) ∈ F.moves ↔ _
    rw [hF]
    rfl

end Instance

/-! ## 5. The native frame of block `b` and the native spelling -/

section Frame

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.QT (rhoPow)
open Tile.Section4.U4 (Race55Source.zp)

/-- The linear part of the native RET frame: the quarter turn of the claim side `s`, then the
quarter turn of the frozen frame. -/
def rotP (frame s : Fin 4) (p : Position 3) : Position 3 :=
  (rhoPow frame.val).rotatePosition ((rhoPow s.val).rotatePosition p)

/-- The direction map of the native RET frame. -/
def rotD (frame s : Fin 4) (e : Direction 3) : Direction 3 :=
  (rhoPow frame.val).rotateDirection ((rhoPow s.val).rotateDirection e)

theorem rotP_add (frame s : Fin 4) (p q : Position 3) :
    rotP frame s (p + q) = rotP frame s p + rotP frame s q := by
  simp only [rotP, QuarterTurn.rotatePosition_add]

theorem rotP_injective (frame s : Fin 4) : Function.Injective (rotP frame s) :=
  (QuarterTurn.rotatePosition_injective _).comp (QuarterTurn.rotatePosition_injective _)

theorem rotD_step (frame s : Fin 4) (e : Direction 3) :
    (rotD frame s e).step = rotP frame s e.step := by
  simp only [rotD, rotP, QuarterTurn.rotateDirection_step]

/-- The source claim cell `a_n + (49, 39, 0)`. -/
def claimPos (n m : ℕ) : Position 3 := cellPos (addCell (aAnchor m n) claimCell)

/-- **The native RET frame** of a claim at cell `c`, side `s`, frozen frame `frame`, for
`n + 1` bit anchors and `m + 1` row anchors: `p ↦ c + R (p - claimPos)` with `R = rotP`. -/
def retFrame (c : Position 3) (frame s : Fin 4) (n m : ℕ) : AffineFrame where
  ρ p := Position.translate c (rotP frame s p - rotP frame s (claimPos n m))
  σ := rotD frame s
  L := rotP frame s
  inj p q h := by
    simp only [Position.translate] at h
    exact rotP_injective frame s (by simpa using h)
  surj d := ⟨(rhoPow s.val).inverse.rotateDirection ((rhoPow frame.val).inverse.rotateDirection d),
    by simp only [rotD, QuarterTurn.rotateDirection_inverse_right]⟩
  step p e := by
    simp only [nbr, Position.translate, rotD_step, rotP_add]
    abel
  lin v p := by
    simp only [Position.translate, rotP_add]
    abel

theorem rotP_zstep (frame s : Fin 4) : rotP frame s (Direction.step Race55Source.zp) =
    Direction.step Race55Source.zp := by
  fin_cases frame <;> fin_cases s <;> funext i <;> fin_cases i <;> rfl

/-- **The claim cell goes to the claim's native cell.** -/
theorem retFrame_claim (c : Position 3) (frame s : Fin 4) (n m : ℕ) :
    (retFrame c frame s n m).ρ (claimPos n m) = c := by
  show Position.translate c _ = c
  simp [Position.translate]

/-- The first RET_START cell is the claim cell plus `+z`. -/
theorem startPos_eq (n m : ℕ) :
    cellPos (atE (aAnchor m n) startHead).cell =
      Position.translate (Direction.step Race55Source.zp) (claimPos n m) := by
  funext i
  fin_cases i <;> simp [claimPos, atE, Entry.cell, addCell, aAnchor, startHead, startT, claimCell,
    claimEntry, cellPos, Position.translate, pos, Race55Source.zp, Direction.step,
    AxisSign.coefficient]

/-- **RET_START's first cell goes to the cell above the claim** (for every frame and side: the
quarter turns fix `+z`). -/
theorem retFrame_start (c : Position 3) (frame s : Fin 4) (n m : ℕ) :
    (retFrame c frame s n m).ρ (cellPos (atE (aAnchor m n) startHead).cell) =
      Position.translate (Direction.step Race55Source.zp) c := by
  show Position.translate c _ = _
  rw [startPos_eq]
  simp only [Position.translate, rotP_add, rotP_zstep]
  abel

/-- The side image of a frame-zero RET label: side `0` keeps the frame-zero repair label (the
installed `ReturnSideStructural.retFamily`), sides `1, 2, 3` retag it
(`ReturnSideStructural.sideLabel`, the installed `sideFamily`). -/
def sideName (s : Fin 4) (g : String) : String :=
  if s = 0 then g else Tile.Section4.U4.ReturnSideStructural.sideLabel s g

/-- The side image of a frame-zero RET tile (`sideTile s` for `s ≠ 0`, unchanged for `s = 0`,
as installed). -/
def sideImg (s : Fin 4) (t : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String) :
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  if s = 0 then t else Tile.Section4.U4.ReturnSideStructural.sideTile s t

/-- **The native spelling of a RET tile** of side `s` in frame `frame`: the frame-zero repair
name (`ReturnStructural.repairName`), the installed side image, the frozen frame. -/
def fN (frame s : Fin 4) (t : PhysicalTile) : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  Tile.Section4.U4.FrozenFrames.tile frame
    (sideImg s (GlueLift.liftTile Tile.Section4.U4.ReturnStructural.repairName t))

theorem rotateDirection_rhoPow_zero (e : Direction 3) : (rhoPow 0).rotateDirection e = e := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **`rotD` is the direction map of the native spelling**: the face `rotD frame s e` of
`fN frame s t` is the face `e` of `t`, renamed. -/
theorem fN_face (frame s : Fin 4) (t : PhysicalTile) (e : Direction 3) :
    fN frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Section4.U4.FrozenFrames.label frame
        (sideName s (Tile.Section4.U4.ReturnStructural.repairName g))) := by
  by_cases hs : s = 0
  · subst hs
    simp only [fN, sideImg, sideName, if_true, Tile.Section4.U4.FrozenFrames.tile,
      GlueLift.liftTile, rotD]
    change Option.map _ (Option.map _ (t ((rhoPow frame.val).inverse.rotateDirection
      ((rhoPow frame.val).rotateDirection ((rhoPow 0).rotateDirection e))))) = _
    rw [QuarterTurn.rotateDirection_inverse, rotateDirection_rhoPow_zero]
    cases t e <;> rfl
  · simp only [fN, sideImg, sideName, hs, if_false, Tile.Section4.U4.FrozenFrames.tile,
      Tile.Section4.U4.ReturnSideStructural.sideTile, GlueLift.liftTile, rotD]
    change (((t ((rhoPow s.val).inverse.rotateDirection ((rhoPow frame.val).inverse.rotateDirection
        ((rhoPow frame.val).rotateDirection ((rhoPow s.val).rotateDirection e))))).map _).map _).map _ = _
    rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
    cases t e <;> rfl

end Frame

/-! ## 6. The native RET run from the selected slot's entry, to the C′-input exit cut -/

section Native

open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4 (Race55Source.zp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode) (frame : Fin 4)

/-- **The spelling seam**: the native spelling of the source RET_START head is the native start
tile `R5NativeRetLaunch.startTile frame s` (RACE55 role `start 0`, side `s`, frame `frame`). -/
def StartSeam (s : Fin 4) : Prop :=
  fN frame s (inventoryTileAt startHead.row) = R5NativeRetLaunch.startTile frame s

end Native

/-! ## 7. `RetCdRun` must be indexed by the claim side -/

section Side

open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4 (Race55Source.zp Race55Source.zm)

/-- **The native start tile determines the side** (its `-z` face is the claim's launch label,
which the common decoder parses back to the side). -/
theorem startTile_injective (frame : Fin 4) :
    Function.Injective (R5NativeRetLaunch.startTile frame) := by
  have key : ∀ s : Fin 4, (R5NativeRetLaunch.startTile frame s Race55Source.zm).bind
      Tile.Section4.Round3.R5CommonDecoder.RaceClaimSyntax.sideOfLabel = some s := by
    intro s
    have h := R5CommonRaceSourceDecoder.semSide_framedClaim frame s
    rw [R5CommonRaceSourceDecoder.framedClaim_launch] at h
    rw [R5NativeRetLaunch.start_down]
    exact h
  intro a b h
  have ha := key a
  rw [h, key b] at ha
  exact (Option.some.inj ha).symm

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode} {frame : Fin 4}

/-- An entry offers at most two tiles at its cell. -/
theorem entry_tiles_two {e : Entry 3 String} {t : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String}
    (h : t ∈ e.tiles) : t = e.1.2 ∨ e.2 = some t := by
  unfold PassDriverChoice.Entry.tiles at h
  rcases hE : e.2 with _ | u
  · rw [hE] at h
    exact Or.inl (Finset.mem_singleton.mp h)
  · rw [hE] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [Finset.mem_singleton.mp h])

end Side

end Tile.Section4.Round3.R5RetNativeJ

#print axioms Tile.Section4.Round3.R5RetNativeJ.walk_row
#print axioms Tile.Section4.Round3.R5RetNativeJ.retLaw_ref
#print axioms Tile.Section4.Round3.R5RetNativeJ.fN_face
#print axioms Tile.Section4.Round3.R5RetNativeJ.retFrame_start
#print axioms Tile.Section4.Round3.R5RetNativeJ.startTile_injective