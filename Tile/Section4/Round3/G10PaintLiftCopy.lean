/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G10PaintLiftPass
public import Tile.Section4.Round3.G10PaintLiftRaw
public import Tile.Section4.U4.StringReplaceCertificate
import all Init.Data.Repr
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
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
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Prelude
import all Init.Core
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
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
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-!
# G10 paint, LIFT_2 and LIFT_3: the copy passes are bond chains

`LiftCopyR5Family.shearedPass p j mu bits` is the source copy pass `LFT.(j+2)`
in mode `mu` (D/T) at parity `p`: the LIFT_1 stations at the identity state
with the copy spelling (`R5Lift1J.template_copy`), then the LIFT_1 keyed
route of key `D` with the copy spelling and the pass's own launch on the last
tile, one shear of the whole sequence.

* `copy_station_chain`: a copy station with its exit is a chain — the same
  good route `R5Lift1J.good_glob` at `identityState`, spelled by `spellG2`.
* `copyRoute_eq`: the copy route (`setLastLaunch` of the copy-spelled LIFT_1
  route) is the raw local route spelled by `copyBase` (`G10PaintLiftRaw`:
  the raw tiles are clean and carry the launch only on the head's last `+z`
  face), hence its shear is the spelled sheared route (`shear_rawR`) and a
  chain (`G10PaintLiftRoute.route_chain_gen`).
* `copy_pass_eq`, `copy_pass_chain`: **the whole copy pass, then the next
  pass's LU stand-in, is a chain**, for every nonempty word (copy passes are
  always productive, `R5Lift1J.copy_live`).
* `copy_pass_head`, `copyLU_zm_lift3`: the pass starts with the copy LU,
  which receives the previous pass's launch on `-z` (LIFT_1 → LIFT_2 is
  `G10PaintLiftPass.lift1_lift2_bond`; LIFT_2 → LIFT_3 is `lift2_lift3_bond`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control (State step written initial)
open Tile.Section4.U4.LiftLft1R5Shear (shearMoves finalRouteKey setFace)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey routePieceN resetStart)
open Tile.Section4.U4.LiftCopyR5Family (Pass Mode identityState identity_step identity_written
  copySpell copyTile copyStationPiece orderedPass setLastLaunch)
open Tile.Section4.Round3.R5OutBtermLiftJ (P)
open Tile.Section4.Round3.R5Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove
  relabel_relabel ents exitCell exitTile t0Tile routeG good_glob allShapes readerTileL
  liftDriver tx shearMoves_tx lastOf stationPiece_ends final_reset_spell template_copy)
open Tile.Section4.Round3.R5Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32
  routeR TR txR Low shear_app Low_append Low_nil mem_eT_head)
open Tile.Section4.Round3.G10PaintChain
open Tile.Section4.Round3.G10PaintLiftStation (routeG_spelled bondChain_tx tx_exit exitCell_false
  exitCell_true)
open Tile.Section4.Round3.G10PaintLiftRoute (route_chain_gen routeM_relabel routeM_head)
open Tile.Section4.Round3.G10PaintLiftRaw
open Tile.Section4.Round3.G10PaintLiftPass (copyLU tx_zero)

noncomputable section

/-! ## 1. Copy stations -/

theorem translateMove_zero (m : SMove) : translateMove (0 : Position 3) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  simp [Position.translate_apply]

/-- **The copy station is the LIFT_1 local station spelled by `spellG2`.** -/
theorem copy_station_spelled (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (ents p b (written identityState b)).map
        (fun en => (P en.c, relabel (spellG2 j mu ∘ tag p identityState b) en.t)) =
      LiftCopyR5Family.shearedStationPiece p j mu b := by
  have h := template_copy p j mu 0 b
  simp only [liftDriver] at h
  rw [List.map_congr_left (fun m _ => translateMove_zero m), List.map_id',
    List.map_congr_left (fun m _ => translateMove_zero m), List.map_id'] at h
  rw [← h]
  apply List.map_congr_left
  intro en _
  rw [relabel_relabel]

/-- Copy passes are always productive: the identity state has key `D`. -/
theorem identity_key : finalRouteKey identityState = some .D := by decide

/-- **A copy station, with its exit, is a bond chain.** -/
theorem copy_station_chain (p : Parity) (j : Pass) (mu : Mode) (b final : Bool) :
    BondChain (LiftCopyR5Family.shearedStationPiece p j mu b ++
      [(P (exitCell final), relabel (spellG2 j mu) (exitTile p identityState b final))]) := by
  have hlive : final = true → (finalRouteKey (step identityState b)).isSome = true := by
    intro _
    rw [identity_step, identity_key]
    rfl
  have h := goodRoute_bondChain globSys (MoveMap.relabel (spellG2 j mu)) _ _
    (good_glob allShapes p identityState b final hlive)
  have hmap : (routeG p identityState b final).map
      (MoveMap.relabel (G := globSys.glue) (spellG2 j mu)).apply =
      (routeG p identityState b final).map (relabelMove (spellG2 j mu)) := rfl
  rw [hmap, routeG_spelled, copy_station_spelled] at h
  exact h

/-- The reader LU's tag does not depend on the read bit. -/
theorem lu_tag_indep (p : Parity) (b : Bool) :
    relabel (tag p identityState b) (readerTileL false .lu) =
      relabel (tag p identityState false) (readerTileL false .lu) :=
  R5Lift1J.relabel_tag'_cur (R5Lift1J.readerTile_cur false .lu) p identityState b false _ _

/-- The copy station's non-final exit is the copy LU. -/
theorem copy_exit_false (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    relabel (spellG2 j mu) (exitTile p identityState b false) = copyLU p j mu := by
  simp only [exitTile, Bool.false_eq_true, if_false, identity_step, copyLU]

/-- The copy station starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_station_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (LiftCopyR5Family.shearedStationPiece p j mu b).head? = some (P (-1, 1, 1), copyLU p j mu) := by
  obtain ⟨en, hh, hc, ht⟩ := (allShapes p b (written identityState b)).head
  rw [← copy_station_spelled, List.head?_map, hh, Option.map_some, hc, ht, ← relabel_relabel,
    lu_tag_indep]
  rfl

/-- The copy station's final exit: the route stand-in with the copy-spelled
reset label on `-y` only. -/
theorem copy_exit_true (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    relabel (spellG2 j mu) (exitTile p identityState b true) = fun e =>
      if e = ym then some (copySpell j mu (resetStart p .D)) else none := by
  have hs := final_reset_spell p identityState .D identity_key
  funext e
  simp only [exitTile, if_true, identity_step, t0Tile, relabel]
  split_ifs
  · rw [Option.map_some]
    change some (copySpell j mu (spellG (.rdr p identityState .reset))) = _
    rw [hs]
  · rfl

/-! ## 2. The copy station list of a word -/

/-- The sheared copy stations of a word, station `i` at `x = 32 i`. -/
def copyStationsAt (p : Parity) (j : Pass) (mu : Mode) : ℕ → List Bool → List SMove
  | _, [] => []
  | i, b :: w =>
      (LiftCopyR5Family.shearedStationPiece p j mu b).map (tx (32 * (i : ℤ))) ++
        copyStationsAt p j mu (i + 1) w

/-- The source placement of a copy station at `x = 32 i`. -/
def shiftAt (i : ℕ) (m : SMove) : SMove :=
  (pos (m.1 0 + 32 * (i : ℤ)) (m.1 1) (m.1 2), m.2)

theorem shiftAt_eq_tx (i : ℕ) (m : SMove) : shiftAt i m = tx (32 * (i : ℤ)) m := rfl

/-- The unsheared copy stations of a word, as `orderedPass` builds them. -/
def copyStationsRaw (p : Parity) (j : Pass) (mu : Mode) (i : ℕ) (bits : List Bool) :
    List SMove :=
  (bits.zipIdx i).flatMap fun x => (copyStationPiece p j mu x.1).map (shiftAt x.2)

theorem orderedPass_eq (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) :
    orderedPass p j mu bits =
      copyStationsRaw p j mu 0 bits ++
        setLastLaunch ((routePieceN p .D bits.length).map (fun m => (m.1, copyTile j mu m.2)))
          (LiftCopyR5Family.nextLaunch p j mu) := by
  simp only [orderedPass, copyStationsRaw, shiftAt]
  rfl

theorem lastOf_map (φ : SMove → SMove) : ∀ (a : SMove) (A : List SMove),
    lastOf (φ a) (A.map φ) = φ (lastOf a A)
  | _, [] => rfl
  | _, b :: A => lastOf_map φ b A

/-- A copy station at any offset is low (its first and last cells are at `y = 1`). -/
theorem copyStation_low (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (i : ℕ) :
    Low ((copyStationPiece p j mu b).map (shiftAt i)) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p identityState b
  have hc : (copyStationPiece p j mu b).map (shiftAt i) =
      (LiftLft1R5Station.stationPiece p identityState b).map
        (fun m => shiftAt i (m.1, copyTile j mu m.2)) := by
    simp only [copyStationPiece, List.map_map]
    rfl
  rw [hc, h, List.map_cons]
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · cases hb
    simp only [shiftAt, pos]
    simp
    omega
  · cases ha'
    rw [show lastOf (shiftAt i (a.1, copyTile j mu a.2))
        (A.map fun m => shiftAt i (m.1, copyTile j mu m.2)) =
        shiftAt i ((lastOf a A).1, copyTile j mu (lastOf a A).2) from
      lastOf_map (fun m => shiftAt i (m.1, copyTile j mu m.2)) a A]
    simp only [shiftAt, pos]
    simp
    omega

theorem copyStation_head_low (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (i : ℕ) :
    ∀ b' B, (copyStationPiece p j mu b).map (shiftAt i) = b' :: B → b'.1 1 < 13 :=
  (copyStation_low p j mu b i).1

theorem copyStationsRaw_low (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ), Low (copyStationsRaw p j mu i bits)
  | [], _ => Low_nil
  | b :: w, i => by
      rw [copyStationsRaw, List.zipIdx_cons, List.flatMap_cons]
      exact Low_append (copyStation_low p j mu b i) (copyStationsRaw_low p j mu w (i + 1))

/-- **The shear of the copy station list is the sheared station list.** -/
theorem shear_copyStations (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ),
      shearMoves (copyStationsRaw p j mu i bits) = copyStationsAt p j mu i bits
  | [], _ => rfl
  | [b], i => by
      simp only [copyStationsRaw, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, copyStationsAt]
      rw [List.map_congr_left (fun m _ => shiftAt_eq_tx i m), shearMoves_tx]
      rfl
  | b :: b' :: w, i => by
      rw [copyStationsRaw, List.zipIdx_cons, List.flatMap_cons,
        shear_app (copyStation_low p j mu b i), List.map_congr_left (fun m _ => shiftAt_eq_tx i m),
        shearMoves_tx]
      · rw [← copyStationsRaw, shear_copyStations p j mu (b' :: w) (i + 1)]
        rfl
      · intro c C hc
        rw [show ((b' :: w).zipIdx (i + 1)).flatMap
            (fun x => (copyStationPiece p j mu x.1).map (shiftAt x.2)) =
            (copyStationPiece p j mu b').map (shiftAt (i + 1)) ++
              copyStationsRaw p j mu (i + 1 + 1) w from by
          rw [List.zipIdx_cons, List.flatMap_cons]; rfl] at hc
        obtain ⟨a, A, h, ha, -⟩ := stationPiece_ends p identityState b'
        have hc' : (copyStationPiece p j mu b').map (shiftAt (i + 1)) =
            (LiftLft1R5Station.stationPiece p identityState b').map
              (fun m => shiftAt (i + 1) (m.1, copyTile j mu m.2)) := by
          simp only [copyStationPiece, List.map_map]
          rfl
        rw [hc', h, List.map_cons, List.cons_append] at hc
        cases hc
        simp only [shiftAt, pos]
        simp
        omega

/-- The copy stations of a word, then the final route stand-in, form a chain. -/
theorem copyStations_chain (p : Parity) (j : Pass) (mu : Mode) : ∀ (bits : List Bool) (i : ℕ),
    bits ≠ [] →
    BondChain (copyStationsAt p j mu i bits ++
      [tx (32 * ((i : ℤ) + bits.length - 1))
        (P (31, 2, 0), relabel (spellG2 j mu) (exitTile p identityState false true))])
  | [], _, h => absurd rfl h
  | [b], i, _ => by
      have h := bondChain_tx (32 * (i : ℤ)) _ (copy_station_chain p j mu b true)
      rw [List.map_append, List.map_singleton, exitCell_true, copy_exit_true] at h
      simp only [copyStationsAt, List.append_nil, List.length_singleton, Nat.cast_one,
        add_sub_cancel_right]
      rw [copy_exit_true]
      exact h
  | b :: b' :: w, i, _ => by
      have ih := copyStations_chain p j mu (b' :: w) (i + 1) (by simp)
      have hoff : (32 * (((i + 1 : ℕ) : ℤ) + ((b' :: w).length : ℤ) - 1)) =
          32 * ((i : ℤ) + ((b :: b' :: w).length : ℤ) - 1) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [hoff] at ih
      rw [show copyStationsAt p j mu i (b :: b' :: w) =
        (LiftCopyR5Family.shearedStationPiece p j mu b).map (tx (32 * (i : ℤ))) ++
          copyStationsAt p j mu (i + 1) (b' :: w) from rfl, List.append_assoc]
      have hfalse := bondChain_tx (32 * (i : ℤ)) _ (copy_station_chain p j mu b false)
      rw [List.map_append, List.map_singleton, exitCell_false, copy_exit_false] at hfalse
      refine BondChain.append_of_seam _ _ (BondChain.of_append_left _ _ hfalse) ih ?_
      intro a c ha hc
      have hbond := BondChain.last_bonds _ _ a hfalse ha
      have hhead : (copyStationsAt p j mu (i + 1) (b' :: w) ++
          [tx (32 * ((i : ℤ) + ((b :: b' :: w).length : ℤ) - 1))
            (P (31, 2, 0), relabel (spellG2 j mu) (exitTile p identityState false true))]).head? =
          some (tx (32 * (((i + 1 : ℕ) : ℤ))) (P (-1, 1, 1), copyLU p j mu)) := by
        rw [show copyStationsAt p j mu (i + 1) (b' :: w) =
          (LiftCopyR5Family.shearedStationPiece p j mu b').map (tx (32 * (((i + 1 : ℕ) : ℤ)))) ++
            copyStationsAt p j mu (i + 1 + 1) w from rfl,
          List.append_assoc, List.head?_append, List.head?_map, copy_station_head]
        rfl
      rw [hhead] at hc
      have hc' : c = tx (32 * (i : ℤ)) (P (31, 1, 1), copyLU p j mu) := by
        rw [Option.some.injEq] at hc
        rw [← hc, Nat.cast_succ, tx_exit]
      rw [hc']
      exact hbond

/-- The copy station list of a nonempty word starts with the copy LU. -/
theorem copyStationsAt_head (p : Parity) (j : Pass) (mu : Mode) (i : ℕ) (b : Bool)
    (w : List Bool) :
    (copyStationsAt p j mu i (b :: w)).head? =
      some (tx (32 * (i : ℤ)) (P (-1, 1, 1), copyLU p j mu)) := by
  show ((LiftCopyR5Family.shearedStationPiece p j mu b).map (tx (32 * (i : ℤ))) ++ _).head? = _
  rw [List.head?_append, List.head?_map, copy_station_head]
  rfl

/-! ## 3. The copy route -/

/-- The copy spelling of the LIFT_1 route labels, with the pass's own launch. -/
def copyBase (p : Parity) (j : Pass) (mu : Mode) : LR → String
  | .launch => LiftCopyR5Family.nextLaunch p j mu
  | l => copySpell j mu (baseR p .D l)

theorem copyBase_ne (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : l ≠ .launch) :
    copyBase p j mu l = copySpell j mu (baseR p .D l) := by
  cases l <;> first | rfl | exact absurd rfl hl

theorem copyBase_launch (p : Parity) (j : Pass) (mu : Mode) :
    copyBase p j mu .launch = LiftCopyR5Family.nextLaunch p j mu := rfl

/-- The two spellings of the copy route agree on clean non-launch labels. -/
theorem copy_spell_agree (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : cleanL l = true)
    (hne : l ≠ .launch) :
    (copySpell j mu ∘ spellR p .D) l = spellWR (copyBase p j mu) l := by
  simp only [Function.comp, spellR, spellWR_clean _ _ hl, copyBase_ne p j mu l hne]

/-- **The copy route is the raw route spelled by `copyBase`.** -/
theorem copyRoute_eq (p : Parity) (j : Pass) (mu : Mode) (n : ℕ) (hn : 1 ≤ n) :
    setLastLaunch ((routePieceN p .D n).map (fun m => (m.1, copyTile j mu m.2)))
        (LiftCopyR5Family.nextLaunch p j mu) =
      (rawR n).map (relabelMove (spellWR (copyBase p j mu))) := by
  have h1 : (routePieceN p .D n).map (fun m => (m.1, copyTile j mu m.2)) =
      (rawR n).map (relabelMove (copySpell j mu ∘ spellR p .D)) := by
    rw [routePieceN_raw p .D n hn, List.map_map]
    apply List.map_congr_left
    intro m _
    simp only [Function.comp, relabelMove]
    congr 1
    funext d
    simp [copyTile, relabel, Option.map_map]
  rw [h1, rawR_split, List.map_append, List.map_singleton, setLastLaunch_append,
    List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro m hm
    simp only [relabelMove, Prod.mk.injEq, true_and]
    exact relabel_rawInit n (fun l hl hne => copy_spell_agree p j mu l hl hne) m hm
  · simp only [relabelMove, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact relabel_last _ (fun l hl hne => copy_spell_agree p j mu l hl hne) rfl

/-- The LU stand-in of the next pass, with the copy spelling. -/
theorem copy_lu_spelled (p : Parity) (j : Pass) (mu : Mode) :
    relabel (spellWR (copyBase p j mu)) luTileR = fun e =>
      if e = zm then some (LiftCopyR5Family.nextLaunch p j mu) else none := by
  funext e
  simp only [luTileR, relabel]
  split_ifs <;> rfl

/-- The spelled sheared route, with its LU stand-in, for any spelling: head. -/
theorem route_head_gen (g : LR → String) (n : ℕ) :
    ((routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)]).head? =
      some (mvS (relabel g) (sh32 ((n : ℤ) - 1)) (headE eT)) := by
  rw [← routeM_relabel]
  exact routeM_head (relabel g) n

/-! ## 4. The whole copy pass -/

/-- **The source copy pass is the sheared copy stations, then the spelled
sheared route.** -/
theorem copy_pass_eq (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    LiftCopyR5Family.shearedPass p j mu bits =
      copyStationsAt p j mu 0 bits ++
        (routeR bits.length).map (relabelMove (spellWR (copyBase p j mu))) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  rw [LiftCopyR5Family.shearedPass, orderedPass_eq, copyRoute_eq p j mu _ hn,
    shear_app (copyStationsRaw_low p j mu bits 0), shear_copyStations, shear_rawR]
  intro c C hc
  have hr := rawR_split bits.length
  have hT : ∃ a A, TBr = a :: A ∧ a.1 1 = 2 := ⟨_, _, rfl, by decide⟩
  obtain ⟨a, A, hTB, ha⟩ := hT
  rw [rawR_map, hTB, List.map_cons, List.map_cons, List.cons_append, List.cons_append] at hc
  cases hc
  simp [tx, relabelMove, ha]

/-- **The whole copy pass, then the next pass's LU stand-in, is a bond chain.** -/
theorem copy_pass_chain (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    BondChain (LiftCopyR5Family.shearedPass p j mu bits ++
      [(P (-1, 18, 8), relabel (spellWR (copyBase p j mu)) luTileR)]) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  have hst := copyStations_chain p j mu bits 0 hb
  simp only [Nat.cast_zero, zero_add] at hst
  have hroute := route_chain_gen (spellWR (copyBase p j mu)) bits.length hn
  rw [routeM_relabel] at hroute
  rw [copy_pass_eq p j mu bits hb, List.append_assoc]
  refine BondChain.append_of_seam _ _ (BondChain.of_append_left _ _ hst) hroute ?_
  intro a c ha hc
  have hbond := BondChain.last_bonds _ _ a hst ha
  rw [route_head_gen] at hc
  rw [Option.some.injEq] at hc
  subst hc
  refine Bonds.replace_right hbond ?_ ?_
  · show P ((headE eT).c + sh32 ((bits.length : ℤ) - 1)) =
      pos ((P (31, 2, 0)) 0 + 32 * ((bits.length : ℤ) - 1)) _ _
    rw [mem_eT_head]
    funext i
    fin_cases i <;> simp [pos, P, sh32]
  · intro e l hl
    change relabel (spellG2 j mu) (exitTile p identityState false true) e = some l at hl
    rw [copy_exit_true] at hl
    simp only at hl
    by_cases he : e = ym
    · rw [if_pos he] at hl
      subst he
      rw [Option.some.injEq] at hl
      subst hl
      have hface : (headE eT).t ym = some LR.resetStart := by decide
      show relabel (spellWR (copyBase p j mu)) (headE eT).t ym = some _
      simp only [relabel, hface, Option.map_some]
      rfl
    · rw [if_neg he] at hl
      cases hl

/-- The copy pass starts with the copy LU at `(-1, 1, 1)`. -/
theorem copy_pass_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (w : List Bool) :
    (LiftCopyR5Family.shearedPass p j mu (b :: w)).head? = some (P (-1, 1, 1), copyLU p j mu) := by
  rw [copy_pass_eq p j mu (b :: w) (by simp), List.head?_append, copyStationsAt_head, tx_zero]
  rfl

section Lift3Launch

open Tile.Section4.U4.StringReplaceCertificate
open Tile.Section4.U4.LiftLft1R5Spelling (paritySpell northPortSpell)

private def luText (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++
    ":kLFT1.END.LFT1D,3]]]"

private def luHead (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":k"

def luCopied3 (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kLFT.3,3]]]"

private theorem lu_spell (p : Parity) :
    northPortSpell (.lo p identityState 3) = luText p := by
  cases p <;> decide

private theorem lu_replace1 (p : Parity) :
    (luText p).replace "LFT1.END.LFT1D" "LFT.3" = luCopied3 p := by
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
  rw [replace_of_oneMatch s "LFT1.END.LFT1D" "LFT.3" (luHead p) ",3]]]" (by decide) cert]
  cases p <;> decide +kernel

private theorem lu_replace2 (p : Parity) :
    (luCopied3 p).replace "LFT1D" "LFT3" = luCopied3 p := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases p <;> decide
  · cases p <;> decide +kernel

/-- The LIFT_3 copy pass's first LU label (parity `p`, mode `mu`). -/
theorem copy_lu_spell3 (p : Parity) (mu : Mode) :
    copySpell 1 mu (northPortSpell (.lo p identityState 3)) =
      luCopied3 p ++ "~" ++ LiftCopyR5Family.modeName mu := by
  rw [lu_spell]
  simp only [copySpell, LiftCopyR5Family.modeSpell, LiftCopyR5Family.copyBaseSpell,
    LiftCopyR5Family.passName, LiftCopyR5Family.passKey, LiftCopyR5Family.passNumber]
  rw [show (toString ((1 : Fin 2).val + 2)) = "3" from rfl]
  rw [show ("LFT." ++ "3" : String) = "LFT.3" from rfl, show ("LFT" ++ "3" : String) = "LFT3" from rfl,
    lu_replace1, lu_replace2]

/-- **LIFT_3's first LU receives LIFT_2's launch**: the copy LU of pass `1` at
the flipped parity reads, on `-z`, the launch LIFT_2 (pass `0`, parity `p`)
exposes. -/
theorem copyLU_zm_lift3 (p : Parity) (mu : Mode) :
    copyLU p.flip 1 mu zm = some (LiftCopyR5Family.nextLaunch p 0 mu) := by
  simp only [copyLU, relabel, readerTileL, if_true, Option.map_some]
  show some (spellG2 1 mu (.rdr p.flip _ (.lo false 3))) = _
  simp only [spellG2, spellG, Bool.false_eq_true, if_false]
  rw [copy_lu_spell3]
  cases p <;> cases mu <;> decide

end Lift3Launch

/-- **The LIFT_2 → LIFT_3 seam**: the last move of a copy pass `0` bonds to
LIFT_3's actual first LU at `(-1, 18, 8)`. -/
theorem lift2_lift3_bond (p : Parity) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) (a : SMove)
    (ha : (LiftCopyR5Family.shearedPass p 0 mu bits).getLast? = some a) :
    Bonds a (P (-1, 18, 8), copyLU p.flip 1 mu) := by
  have hlast := BondChain.last_bonds _ _ a (copy_pass_chain p 0 mu bits hb) ha
  refine Bonds.replace_right hlast rfl ?_
  intro e l hl
  change relabel (spellWR (copyBase p 0 mu)) luTileR e = some l at hl
  rw [copy_lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst he
    rw [Option.some.injEq] at hl
    subst hl
    exact copyLU_zm_lift3 p mu
  · rw [if_neg he] at hl
    cases hl

end

end Tile.Section4.Round3.G10PaintLiftCopy

#print axioms Tile.Section4.Round3.G10PaintLiftCopy.copy_station_chain
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.shear_copyStations
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.copyRoute_eq
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.copy_pass_eq
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.copy_pass_chain
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.copy_pass_head
#print axioms Tile.Section4.Round3.G10PaintLiftCopy.lift2_lift3_bond
