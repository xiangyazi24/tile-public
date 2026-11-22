/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingSource
import Tile.Construction.Passes.Delay.Cube
import Tile.Construction.Passes.Lift.PaintChain
import Tile.Construction.Passes.Delay.StageJ
import Tile.Construction.Passes.Delay.RouteFacts
import Tile.Construction.Passes.Delay.ExitReceivers
import Tile.Construction.Passes.Delay.GateTerminal
import Tile.Construction.Passes.Delay.HeadGeometry
import Tile.Construction.Passes.Delay.IndexedRoute
import Tile.Construction.Passes.Delay.PrefixAdjacency
import Tile.Construction.Passes.Delay.PrefixReceivers
import Tile.Construction.Passes.Delay.SegmentReceivers
import Tile.Construction.Passes.Delay.StageGeometry
import Tile.Construction.Passes.Delay.TailForkReceivers
import Tile.Construction.Passes.Delay.StationParents
import Tile.Construction.Passes.Delay.ContinuingConsumer
import Tile.Construction.Passes.Delay.SegmentConsumer
import Tile.Construction.Passes.Delay.HeadConsumer

/-! Positive parent chains for the exact DELAY idle/tail returns.
Checked local routes and full-tile endpoint identities assemble the original
translated reverse segments; the repaired tail removes its actual old prefix. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.Stage.J
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)
open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

/-- A positive chain remains positive after removing any old prefix.
This handles precisely the *original* delayTail drop. -/
theorem bondChain_drop :
    ∀ (k : Nat) (l : List Tile.Construction.Passes.Lift.PaintChain.SMove),
      BondChain l → BondChain (l.drop k)
  | 0, l, h => by simpa using h
  | _ + 1, [], _ => trivial
  | _ + 1, [_], _ => by simp [List.drop,BondChain]
  | k + 1, a :: b :: rest, h => by
      simpa [List.drop] using
        bondChain_drop k (b :: rest) h.2

/-- The *exact head*, omitting the subsequent generation's reader.
All internal head bonds follow from its checked route with that reader. -/
theorem head_internal_chain
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (F : MoveMap refDly.glue) :
    BondChain
      ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
        (-1) 0).map F.apply) := by
  have hr := Tile.Construction.Passes.Delay.HeadConsumer.head_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs
  have hc :
      BondChain
        ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
           (-1) 0 ++ [Tile.Construction.Passes.Delay.HeadIndexed.headExit μ p s]).map F.apply) :=
    Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet) F _ _ hr
  have hh :
      BondChain
        ((headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s))
           (-1) 0).map F.apply ++
          [F.apply (Tile.Construction.Passes.Delay.HeadIndexed.headExit μ p s)]) := by
    simpa only [List.map_append, List.map_singleton] using hc
  exact BondChain.of_append_left _ _ hh

/-- Exact *normal-form* prefix and tail fork: no extra lower tile is emitted.
The reference continuing route supplies its whole internal positive chain. -/
theorem prefix_fork_internal_chain
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (F : MoveMap refDly.glue) :
    BondChain
      ((prefixPiece μ p (keyOf s) 31 0 ++
         [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply) := by
  have hr := Tile.Construction.Passes.Delay.ContinuingConsumer.continuing_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs
  have hc :
      BondChain ((Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves μ p s).map
          F.apply) :=
    Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet) F _ _ hr
  have hh :
      BondChain
        ((prefixPiece μ p (keyOf s) 31 0 ++
          [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply ++
          [F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s)]) := by
    simpa only [Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves,
      List.map_append, List.map_singleton, List.map_cons, List.map_nil, List.singleton_append,
          List.append_assoc] using hc
  exact BondChain.of_append_left _ _ hh

/-- The *real fork-to-first-lower* positive bond, not an assumption
that the old prefix remains present after DELAY deposit repair. -/
theorem fork_lower_bond
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (F : MoveMap refDly.glue) :
    Bonds
      (F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s))
      (F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s)) := by
  have hr := Tile.Construction.Passes.Delay.ContinuingConsumer.continuing_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs
  have hc :
      BondChain
        (((prefixPiece μ p (keyOf s) 31 0 ++
           [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]) ++
           [Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s]).map F.apply) := by
    simpa only [Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves,
      List.append_assoc, List.singleton_append] using
      (Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
        refDly (canonicalIndex refDly.tileSet)
        (canonicalIndex_checkB refDly.tileSet) F _ _ hr)
  have hc' :
      BondChain
        ((prefixPiece μ p (keyOf s) 31 0 ++
           [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply ++
           [F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s)]) := by
    simpa only [List.map_append, List.map_singleton] using hc
  have hlast :
      ((prefixPiece μ p (keyOf s) 31 0 ++
          [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply).getLast? =
        some (F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s)) := by
    simp only [List.map_append,List.map_singleton,List.getLast?_append,
      List.getLast?_singleton,Option.some_or]
  exact Tile.Construction.Passes.Lift.PaintChain.BondChain.last_bonds
    (F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s))
    _ _ hc' hlast

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRouteTranslate
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)
open Tile.Construction.Passes.Delay.StationParents (routeOK_bondChain bondChain_serial)

-- Preserve the generic chain API while instantiating symbolic source routes.
-- The local attribute changes elaboration transparency, not the proposition.
attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

private abbrev DM := PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label

private def xcol (j : Nat) : Int := -1 + 32*(j : Int)
private def off (j : Nat) : Position 3 := pos (xcol j - 31) 0 0
private def fork (μ : Mode) (p : Parity) (k : DKey) (L : Nat) : DM :=
  (pos (xcol L) 8 5, tailForkTile μ p k)

private def lowZero (first : Bool) (x : Int) :
    Fin (lowerPoints x 0 first).length :=
  ⟨0, by
    rw [lowerPoints_length]
    exact (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero first).isLt⟩

private def lowFirst (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) : DM :=
  (pos (xcol j) 8 4,
    lowerTile μ p k first (xcol j) 0 (lowZero first (xcol j)))

private def hdFirst (μ : Mode) (p : Parity) (k : DKey) : DM :=
  (pos (-1) 8 6,
    headTile μ p k (nextLaunch μ p k) (-1) 0
      Tile.Construction.Passes.Delay.SegmentStarts.headZero)

/-! Translate BEFORE applying any MoveMap: a general MoveMap need not
    commute with integer translation on its own. This is an actual new
    MoveMap, whose positive-bond field is simply the original F.bond_pos. -/
private def preShift (F : MoveMap refDly.glue) (v : Position 3) :
    MoveMap refDly.glue where
  pos := fun q => F.pos (Position.translate v q)
  dir := F.dir
  tile := F.tile
  nbr_eq := by
    intro q e
    change F.pos (Position.translate v (nbr q e)) =
      nbr (F.pos (Position.translate v q)) (F.dir e)
    rw [← route_nbr_translate v q e]
    exact F.nbr_eq _ _
  bond_pos := F.bond_pos

private theorem preShift_apply (F : MoveMap refDly.glue)
    (v : Position 3) (a : DM) :
    (preShift F v).apply a =
      F.apply (translateMove v a) := rfl

/-! The literal source does not have an extra all-length source-level
    shift theorem, but it HAS its geometric proofs:
    prefixPoints_shiftX/prefixTile_eq; lowerPoints_shiftX/lowerTile_eq.
    The following is the direct full-move list construction. -/

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

private theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

/-! Exact move heads, NOT only equality of their cells. -/

theorem lowerPiece_head (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    (lowerPiece μ p k first x 0).head? =
      some (pos x 8 4,
        lowerTile μ p k first x 0 (lowZero first x)) := by
  have hh : 0 < (lowerPoints x 0 first).length := (lowZero first x).isLt
  have hr : (List.finRange (lowerPoints x 0 first).length).head? =
      some (lowZero first x) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
      simpa only [List.length_finRange] using hh)]
    simp only [List.getElem_finRange]
    rfl
  have hp : point (lowerPoints x 0 first) (lowZero first x) = (x,8,4) := by
    cases first <;> rfl
  rw [lowerPiece, List.head?_map, hr]
  simp only [Option.map_some, hp]

theorem segmentPiece_head (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) :
    (segmentPiece μ p k first (xcol j) 0).head? =
      some (lowFirst μ p k first j) := by
  simp only [segmentPiece, List.head?_append]
  rw [lowerPiece_head]
  rfl

theorem headPiece_head (μ : Mode) (p : Parity) (k : DKey) :
    (headPiece μ p k (nextLaunch μ p k) (-1) 0).head? =
      some (hdFirst μ p k) := by
  have hh : 0 < (headPoints (-1) 0).length :=
    Tile.Construction.Passes.Delay.SegmentStarts.headZero.isLt
  have hr : (List.finRange (headPoints (-1) 0).length).head? =
      some Tile.Construction.Passes.Delay.SegmentStarts.headZero := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
      simpa only [List.length_finRange] using hh)]
    simp only [List.getElem_finRange]
    rfl
  rw [headPiece, List.head?_map, hr]
  rfl

theorem segmentPiece_last (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) :
    (segmentPiece μ p k first (xcol j) 0).getLast? =
      some (pos (xcol j-32) 8 5,middleForkTile μ p k) := by
  simp only [segmentPiece, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, zero_add]

private theorem prefixFork_last (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    (prefixPiece μ p k (xcol L) 0 ++ [fork μ p k L]).getLast? =
      some (fork μ p k L) := by
  simp [List.getLast?_append, fork]

/-- Key equality of the *entire next tile* when the segment has more to go.
    It uses the installed, checked lowerTile_eq at the new x. -/
theorem nonfinal_exit_full (μ : Mode) (p : Parity) (s : DState)
    (j : Nat) (hj : 1 < j) :
    translateMove (off j)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s false) =
      lowFirst μ p (keyOf s) false (j-1) := by
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, off, xcol,
      lowFirst, Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove,
      Position.translate_apply, pos] <;> omega
  · change
      lowerTile μ p (keyOf s) false 31 0
        (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero false) =
      lowerTile μ p (keyOf s) false (xcol (j-1)) 0
        (lowZero false (xcol (j-1)))
    exact (lowerTile_eq μ p (keyOf s) false (xcol (j-1))
      (lowZero false (xcol (j-1)))).symm

/-- The final exit is EXACTLY the emitted first head tile. -/
theorem final_exit_full (μ : Mode) (p : Parity) (s : DState) :
    translateMove (off 1)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s true) =
      hdFirst μ p (keyOf s) := by
  simp [off, xcol, translateMove, hdFirst,
    Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove, Position.translate, pos]

theorem prefix_lower_full (μ : Mode) (p : Parity) (s : DState)
    (L : Nat) (hL : 0 < L) :
    translateMove (off L) (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s) =
      lowFirst μ p (keyOf s) true L := by
  apply Prod.ext
  · change Position.translate (off L)
      (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s).1 = pos (xcol L) 8 4
    rw [Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove_position]
    funext d
    fin_cases d <;> simp [off, pos, Position.translate] <;> ring
  · change
      lowerTile μ p (keyOf s) true 31 0
        (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero true) =
      lowerTile μ p (keyOf s) true (xcol L) 0 (lowZero true (xcol L))
    exact (lowerTile_eq μ p (keyOf s) true (xcol L)
      (lowZero true (xcol L))).symm

/-! Literal segment reversal; no word/route enumeration. -/

private def seg (μ : Mode) (p : Parity) (k : DKey)
    (L j : Nat) : List DM :=
  segmentPiece μ p k (decide (j=L)) (xcol j) 0

private def segments (μ : Mode) (p : Parity) (k : DKey)
    (L m : Nat) : List DM :=
  (List.range m).reverse.flatMap fun i => seg μ p k L (i+1)

private def hd (μ : Mode) (p : Parity) (k : DKey) : List DM :=
  headPiece μ p k (nextLaunch μ p k) (-1) 0

private theorem segments_succ (μ : Mode) (p : Parity) (k : DKey)
    (L m : Nat) :
    segments μ p k L (m+1) =
      seg μ p k L (m+1) ++ segments μ p k L m := by
  unfold segments
  simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.flatMap_cons]

/-! Generic *source-pretranslated* checked reference chunks.
    The chosen F is arbitrary; later it is the exact native delayFrameMap. -/

theorem segment_extended_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L j : Nat) (hj : 0 < j) (hjL : j ≤ L) (final : Bool) :
    BondChain ((seg μ p (keyOf s) L j ++
      [translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final)]).map
            F.apply) := by
  let F' := preShift F (off j)
  have hr := Tile.Construction.Passes.Delay.SegmentConsumer.segment_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs (decide (j=L)) final
  have hc := routeOK_bondChain refDly (canonicalIndex refDly.tileSet)
    (canonicalIndex_checkB refDly.tileSet) F' _ _ hr
  change BondChain ((segmentPiece μ p (keyOf s) (decide (j=L)) 31 0 ++
    [Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final]).map
      (fun m => F.apply (translateMove (off j) m))) at hc
  have hj' : (j : Int) - 1 + 1 = j := by omega
  have he : xcol j - 31 = 32*((j : Int)-1) := by unfold xcol; ring
  have hseg := segmentPiece_shift μ p (keyOf s) (decide (j=L)) (xcol j)
  change BondChain
    ((segmentPiece μ p (keyOf s) (decide (j=L)) (xcol j) 0 ++
      [translateMove (off j) (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s
          final)]).map
        F.apply)
  rw [hseg]
  simpa only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves, List.map_append,
    List.map_singleton, List.map_map, F', preShift_apply,
    Function.comp_def, off] using hc

theorem head_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    BondChain ((hd μ p (keyOf s)).map F.apply) := by
  exact head_internal_chain μ p s hs F

private theorem seg_fork_last (μ : Mode) (p : Parity) (k : DKey)
    (L j : Nat) :
    (seg μ p k L j).getLast? =
      some (pos (xcol j - 32) 8 5,middleForkTile μ p k) :=
  segmentPiece_last μ p k _ _

private theorem seg_first (μ : Mode) (p : Parity) (k : DKey)
    (L j : Nat) :
    (seg μ p k L j).head? =
      some (lowFirst μ p k (decide (j=L)) j) :=
  segmentPiece_head μ p k _ _

/-- Extract the actual bond from the checked extra-exit route.
    The last *emitted* move is a middle fork. -/
theorem seg_exit_bonds (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L j : Nat) (hj : 0 < j) (hjL : j ≤ L)
    (final : Bool) :
    Bonds
      (F.apply (pos (xcol j-32) 8 5,middleForkTile μ p (keyOf s)))
      (F.apply (translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final))) := by
  have hc := segment_extended_chain F μ p s hs L j hj hjL final
  have hlast :
      ((seg μ p (keyOf s) L j).map F.apply).getLast? =
        some (F.apply (pos (xcol j-32) 8 5,
          middleForkTile μ p (keyOf s))) := by
    rw [List.getLast?_map,seg_fork_last]
    rfl
  have hc' : BondChain ((seg μ p (keyOf s) L j).map F.apply ++
      [F.apply (translateMove (off j)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s final))]) := by
    simpa only [List.map_append,List.map_singleton] using hc
  exact BondChain.last_bonds _ _ _ hc' hlast

/-! Nontrivial arbitrary-m induction: the extra exit of j is replaced
    by the *identical full move* beginning the next segment, or the head.
    No assumed seam, no generated table or route list decide. -/

private theorem segments_seam (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m+1 ≤ L)
    (hfirst : (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m)) :
    ∀ a b,
      ((seg μ p (keyOf s) L (m+1)).map F.apply).getLast? = some a →
      ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply).head? = some b →
      Bonds a b := by
  intro a b ha hb
  rw [List.getLast?_map,seg_fork_last] at ha
  have ha' : a = F.apply
      (pos (xcol (m+1)-32) 8 5,middleForkTile μ p (keyOf s)) := by
    simpa using ha.symm
  have hfirst' :
      ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply).head? =
        some (F.apply
          (if m=0 then hdFirst μ p (keyOf s)
          else lowFirst μ p (keyOf s) (decide (m=L)) m)) := by
    rw [List.head?_map,hfirst]
    rfl
  rw [hfirst'] at hb
  have hb' : b = F.apply
      (if m=0 then hdFirst μ p (keyOf s)
      else lowFirst μ p (keyOf s) (decide (m=L)) m) := by
    simpa using hb.symm
  subst a
  subst b
  cases m with
  | zero =>
      have h := seg_exit_bonds F μ p s hs L 1 (by omega) hm true
      rw [final_exit_full] at h
      exact h
  | succ m =>
      have hneq : decide (m+1=L) = false := by
        simp only [decide_eq_false_iff_not]
        omega
      have h := seg_exit_bonds F μ p s hs L (m+2) (by omega) hm false
      rw [nonfinal_exit_full μ p s (m+2) (by omega)] at h
      rw [show m+2-1=m+1 by omega] at h
      simpa only [hneq, Nat.succ_ne_zero, if_false] using h

private theorem segments_head (μ : Mode) (p : Parity) (k : DKey)
    (L m : Nat) :
    (segments μ p k L m ++ hd μ p k).head? =
      some (if m=0 then hdFirst μ p k
        else lowFirst μ p k (decide (m=L)) m) := by
  cases m with
  | zero =>
      simp only [segments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.nil_append]
      simpa only [hd,if_true] using headPiece_head μ p k
  | succ m =>
      rw [segments_succ,List.append_assoc,List.head?_append,seg_first]
      simp only [Option.some_or,Nat.add_eq_zero,Nat.one_ne_zero,and_false,if_false]

private theorem segments_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (L : Nat) :
    ∀ m : Nat, m ≤ L →
      BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simpa only [segments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.nil_append]
        using head_chain F μ p s hs
  | succ m ih =>
      intro hm
      have hrest := ih (by omega)
      have h := segment_extended_chain F μ p s hs
        L (m+1) (by omega) hm (decide (m=0))
      rw [List.map_append,List.map_singleton] at h
      have hchunk := BondChain.of_append_left
        [F.apply (translateMove (off (m+1))
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s (decide (m=0))))]
        ((seg μ p (keyOf s) L (m+1)).map F.apply) h
      have hlink := segments_seam F μ p s hs L m hm
        (segments_head μ p (keyOf s) L m)
      have hjoined := BondChain.append_of_seam
        ((seg μ p (keyOf s) L (m+1)).map F.apply)
        ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply)
        hchunk hrest hlink
      rw [segments_succ,List.append_assoc,List.map_append]
      exact hjoined

theorem segments_head_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m ≤ L) :
    BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) ∧
    (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m) :=
  ⟨segments_chain F μ p s hs L m hm,segments_head μ p (keyOf s) L m⟩

/-! Prefix through fork, with the checked real LOWER move as a temporary
    last source move (it is not emitted by continuingPiece). -/


private theorem fork_translate (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    translateMove (off L) (Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s) =
      fork μ p (keyOf s) L := by
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove,off,fork,
      Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove,Position.translate,pos] <;> ring
  · rfl

theorem prefix_fork_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    BondChain ((prefixPiece μ p (keyOf s) (xcol L) 0 ++
      [fork μ p (keyOf s) L]).map F.apply) := by
  have hc := prefix_fork_internal_chain μ p s hs (preShift F (off L))
  change BondChain ((prefixPiece μ p (keyOf s) 31 0 ++
    [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map
      (fun m => F.apply (translateMove (off L) m))) at hc
  simp only [List.map_append,List.map_singleton] at hc
  rw [fork_translate] at hc
  rw [prefixPiece_shift]
  simpa only [List.map_append,List.map_singleton,List.map_map,Function.comp_def,off] using hc

theorem prefix_fork_lower_bond (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) (hL : 0 < L) :
    Bonds (F.apply (fork μ p (keyOf s) L))
      (F.apply (lowFirst μ p (keyOf s) true L)) := by
  have hb := fork_lower_bond μ p s hs (preShift F (off L))
  change Bonds (F.apply (translateMove (off L)
    (Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s)))
    (F.apply (translateMove (off L) (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p
        s))) at hb
  rw [prefix_lower_full μ p s L hL] at hb
  simpa [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove,off,xcol,fork,
    translateMove,pos,Position.translate] using hb

/-! L=0 uses the TRUE, already installed upper fork port. This is NOT
    inferred from the routeOK theorem's lower-fork step. -/

theorem fork_head_source_bond (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState) :
    Bonds (F.apply (fork μ p (keyOf s) 0))
      (F.apply (hdFirst μ p (keyOf s))) := by
  let g : Tile.Construction.Passes.Delay.Core.Label := .route μ p (keyOf s) .upperStart
  have hf : (tailForkTile μ p (keyOf s)) zp = some g := rfl
  have hh :
      (headTile μ p (keyOf s) (nextLaunch μ p (keyOf s))
        (-1) 0 Tile.Construction.Passes.Delay.SegmentStarts.headZero) zm = some g := by
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (point (headPoints (-1) 0) Tile.Construction.Passes.Delay.SegmentStarts.headZero)
        (prior (headPoints (-1) 0) (-1,8,5) Tile.Construction.Passes.Delay.SegmentStarts.headZero) =
            zm := by decide
    rw [← hin]
    simpa [headTile, g, Tile.Construction.Passes.Delay.SegmentStarts.headZero] using
        Tile.Construction.Passes.Delay.SerialClassifier.serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) Tile.Construction.Passes.Delay.SegmentStarts.headZero
  apply F.bonds _ _ zp
  · change nbr (pos (-1) 8 5) zp = pos (-1) 8 6
    decide
  · change 0 < GluePhysics.bond refDly.glue
      ((tailForkTile μ p (keyOf s)) zp)
      ((headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0
        Tile.Construction.Passes.Delay.SegmentStarts.headZero) zm)
    apply (GluePhysics.bond_pos_iff _ _ _).mpr
    exact ⟨g,hf,hh,refDly_pos g⟩

/-- The full actual source continuingPiece is a BondChain for **EVERY**
    L, INCLUDING ZERO. In particular no phantom lower or LU is emitted. -/
theorem continuingPiece_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    BondChain
      ((continuingPiece μ p (keyOf s) 0 0 L).map F.apply) := by
  have hprefix := prefix_fork_chain F μ p s hs L
  obtain ⟨hrest,hfirst⟩ := segments_head_chain F μ p s hs L L le_rfl
  have hbridge :
      ∀ a b,
        ((prefixPiece μ p (keyOf s) (xcol L) 0 ++
          [fork μ p (keyOf s) L]).map F.apply).getLast? = some a →
        ((segments μ p (keyOf s) L L ++ hd μ p (keyOf s)).map F.apply).head? =
          some b → Bonds a b := by
    intro a b ha hb
    rw [List.getLast?_map,prefixFork_last] at ha
    have hae : a = F.apply (fork μ p (keyOf s) L) := by
      simpa using ha.symm
    rw [List.head?_map,hfirst] at hb
    subst a
    cases L with
    | zero =>
        have hbe : b = F.apply (hdFirst μ p (keyOf s)) := by
          simpa using hb.symm
        subst b
        exact fork_head_source_bond F μ p s
    | succ L =>
        have hbe : b = F.apply (lowFirst μ p (keyOf s) true (L+1)) := by
          simpa using hb.symm
        subst b
        exact prefix_fork_lower_bond F μ p s hs (L+1) (by omega)
  have hc := BondChain.append_of_seam _
    _ hprefix hrest hbridge
  simpa only [continuingPiece, xcol, segments, seg, hd,
    List.map_append, List.append_assoc, fork, zero_sub, zero_add] using hc


theorem delayIdle_serial (run : DelayRun) (phase : Nat)
    (key : run.key = .idle phase) (f : NativeFrame) :
    Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayIdle run phase key).moves f.turn)) := by
  have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true := by
    change Tile.Construction.Passes.Delay.West.continuing run.key = true
    rw [key]
    rfl
  have hc := continuingPiece_chain (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0)
    run.mode run.parity run.finalState hs run.word.bits.length
  have hlist :
      (continuingPiece run.mode run.parity (keyOf run.finalState) 0 0
        run.word.bits.length).map (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f
            0).apply =
      Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayIdle run phase key).moves f.turn) := by
    simp only [Tile.Construction.Intake.DeliveryMoves.placed,SourcePiece.moves,List.map_map]
    rw [show keyOf run.finalState = .idle phase from key]
    exact List.map_congr_left (fun m hm => by
      simpa only [Position.translate,zero_add, Function.comp_apply] using
          Tile.Construction.Passes.Delay.StationParents.delayFrameMap_apply f 0 m)
  rw [hlist] at hc
  exact bondChain_serial _ hc

/-- Real prefix deletion, not an assumption that the old source prefix
    remains in delayTail. No extension to following LU. -/
theorem delayTail_serial (run : DelayRun)
    (deposit : ∃ phase bit first final,
       run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame) :
    Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn)) := by
  let L := run.word.bits.length
  let K := (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
    (32*(L : Int)-1) 0 run.key).length
  have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true :=
    continuing
  have hc := continuingPiece_chain (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0)
    run.mode run.parity run.finalState hs L
  have hd := bondChain_drop K _ hc
  have hmap :
      ((continuingPiece run.mode run.parity run.key 0 0 L).map
        (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0).apply).drop K =
      Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn) := by
    rw [← List.map_drop]
    simp only [Tile.Construction.Intake.DeliveryMoves.placed, SourcePiece.moves,
      List.map_map]
    apply List.map_congr_left
    intro m hm
    simpa only [Position.translate,zero_add, Function.comp_apply] using
        Tile.Construction.Passes.Delay.StationParents.delayFrameMap_apply f 0 m
  change BondChain (((continuingPiece run.mode run.parity run.key 0 0 L).map
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0).apply).drop K) at hd
  rw [hmap] at hd
  exact bondChain_serial _ hd


/-- The repaired tail really begins at its emitted full tail-fork move,
with the installed renderer and native frame. -/
theorem delayTail_head (run : DelayRun)
    (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) (f : NativeFrame) :
    (Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayTail run deposit continuing).moves f.turn)).head? =
      some (f.place (pos (-1+32*(run.word.bits.length : Int)) 8 5),
        delayTile f.turn (tailForkTile run.mode run.parity run.key)) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,SourcePiece.moves,
      Tile.Construction.Passes.Delay.Cube.drop_continuing,
    List.map_append,List.map_cons,List.map_nil,List.singleton_append,List.head?_cons,
    zero_sub,zero_add, List.cons_append]

end
end Tile.Construction.Passes.Delay.ReturnParents
#print axioms Tile.Construction.Passes.Delay.ReturnParents.head_internal_chain
#print axioms Tile.Construction.Passes.Delay.ReturnParents.prefix_fork_internal_chain
#print axioms Tile.Construction.Passes.Delay.ReturnParents.fork_lower_bond

#print axioms Tile.Construction.Passes.Delay.ReturnParents.continuingPiece_chain
#print axioms Tile.Construction.Passes.Delay.ReturnParents.delayIdle_serial
#print axioms Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial
#print axioms Tile.Construction.Passes.Delay.ReturnParents.delayTail_head
#check @Tile.Construction.Passes.Delay.ReturnParents.delayIdle_serial
#check @Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial
