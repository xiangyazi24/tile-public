/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupAll
public import Tile.Section4.Round3.PassDriverFupReturnCheckE
public import Tile.Section4.Round3.PassDriverFupReturnCheckO
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Mathlib.Tactic.Linarith
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Prelude
import all Init.Core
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
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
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
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Array.DecidableEq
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
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Finset.Option
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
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
import all Mathlib.Order.ConditionallyCompleteLattice.Defs

@[expose] public section


/-!
# The return route of a FUP pass (BOARD P11)

Mirror of `PassDriverDelayRoute` over the FUP stock.  After the last station
of a FUP pass the reset head `(31,2,0)` is the unique enabled move
(`PassDriverFupAll.fup_pass_forced`); the keyed return that follows has
DELAY's four-phase shape (`PassDriverFupRouteTables`):

* `checked_piece_forced`: a numeric route whose whole-stock check
  `rawRouteCheck` passes with blockers `occ`, placed at any offset `v`, is a
  forced prefix from any state in which the translated blockers are
  occupied, the route and its exit vacant and its first move the unique
  enabled move; its endpoint frontier is exactly the exit.  The prefix and
  the head are single checked pieces (`prefix_forced`, `head_forced`).
* `routeDriver j p`: the segments of pass `FUP.(j+1)` at parity `p` as a pass
  driver (one segment per pass station, pitch `+32`, state `true` at the east
  segment), with `route_obligations` discharged from the kernel checks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables

/-! ## The return checks, every state and parity -/

theorem seg_check (j : Fin 9) (p east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j p east ++ [segExit j p final]) = true := by
  cases p
  · exact PassDriverFupReturnCheckE.seg_e j east final
  · exact PassDriverFupReturnCheckO.seg_o j east final

theorem prefix_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j p ++ [prefixExit j p]) = true := by
  cases p
  · exact PassDriverFupReturnCheckE.prefix_e j
  · exact PassDriverFupReturnCheckO.prefix_o j

theorem head_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headBody j p ++ [headLast j p]) = true := by
  rw [headBody_append]
  cases p
  · exact PassDriverFupReturnCheckE.head_e j
  · exact PassDriverFupReturnCheckO.head_o j

/-! ## A checked piece at any offset -/

/-- A numeric route decoded and placed at offset `v`. -/
def piece (v : Position 3) (route : List Entry) : List (PhysicalMove 3 Label) :=
  route.map (fun e => translateMove v (decodeEntry e))

/-- **A checked numeric route is forced at any offset.** -/
theorem checked_piece_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics) (hτ : S.temperature = 1)
    (route : List Entry) (ex : Entry) (occ : List Cell)
    (hcheck : rawRouteCheck occ (route ++ [ex]) = true)
    (hnodup : ((route ++ [ex]).map Entry.cell).Nodup)
    (v : Position 3) (st : S.State)
    (hocc : ∀ c ∈ occ, ¬ Configuration.Vacant st.1 (Position.translate v (cellPos c)))
    (hvac : ∀ e ∈ route ++ [ex], Configuration.Vacant st.1 (Position.translate v (cellPos e.cell)))
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove v (decodeEntry ((route ++ [ex]).headD ex))}) :
    ∃ forced : ForcedPrefix S (piece v route).length,
      forced.state 0 = st ∧
      List.ofFn (fun i : Fin (piece v route).length =>
        ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
        (piece v route).map (Move.toPlacement S) ∧
      ∃ fr : EnabledFrontier S (forced.state (Fin.last (piece v route).length)),
        fr.moves = {translateMove v (decodeEntry ex)} := by
  have hindex : portIndex.checkB S.tileSet = true := by
    rw [hstock]; exact portIndex_check
  have hsound := rawRouteCheck_sound S hphysics _ _ hcheck
  have hroute := RouteOK.translate _ _ hsound v
  obtain ⟨initial, hinit⟩ := hfront
  have hmap : ((route ++ [ex]).map decodeEntry).map (translateMove v) =
      piece v route ++ [translateMove v (decodeEntry ex)] := by
    simp [piece, List.map_append, List.map_map, Function.comp_def]
  rw [hmap] at hroute
  obtain ⟨forced, h0, hpl, fr, hfr⟩ :=
    route_forcedPrefix_handoff S _ hindex hτ (translateMove v (decodeEntry ex))
      (piece v route) st initial
      (((occ.map cellPos).toFinset).image (Position.translate v))
      (by
        have h1 := (nodup_of_cells _ hnodup).map (Position.translate_injective v)
        have heq : (piece v route ++ [translateMove v (decodeEntry ex)]).map Prod.fst =
            (((route ++ [ex]).map decodeEntry).map Prod.fst).map (Position.translate v) := by
          simp [piece, List.map_map, Function.comp_def, translateMove]
        rw [heq]; exact h1)
      (by
        constructor
        · intro q hq
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq0)
          exact hocc c hc
        · intro m hm
          rw [List.mem_append, piece, List.mem_map, List.mem_singleton] at hm
          rcases hm with ⟨e, he, rfl⟩ | rfl
          · exact hvac e (List.mem_append_left _ he)
          · exact hvac ex (by simp))
      (by
        intro first rest heq
        rw [hinit]
        cases route with
        | nil =>
            simp only [piece, List.map_nil, List.nil_append, List.cons.injEq] at heq
            rw [← heq.1]; rfl
        | cons e r =>
            simp only [piece, List.map_cons, List.cons_append, List.cons.injEq] at heq
            rw [← heq.1]; rfl)
      hroute
  exact ⟨forced, h0, hpl, fr, hfr⟩

/-! ## The segments as a pass driver -/

/-- **The return segments of pass `FUP.(j+1)` at parity `p`**, as a pass
driver over the pass word (one segment per station; the symbols are not
read).  The east segment (state `true`) starts at the lower path `(31,8,4)`
under the prefix fork; each segment ends with its middle fork at `(-1,8,5)`,
which continues west (nonfinal, blocked by the station cell `(-1,8,6)`) or
starts the head (final, blocked by the head guard `(-1,8,4)`). -/
def routeDriver (j : Fin 9) (p : Bool) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun s _ => (segTable j p s).map decodeEntry
  first := fun s _ => decodeEntry (31, 8, 4, segRow j p s)
  exit := fun _ _ final => decodeEntry (segExit j p final)
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

theorem cellPos_mk (x y z : ℤ) : cellPos ((x, y, z) : Cell) = pos x y z := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The segment driver owes only the kernel checks.** -/
theorem route_obligations (S : System 3 Label) (hphysics : S.glue = physics)
    (j : Fin 9) (p : Bool) :
    (routeDriver j p).Obligations S portIndex where
  head_first := by
    intro s b
    show ((segTable j p s).map decodeEntry).head? = some (decodeEntry (31, 8, 4, segRow j p s))
    rw [List.head?_map, segTable_head]
    rfl
  nodup := by
    intro s b final _
    show ((segTable j p s).map decodeEntry ++ [decodeEntry (segExit j p final)]).map Prod.fst
      |>.Nodup
    have heq : (segTable j p s).map decodeEntry ++ [decodeEntry (segExit j p final)] =
        (segTable j p s ++ [segExit j p final]).map decodeEntry := by
      rw [List.map_append]; rfl
    rw [heq]
    exact nodup_of_cells _ (seg_cells_nodup j p s final)
  route := by
    intro s b final _
    have hraw := rawRouteCheck_sound S hphysics _ _ (seg_check j p s final)
    have heq : (segTable j p s ++ [segExit j p final]).map decodeEntry =
        (routeDriver j p).template s b ++ [(routeDriver j p).exit s b final] := by
      show (segTable j p s ++ [segExit j p final]).map decodeEntry =
        (segTable j p s).map decodeEntry ++ [decodeEntry (segExit j p final)]
      rw [List.map_append]; rfl
    rw [heq] at hraw
    have hset : (([((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))] :
          List Cell).map cellPos).toFinset =
        (routeDriver j p).carried s b final ∪ (routeDriver j p).parent s b final := by
      show _ = ({if final then pos (-1) 8 4 else pos (-1) 8 6} ∪ {pos 31 8 5} :
        Finset (Position 3))
      cases final <;> (ext q; simp [cellPos_mk, or_comm])
    rwa [hset] at hraw
  exit_nonfinal := by
    intro s b b'
    show decodeEntry (31, 8, 4, segRow j p false) =
      translateMove (pos 32 0 0) (decodeEntry (-1, 8, 4, segRow j p false))
    apply Prod.ext
    · show cellPos ((31:ℤ), (8:ℤ), (4:ℤ)) =
        Position.translate (pos 32 0 0) (cellPos ((-1:ℤ), (8:ℤ), (4:ℤ)))
      funext axis
      fin_cases axis <;> simp [cellPos, pos, Position.translate_apply]
    · rfl
  parent_produced := by
    intro s b b' final q hq
    simp only [routeDriver, Finset.mem_singleton] at hq
    subst hq
    obtain ⟨e, he, hecell⟩ := segTable_fork_mem j p s
    refine ⟨decodeEntry e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    show pos 31 8 5 = Position.translate (pos 32 0 0) (cellPos e.cell)
    rw [hecell]
    funext axis
    fin_cases axis <;> simp [pos, cellPos, Position.translate_apply]
  separated := by
    intro k hk s b s' b' q hq q' hq' heq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq'
    have hx := congrFun heq 0
    have hy := congrFun heq 1
    have hz := congrFun heq 2
    simp only [decodeEntry, Position.translate_apply, Driver.origin_apply, cellPos_zero,
      cellPos_one, cellPos_two] at hx hy hz
    simp only [routeDriver, pos] at hx hy hz
    obtain ⟨hlo, hhi⟩ := segTable_x j p s e he
    obtain ⟨hlo', hhi'⟩ := segTable_x j p s' e' he'
    have hk' : (k : ℤ) = 1 := by
      simp at hx
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    rw [hk'] at hx hy hz
    simp at hx hy hz
    apply segTable_apart j p s s' e he (by linarith) e' he' (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  exit_separated := by
    intro k hk s b s' b' _ q hq heq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hx := congrFun heq 0
    simp only [decodeEntry, Position.translate_apply, Driver.origin_apply, cellPos_zero,
      routeDriver, segExit, if_true] at hx
    obtain ⟨hlo, -⟩ := segTable_x j p s e he
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    simp [pos] at hx
    have hx' : (k : ℤ) * 32 + e.cell.1 = -1 := hx
    nlinarith

/-- **The return segments of any FUP pass are forced.**  From a `PassCut` of
the segment driver (every segment's blocker and the east segment's parent
occupied, every segment vacant, the east segment's first tile the unique
enabled move), the segments of the row `b :: w` are one forced prefix
ending at the head's first tile. -/
theorem fup_segments_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics) (hτ : S.temperature = 1)
    (j : Fin 9) (p : Bool) (w : List Bool) (b : Bool) (st : S.State)
    (hcut : (routeDriver j p).PassCut S st true b w) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (routeDriver j p).passSchedule S true (b :: w) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {(routeDriver j p).finalExit true b w} := by
  have hindex : portIndex.checkB S.tileSet = true := by
    rw [hstock]; exact portIndex_check
  exact (routeDriver j p).pass_forced S portIndex (route_obligations S hphysics j p) hindex hτ
    w true b st (by simp [routeDriver]) hcut

#print axioms route_obligations
#print axioms fup_segments_forced

end Tile.Section4.Round3.PassDriverFupRoute
