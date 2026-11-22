/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.SeamTables
public import Tile.Construction.Passes.Fup.HandoffCheck
public import Tile.Construction.Passes.Fup.ReturnCheckE
public import Tile.Construction.Passes.Fup.ReturnCheckO
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Fup.TemplateTables
import all Tile.Construction.Passes.Fup.RouteShiftBase
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.G4Rows
import all Tile.Construction.Passes.Fup.G4Codec
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Prelude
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
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# FUP.9 → FAN handoff tables (BOARD P11)

`FUP.9`'s head ends at `(-1,18,7)`; its last tile's `zp` face carries FAN
side 0's launch label (`fup_stock.fup_route`: `fan_launch(side, nxt)` after
`FUP.9`).  Its receiver is FAN's launch tile `R1_LU`, frame cell
`(-1,1,1)` of FAN's first station, taken by the generator from
`fan.fan_station` and checked there to be the unique receiver of that label in
FAN's own stock (`gen_round5_fup_lean.py`, `fan_launch_receiver`); it is
`Tile.Construction.Passes.Fup.PieceGenerated.fanLaunchE`/`fanLaunchO`.  FAN's first station
frame is therefore placed exactly where a tenth FUP pass would be,
`(0,17,7)` above `FUP.9`, and FAN's launch sits at `(-1,18,8)` in `FUP.9`'s
westmost station frame.

* `fanLU p`: FAN's launch at parity `!p`, in the frame of `FUP.9` at parity `p`;
* `fan_handoff_check`: the whole head of `FUP.9` followed by `fanLU` passes
  the whole-inventory route check (the last head tile's `zp` has exactly the
  FAN launch tile as receiver);
* `fan_cell_free`: no cell of any `FUP.9` piece is FAN's launch cell
  `(-1,18,8)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.PassTables
open Tile.Construction.Passes.Fup.SeamTables
open Tile.Construction.Passes.Fup.RouteShift
open Tile.Construction.Passes.Fup.TemplateTables (Pl ent par headP headP_ent headP_tmpl tlab_rowOf
  rowOf_lt stockR_of_recvG lastStepT stepPart rawRouteCheckG_cons_cons rawRouteCheckG_snoc
  split_last handoffB)
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases c0_le codeG codeG_shift codeG_decomp
    labG_pass
  nextLab_last stockRowsT_fan bucketG mem_bucketG bucketG_sorted)
open Tile.Construction.Passes.Fup.G4Faces (recvG launch_face lu_face)
open Tile.Construction.Passes.Fup.G4Rows (luLab codeG_base tlab_occ enc0_lu_lt dec0_lu codeG_fan)
open Tile.Construction.Passes.Fup.G4Codec (enc0 enc0_spec)
open Tile.Construction.Passes.Fup.TemplateTables (tlab_launch lu_inj)
open Tile.Construction.Passes.Fup.TypedRows (launchIdx)
open Tile.Construction.Passes.Fup.StockG (fcode_eq_codeG)
open Tile.Construction.Passes.Fup.TypedTables (rowOf)
open Tile.Construction.Passes.Fup.G4Codec (parityBit)
open Tile.Construction.Passes.Fup.Check (idx)
open Tile.Construction.Passes.Lift.Lift1J (Parity)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Checker.FiniteSingletonTrace (directions mem_directions indexBucket)

/-- The stock row of FAN's launch tile at parity `q` (`false` = `e`). -/
def fanRow (q : Bool) : ℕ := if q then 7885 else 7884

theorem fanLaunchE_eq : fanLaunchE = [((-1 : ℤ), (1 : ℤ), (1 : ℤ), fanRow false)] := (rfl)
theorem fanLaunchO_eq : fanLaunchO = [((-1 : ℤ), (1 : ℤ), (1 : ℤ), fanRow true)] := (rfl)

/-- FAN's launch, handed off by `FUP.9` at parity `p`: FAN runs at parity `!p`,
its launch at `(-1,1,1) + (0,17,7)` in `FUP.9`'s westmost station frame. -/
def fanLU (p : Bool) : Entry := (-1, 18, 8, fanRow (!p))

theorem fanLU_cell (p : Bool) : (fanLU p).cell = (nextLU 8 p).cell := (rfl)

/-! ## The handoff to FAN, from the generator

The last head tile of `FUP.9` is pass `0`'s last head tile with its row shifted by `876 · 8`
(`headTable_shift`); its `zp` face carries the launch of its parity, which the last pass relabels to
FAN's launch label `.fan` of the flipped parity (`nextLab_last`), code `7884 + parityBit`.  That
code sits on a `zm` face only on FAN's own launch row: FUP rows carry codes up to `7884` on `zm`,
and a launch label only on `zp` (`launch_face`).  The cells and the blank or blocked faces are pass
`0`'s (`Tile.Construction.Passes.Fup.TemplateTables.handoffB`, checked once in
`Tile.Construction.Passes.Fup.HandoffCheck`). -/

/-- FAN's launch rows carry FAN's launch code on `zm`. -/
theorem codeG_fanRow (k : ℕ) (hk : k < 2) : codeG (7884 + k) 4 = 7885 + k := by
  unfold codeG Tile.Construction.Passes.Fup.G4Rows.labG Tile.Construction.Passes.Fup.G4Rows.faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- `FUP.9`'s launch face carries FAN's launch code of the flipped parity. -/
theorem codeG_launch8 {r : ℕ} (hr : r < 876) {q : Parity} {k : RouteKey}
    (ht : tlab r 5 = some (.inr (q, k, .launch))) :
    codeG (876 * 8 + r) 5 = 7885 + parityBit q.flip := by
  unfold codeG
  rw [labG_pass 8 (by decide) r 5 hr, ht]
  show Tile.Construction.Passes.Fup.G4Codec.enc (Tile.Construction.Passes.Fup.TypedFamily.nextLab
      ⟨8, by decide⟩ q) + 1 = 7885 + parityBit q.flip
  rw [nextLab_last q]
  show 7884 + parityBit q.flip + 1 = 7885 + parityBit q.flip
  omega

/-- **The receivers of `FUP.9`'s launch face**: FAN's launch row of the flipped parity. -/
theorem recvG_fan {r : ℕ} (hr : r < 876) {q : Parity} {k : RouteKey}
    (ht : tlab r 5 = some (.inr (q, k, .launch))) :
    recvG (876 * 8 + r) 5 = [7884 + parityBit q.flip] := by
  have hb : parityBit q.flip ≤ 1 := by cases q <;> decide
  have hc := codeG_launch8 hr ht
  unfold recvG
  rw [hc, if_neg (by omega)]
  show bucketG 4 _ = _
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucketG_sorted _ _)
      (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have h := codeG_fanRow (s - 7884) (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · exfalso
      have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
      have hle := c0_le (s % 876) 4 hm
      rcases codeG_decomp s 4 (by omega) with ⟨-, h⟩ | ⟨-, hc', h⟩ | ⟨-, hl, -, -⟩
      · omega
      · rcases hc' with h8 | h8 <;> omega
      · rcases c0_cases (s % 876) 4 hm with
          ⟨-, h'⟩ | ⟨x, -, -, h', hxlt⟩ | ⟨p', k', hx, -⟩
        · omega
        · omega
        · exact absurd (launch_face _ 4 hm _ hx rfl).1 (by decide)
  · rintro rfl
    exact ⟨by omega, codeG_fanRow _ (by omega)⟩

/-- `rawRouteCheckG_two` for any entry at the placement's cell whose blank faces have no
receiver. -/
theorem rawRouteCheckG_two' (occupied : List Cell) (y : Pl) (e x : Entry) (hc : e.cell = y.1)
    (hnone : ∀ d, y.2 d = none → stockR e.row d = #[])
    (h : lastStepT occupied y x.cell = true) (hr : stockR e.row (cellDir y.1 x.cell) = #[x.row]) :
    rawRouteCheckG stockR occupied [e, x] = true := by
  simp only [lastStepT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hn, hfree⟩, hall⟩ := h
  rw [rawRouteCheckG_cons_cons]
  simp only [stepPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, hc]
  refine ⟨⟨⟨⟨hn, hfree⟩, hr⟩, fun d hd => ?_⟩, rfl⟩
  rcases hall d hd with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (hnone d (Option.isNone_iff_eq_none.mp h))

/-- **`FUP.9`'s head followed by FAN's launch passes the route check.** -/
theorem fan_handoff_check (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]
      (headTable (8 : Fin 9) p ++ [fanLU p]) = true := by
  have hhead :
      rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable (8 : Fin 9) p) = true := by
    cases p
    · exact Tile.Construction.Passes.Fup.ReturnCheckE.head_e 8
    · exact Tile.Construction.Passes.Fup.ReturnCheckO.head_o 8
  have hw := Tile.Construction.Passes.Fup.HandoffCheck.handoffFacts p
  have htab : headTable (8 : Fin 9) p = ((headP (par p)).map ent).map (shiftEntry (876 * 8)) := by
    rw [headTable_shift, ← headP_ent] <;> rfl
  unfold handoffB at hw
  cases hy : (headP (par p)).getLast? with
  | none =>
    rw [hy] at hw
    cases hw
  | some y =>
    rw [hy] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hstep, hdir⟩, hlab⟩ := hw
    have hsplit := split_last _ y hy
    have hymem : y ∈ headP (par p) := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_singleton_self y)
    have hyt := headP_tmpl (par p) y hymem
    have hr0 := rowOf_lt hyt
    have hrecv : recvG (rowOf y.2 + 876 * 8) (idx zp) =
        [7884 + parityBit (par p).flip] := by
      rw [Nat.add_comm (rowOf y.2)]
      exact recvG_fan hr0 ((tlab_rowOf hyt zp).trans hlab)
    have h1 : rawRouteCheckG stockR [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]
        ((((headP (par p)).dropLast.map ent).map (shiftEntry (876 * 8))) ++
          [shiftEntry (876 * 8) (ent y)]) = true := by
      have h := hhead
      rw [rawRouteCheck_eq, htab, hsplit, List.map_append, List.map_append, List.map_singleton,
        List.map_singleton] at h
      exact h
    rw [rawRouteCheck_eq, htab, hsplit, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, List.append_assoc, List.singleton_append]
    apply rawRouteCheckG_snoc _ _ _ _ _ h1
    have hcells : (((headP (par p)).dropLast.map ent).map (shiftEntry (876 * 8))).map Entry.cell =
        (headP (par p)).dropLast.map Prod.fst := by
      rw [List.map_map, List.map_map] <;> rfl
    rw [hcells]
    refine rawRouteCheckG_two' _ y (shiftEntry (876 * 8) (ent y)) (fanLU p) rfl ?_ hstep ?_
    · intro d hd
      apply stockR_of_recvG (l := [])
      have ht : tlab (rowOf y.2) (idx d) = none :=
        (tlab_rowOf hyt d).trans hd
      have hc0 : c0 (rowOf y.2) (idx d) = 0 := by
        unfold c0
        rw [ht] <;> rfl
      have h := codeG_shift 8 (by decide) _ (idx d) hr0 (Or.inr (by omega))
      rw [if_pos hc0] at h
      have h' : codeG (shiftEntry (876 * 8) (ent y)).row (idx d) = 0 := by
        show codeG (rowOf y.2 + 876 * 8) (idx d) = 0
        rw [Nat.add_comm (rowOf y.2)]
        exact h
      unfold recvG
      rw [h', if_pos rfl]
    · show stockR (rowOf y.2 + 876 * 8)
        (cellDir y.1 ((-1 : ℤ), (18 : ℤ), (8 : ℤ))) = #[fanRow (!p)]
      rw [hdir, stockR_of_recvG hrecv]
      cases p <;> rfl

/-! ## Single codes of the stock (no row is evaluated)

The few consumers that name one row's face or one receiver bucket read it here, from the generator:
FAN's launch rows, the LU rows of pass `0`, and FAN's `ln 0` codes, which no `xm` face carries. -/

/-- FAN's launch rows have a blank `xm` face. -/
theorem codeG_fanRow_xm (k : ℕ) (hk : k < 2) : codeG (7884 + k) 0 = 0 := by
  unfold codeG Tile.Construction.Passes.Fup.G4Rows.labG Tile.Construction.Passes.Fup.G4Rows.faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- Off the `zp` face a FUP row carries codes up to `7884` (a launch label sits on `zp` only). -/
theorem codeG_le_of_ne5 (s i : ℕ) (hs : s < 7884) (hi : i ≠ 5) : codeG s i ≤ 7884 := by
  have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hle := c0_le (s % 876) i hm
  rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc', h⟩ | ⟨-, hl, -, -⟩
  · omega
  · rcases hc' with h8 | h8 <;> omega
  · exfalso
    rcases c0_cases (s % 876) i hm with ⟨-, h'⟩ | ⟨x, -, -, h', hxlt⟩ | ⟨p', k', hx, -⟩
    · omega
    · omega
    · exact hi (launch_face _ i hm _ hx rfl).1

/-- The computed receiver bucket of a direction is the generator's (`stockR_toList`'s argument). -/
theorem bucket_toList (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList = bucketG (idx e) u := by
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
  intro x
  rw [mem_bucket, mem_bucketG, fcode_eq_codeG]

/-- A row whose face code is `c + 1` carries label `c` on that face. -/
theorem inventoryTileAt_of_code {s : ℕ} {d : Direction 3} {c : Label}
    (h : codeG s (idx d) = c.val + 1) : inventoryTileAt s d = some c :=
  @faceCode_injective (inventoryTileAt s d) (some c) ((fcode_eq_codeG s d).trans h)

/-- Pass `0`'s LU row carries the LU input on `zm`. -/
theorem lu_zm_code (q : Parity) : codeG (launchIdx q) 4 = enc0 (luLab q) + 1 := by
  have hlt : launchIdx q < 876 := by cases q <;> decide
  have hlu := tlab_launch q
  rw [codeG_base _ 4 hlt]
  rcases c0_cases _ 4 hlt with ⟨h0, -⟩ | ⟨x, hx, -, hc', -⟩ | ⟨p', k', hx, -⟩
  · rw [hlu] at h0
    cases h0
  · rw [hlu] at hx
    cases hx
    exact hc'
  · rw [hlu] at hx
    cases hx

/-- **The `zm` bucket of a pass-`0` LU code**: its LU row alone. -/
theorem lu_bucket (q : Parity) : bucketG 4 (enc0 (luLab q) + 1) = [launchIdx q] := by
  have hE := enc0_lu_lt q
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucketG_sorted _ _)
      (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have h := codeG_fan (s - 7884) 4 (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · rcases codeG_decomp s 4 (by omega) with ⟨-, h⟩ | ⟨hne, -, h⟩ | ⟨-, -, h, -⟩
      · omega
      · have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
        rcases c0_cases (s % 876) 4 hm with
            ⟨-, h'⟩ | ⟨x, hx, hxl, h', hxlt⟩ | ⟨p', k', hx, -⟩
        · exact absurd h' hne
        · have hq : s / 876 = 0 := by omega
          have hxe : enc0 x = enc0 (luLab q) := by omega
          have hx' : x = luLab q := by
            have hs' := (enc0_spec x (tlab_occ _ 4 hm x hx) hxl).2
            rw [← hs', hxe, dec0_lu]
          rw [hx'] at hx
          have hrow : s % 876 = launchIdx q := by
            rcases lu_face _ hm _ hx with h0 | h0
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .even).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
            · rw [h0] at hx
              have he := lu_inj _ _ (Option.some.inj ((tlab_launch .odd).symm.trans hx))
              rw [h0, ← he]
              all_goals rfl
          omega
        · exact absurd (launch_face _ 4 hm _ hx rfl).1 (by decide)
      · omega
  · rintro rfl
    exact ⟨by cases q <;> decide, lu_zm_code q⟩

/-- The computed `zm` bucket of a pass-`0` LU code. -/
theorem zm_bucket_lu (q : Parity) :
    indexBucket (directionRows zm) (enc0 (luLab q) + 1) = #[launchIdx q] := by
  apply Array.toList_inj.mp
  rw [bucket_toList]
  exact lu_bucket q

/-- No `xm` face carries FAN's `ln 0` codes `7887`, `7888` (they sit on FAN's launch rows' `xp`). -/
theorem xm_bucket_fanLn (b : ℕ) (hb : b < 2) :
    indexBucket (directionRows xm) (7887 + b) = #[] := by
  apply Array.toList_inj.mp
  rw [bucket_toList]
  show bucketG 0 (7887 + b) = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  rw [mem_bucketG] at hs
  obtain ⟨hs, hc⟩ := hs
  by_cases hfan : 7884 ≤ s
  · have h := codeG_fanRow_xm (s - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h
    omega
  · have := codeG_le_of_ne5 s 0 (by omega) (by decide)
    omega

/-- Pass `0`'s LU rows carry the LU inputs on `zm`. -/
theorem lu_zm (q : Parity) :
    inventoryTileAt (launchIdx q) zm = some ⟨enc0 (luLab q), by have := enc0_lu_lt q; omega⟩ :=
  inventoryTileAt_of_code (d := zm) (lu_zm_code q)

end Tile.Construction.Passes.Fup.FanTables
