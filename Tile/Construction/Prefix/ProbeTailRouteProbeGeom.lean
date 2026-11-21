/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailRouteReset
public import Tile.Construction.Prefix.ProbeStation

@[expose] public section


/-!
# Geometry of the PROBE station polylines (P5T, step 4)

The typed PROBE station `Tile.Construction.Prefix.ProbeStation.stationPiece p s b` has two source polylines
whose tiles are given by `toward`: the return path (`Tile.Construction.Prefix.ProbeNativeReturn`, one of
four point lists, chosen by the parity `p` and the written bit `w`) and the guide
(`Tile.Construction.Prefix.ProbeGuide`, one list).  This module reads them at natural-number indices and
proves, as closed checks on these source point lists (no state, label or stock occurs):

* the input face of each return / guide tile differs from its output face, and the input face of
  the next tile is the opposite of the output face (`ret_in_ne_out`, `ret_in_succ`,
  `guide_in_ne_out`, `guide_in_succ`);
* the north17 shift moves the return path across one bridge: `crossesDown` holds exactly at
  `cDown p w`, `crossesIn` exactly at `cDown p w + 1` (`crossesDown_iff`, `crossesIn_iff`);
* consecutive shifted cells are neighbours through the output face, except across the bridge
  (`ret_adj`, `ret_bridge_in`, `ret_bridge_out`), and the guide cells likewise (`guide_adj`).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeTailRoutePt Tile.Construction.Probe.TailRouteReset
open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint
  predecessor successor)
open Tile.Construction.Prefix.ProbeStore (sourceStoreY)
open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)
open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint
  sourcePoint)

/-! ## 1. Return path at natural indices -/

/-- Length of the return path. -/
def rlen (p w : Bool) : ℕ := (returnPoints p w).length

/-- Return point `i`. -/
def rpt (p w : Bool) (i : ℕ) : Pt := (returnPoints p w).getD i (0, 0, 0)

/-- The point before return point `i` (the terminal's last cell at `i = 0`). -/
def rprev (p w : Bool) (i : ℕ) : Pt :=
  if i = 0 then (2, sourceStoreY w, 0) else rpt p w (i - 1)

/-- The point after return point `i` (the LO tail after the last one). -/
def rnext (p w : Bool) (i : ℕ) : Pt :=
  if i + 1 < rlen p w then rpt p w (i + 1) else if p then (7, 1, 0) else (5, 1, 0)

/-- Input face of return tile `i`. -/
def rin (p w : Bool) (i : ℕ) : Direction 3 := toward (rpt p w i) (rprev p w i)

/-- Output face of return tile `i`. -/
def rout (p w : Bool) (i : ℕ) : Direction 3 := toward (rpt p w i) (rnext p w i)

/-- The index of the return tile that crosses down into the shifted region's boundary. -/
def cDown (p w : Bool) : ℕ := if p then (if w then 11 else 7) else (if w then 7 else 3)

theorem rpt_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    returnPoint p w i = rpt p w i.val := by
  unfold returnPoint rpt
  rw [List.getD_eq_getElem]

theorem rprev_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    predecessor p w i = rprev p w i.val := by
  unfold predecessor rprev
  split_ifs <;> first | rfl | (rw [rpt_eq])

theorem rnext_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    successor p w i = rnext p w i.val := by
  unfold successor rnext rlen
  split_ifs with h <;> first | rfl | (rw [rpt_eq])

theorem rlen_val (p w : Bool) : rlen p w =
    if p then (if w then 31 else 29) else (if w then 27 else 25) := by
  cases p <;> cases w <;> decide

theorem rlen_pos (p w : Bool) : 0 < rlen p w := by
  rw [rlen_val]; cases p <;> cases w <;> decide

theorem cDown_lt (p w : Bool) : cDown p w + 2 < rlen p w := by
  rw [rlen_val]; cases p <;> cases w <;> decide

/-- **Return tiles have distinct input and output faces.** -/
theorem ret_in_ne_out (p w : Bool) : ∀ i, i < rlen p w → rin p w i ≠ rout p w i := by
  cases p <;> cases w <;> decide

/-- **The next return tile receives on the opposite face.** -/
private theorem ret_in_succ' (p w : Bool) :
    ∀ i, i < rlen p w - 1 → rin p w (i + 1) = (rout p w i).opposite := by
  cases p <;> cases w <;> decide

theorem ret_in_succ (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) :
    rin p w (i + 1) = (rout p w i).opposite :=
  ret_in_succ' p w i (by omega)

theorem rin_zero (p w : Bool) : rin p w 0 = xm := by
  cases p <;> cases w <;> decide

theorem rout_last (p w : Bool) : rout p w (rlen p w - 1) = xp := by
  cases p <;> cases w <;> decide

theorem rout_cDown (p w : Bool) : rout p w (cDown p w) = ym := by
  cases p <;> cases w <;> decide

theorem rin_cIn (p w : Bool) : rin p w (cDown p w + 1) = yp := by
  cases p <;> cases w <;> decide

theorem crossesDown_nat (p w : Bool) : ∀ i, i < rlen p w →
    decide ((rpt p w i).2.1 = sourceStoreY w ∧ (rnext p w i).2.1 = sourceStoreY w - 1) =
      decide (i = cDown p w) := by
  cases p <;> cases w <;> decide

theorem crossesIn_nat (p w : Bool) : ∀ i, i < rlen p w →
    decide ((rpt p w i).2.1 = sourceStoreY w - 1 ∧ (rprev p w i).2.1 = sourceStoreY w) =
      decide (i = cDown p w + 1) := by
  cases p <;> cases w <;> decide

/-- `crossesDown` holds exactly at `cDown`. -/
theorem crossesDown_iff (p w : Bool) (i : Fin (returnPoints p w).length) :
    crossesDown p w i = decide (i.val = cDown p w) := by
  simp only [crossesDown, rpt_eq, rnext_eq]
  exact crossesDown_nat p w i.val i.isLt

/-- `crossesIn` holds exactly at `cDown + 1`. -/
theorem crossesIn_iff (p w : Bool) (i : Fin (returnPoints p w).length) :
    crossesIn p w i = decide (i.val = cDown p w + 1) := by
  simp only [crossesIn, rpt_eq, rprev_eq]
  exact crossesIn_nat p w i.val i.isLt

/-! ## 2. Shifted cells of the return path -/

/-- The north17 shift of a source point. -/
def shPt (y : ℤ) (a : Pt) : Pt := (a.1, a.2.1 + if y ≤ a.2.1 then 1 else 0, a.2.2)

theorem northShift_cp (y : ℤ) (a : Pt) : northShift y (cp a) = cp (shPt y a) := by
  obtain ⟨x, y', z⟩ := a
  by_cases h : y ≤ y' <;> simp [northShift, cp, shPt, pos, h]

/-- The shifted cell of return tile `i`. -/
def rcell (p w : Bool) (i : ℕ) : Position 3 := cp (shPt (sourceStoreY w) (rpt p w i))

/-- The returning bridge cell. -/
def bridgeCell (p w : Bool) : Position 3 := pos (if p then 5 else 3) (sourceStoreY w) 3

theorem ret_adj_pt (p w : Bool) : ∀ i, i < rlen p w - 1 → i ≠ cDown p w →
    UnitStep (shPt (sourceStoreY w) (rpt p w i)) (shPt (sourceStoreY w) (rpt p w (i + 1))) ∧
    toward (shPt (sourceStoreY w) (rpt p w i)) (shPt (sourceStoreY w) (rpt p w (i + 1))) =
      rout p w i := by
  cases p <;> cases w <;> decide

/-- **Consecutive shifted return cells are neighbours through the output face** (off the
bridge). -/
theorem ret_adj (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) (hc : i ≠ cDown p w) :
    nbr (rcell p w i) (rout p w i) = rcell p w (i + 1) := by
  obtain ⟨hu, ht⟩ := ret_adj_pt p w i (by omega) hc
  unfold rcell
  rw [← ht, probe_toward_eq]
  exact toward_nbr _ _ hu

theorem ret_bridge_pt (p w : Bool) :
    shPt (sourceStoreY w) (rpt p w (cDown p w)) =
      ((if p then 5 else 3), sourceStoreY w + 1, 3) ∧
    shPt (sourceStoreY w) (rpt p w (cDown p w + 1)) =
      ((if p then 5 else 3), sourceStoreY w - 1, 3) := by
  cases p <;> cases w <;> decide

/-- The crossing tile's output face leads to the bridge cell. -/
theorem ret_bridge_in (p w : Bool) :
    nbr (rcell p w (cDown p w)) ym = bridgeCell p w := by
  unfold rcell bridgeCell
  rw [(ret_bridge_pt p w).1]
  simp only [cp]
  rw [nbr_ym]
  congr 1
  ring

/-- The bridge's output face leads to the next return cell. -/
theorem ret_bridge_out (p w : Bool) :
    nbr (bridgeCell p w) ym = rcell p w (cDown p w + 1) := by
  unfold rcell bridgeCell
  rw [(ret_bridge_pt p w).2]
  simp only [cp]
  rw [nbr_ym]

/-! ## 3. The guide -/

/-- Input face of guide tile `i`. -/
def gin (i : Fin 63) : Direction 3 := toward (thisPoint i) (prevPoint i)

/-- Output face of guide tile `i`. -/
def gout (i : Fin 63) : Direction 3 := toward (thisPoint i) (nextPoint i)

theorem guide_in_ne_out : ∀ i : Fin 63, gin i ≠ gout i := by decide

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem gin_zero : gin 0 = xm := by decide

theorem gout_last : gout 62 = xp := by decide

theorem guide_unit : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    UnitStep (thisPoint i) (thisPoint ⟨i.val + 1, h⟩) := by decide

theorem next_eq_this (i : Fin 63) (h : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, h⟩ := rfl

/-- **Consecutive guide cells are neighbours through the output face.** -/
theorem guide_adj (i : Fin 63) (h : i.val + 1 < 63) :
    nbr (cp (thisPoint i)) (gout i) = cp (thisPoint ⟨i.val + 1, h⟩) := by
  unfold gout
  rw [next_eq_this i h, probe_toward_eq]
  exact toward_nbr _ _ (guide_unit i h)

theorem guide_first : thisPoint 0 = (8, 1, 0) := by decide

theorem guide_last : thisPoint 62 = (30, 1, 0) := by decide

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom

#print axioms Tile.Construction.Prefix.ProbeTailRouteProbeGeom.ret_in_succ
#print axioms Tile.Construction.Prefix.ProbeTailRouteProbeGeom.crossesDown_iff
#print axioms Tile.Construction.Prefix.ProbeTailRouteProbeGeom.ret_adj
#print axioms Tile.Construction.Prefix.ProbeTailRouteProbeGeom.guide_adj
