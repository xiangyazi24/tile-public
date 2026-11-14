/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Program
public import Tile.Section4.Round3.MacroSeedR5Glue
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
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
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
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
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Data.Fintype.Inv
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Set.Defs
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
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.ExistsUnique
import all Mathlib.Logic.Equiv.Defs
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
# P13: the R5 macroseed program is a valid seed (`SeedValid index 1`), for every `n`

`MacroSeedR5Program.r5Program` lists the `SEEDC` at the placed race centre and the
placed `seedRelM` cells (trunk and hub; per active side `k` the turned lane and the turned
TDN_12 residue branch), with tile ids left as parameters.  This file fixes those ids to
the platform numbering of explicit physical tiles and proves the consumer field
`R5CodeData.seedValid : program.SeedValid index 1` (`P13-SEED-PLAN.md` §A), uniformly in
the target size `n`, the branch mask and the four words.

## The tiles (plan §A, hostile review the source analysis items 1, 6, 7)

Every tile is built in the side-`S` frame over the `SeedColumns` natural-number labels
(`0..5` = `SEED:xm..zp`, `≥ 6` runtime), with face codes `a + 1` for label `a`:

* the centre component (`centreM`): `SEEDC` at `(0,0,-14)` with `zm = SEED:zm`; the
  trunk `(0,0,-15..-31)` with `zp = zm = SEED:zm`; the hub `(0,0,-32)` with
  `zp = SEED:zm` and one child face per active side `k`, in the direction
  `D_k = ρᵏ(yp)` carrying `SEED:D_k` (`hubE mask`, 16 variants);
* the side-`S` lane (`laneM`): north leg `(0,y,-32)` with `ym = yp = SEED:yp`, the turn
  `(0,Yb,-32)` with `ym = SEED:yp`, `xm = SEED:xm`, west leg with `xp = xm = SEED:xm`, the
  corner `(Xb,Yb,-32)` with `xp = SEED:xm`, `zp = SEED:zp`, and the riser
  `(Xb,Yb,-31..6)` with `zm = zp = SEED:zp`; the riser top meets the branch head
  (`MacroSeedR5Branch.headEntry`, `zm = SEED:zp`) at `(Xb,Yb,7)`;
* the residue branch: the `SeedColumns` manifest of the branch templates.

Bond convention: both faces of a parent→child bond carry `SEED:d`, `d` the parent→child
direction.  A side-`k` piece is moved by the quarter turn `qt k` and relabelled by
`sideLabel k` (private `d ↦ (ρᵏ d, 0)`, runtime `a ↦ (a, k)`); the centre component is
relabelled by `sideLabel 0`.  All labels then go to the platform by one map
`ι : ℕ × Fin 4 → L`.  The emitted manifest is `fullM`, and the program id of the cell at
signed offset `r` is the platform index of the exact tile `fullM` has at `placeR5 n y₀ r`
(`r5Tid`), so `decodeSeed` returns exactly `fullM.raw` (`decodeSeed_eq_raw`).

## The proof, uniform in `n` and the words

* `positions_nodup`: `rel_nodup` in the signed frame (lane segments are arithmetic
  ranges, the residue is `seedManifest_position_nodup`, the riser meets the residue
  columns only at the head's `(x, y)`, where the head is at `z = 7` above the riser top;
  the four sides lie in four disjoint quadrants `Quad k`, and the trunk is on the
  `z` axis), then the placement is a translation.
* connectivity: every piece reaches its root by explicit bond chains (`centre_reach`,
  `north_reach`, `west_reach`, `riser_reach`, `head_reach`, and the residue by
  `SeedColumns.reach_root`), each moved by `MacroSeedR5Glue.reach_move` (only positivity
  of relabelled glues is needed), plus one hub–lane bond per active side
  (`hub_edge`).  `bindingConnected_of_reach_root` and `stable_one_of_bindingConnected`
  give `Stable 1`, and `bindingConnected_gridConnected` gives `IsAssembly`.

The hypotheses of the headline `r5Seed_valid` are the stock (`hstockC`, `hstockS`: the
finitely many relabelled key tiles are platform tiles), glue positivity (`hglue`), and
the word length.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Valid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation
open Tile.Section4.Round3.SeedColumns (Entry physics dirOf dirIndex opp dx dy dz decodePort
  seedManifest mem_seedManifest cellPos colCell colTemplate)
open Tile.Section4.Round3.MacroSeedR5Glue (moveCell movedM move mapTile Reach)
open Tile.Section4.Round3.MacroSeedR5Census (pos rho trunk lanePath laneX laneY)
open Tile.Section4.Round3.MacroSeedR5Lane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)
open Tile.Section4.Round3.MacroSeedR5Program (seedRelM r5SeedList r5Program posCode
  position_posCode centreRel)
open Tile.Section4.Round3.MacroSeedR5Decode (placeR5)
open Tile.Section4.Round3.MacroSeedR5Branch (branchTemplates branchTemplates_checks
  branchTemplates_bounds headEntry head_mem)
open Tile.Section4.Round3.RetentionR5Home (Lz)

/-! ## 1. Small geometry -/

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem step_eq {k : ℕ} (hk : k < 6) (x y z : ℤ) :
    Position.translate (dirOf k).step (pos x y z) = pos (x + dx k) (y + dy k) (z + dz k) := by
  rw [SeedColumns.step_dirOf hk]
  funext i
  fin_cases i <;> simp [Position.translate, SeedColumns.pos] <;> ring

theorem step0 (x y z : ℤ) : Position.translate (dirOf 0).step (pos x y z) = pos (x - 1) y z := by
  rw [step_eq (by norm_num)]; exact pos_ext (by show x + -1 = x - 1; ring) (add_zero y) (add_zero z)

theorem step1 (x y z : ℤ) : Position.translate (dirOf 1).step (pos x y z) = pos (x + 1) y z := by
  rw [step_eq (by norm_num)]; exact pos_ext rfl (add_zero y) (add_zero z)

theorem step2 (x y z : ℤ) : Position.translate (dirOf 2).step (pos x y z) = pos x (y - 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (by show y + -1 = y - 1; ring) (add_zero z)

theorem step3 (x y z : ℤ) : Position.translate (dirOf 3).step (pos x y z) = pos x (y + 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) rfl (add_zero z)

theorem step4 (x y z : ℤ) : Position.translate (dirOf 4).step (pos x y z) = pos x y (z - 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) (by show z + -1 = z - 1; ring)

theorem step5 (x y z : ℤ) : Position.translate (dirOf 5).step (pos x y z) = pos x y (z + 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) rfl

/-- The quarter turn of side `k` (`comp.rot_vec`, `ρ(x,y,z) = (-y,x,z)`, applied `k` times). -/
def qt : Fin 4 → QuarterTurn
  | 0 => .zero
  | 1 => .one
  | 2 => .two
  | 3 => .three

theorem qt_zero : qt 0 = .zero := rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem rotate_axis (q : QuarterTurn) (z : ℤ) : q.rotatePosition (pos 0 0 z) = pos 0 0 z := by
  cases q <;> funext i <;> fin_cases i <;> simp [QuarterTurn.rotatePosition]

/-- The translation part of the placement: `placeR5 n y₀ r = vOff + r`. -/
def vOff (n : ℕ) (y₀ : Position 2) : Position 3 := placeR5 n y₀ 0

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

/-! ## 2. The explicit side-`S` tiles -/

/-- A seed-private tile given by its six face codes `xm, xp, ym, yp, zm, zp` (`0` blank,
`a + 1` the label `a`); the coordinate and certificate fields are unused. -/
def cE (c0 c1 c2 c3 c4 c5 : ℕ) : Entry := ⟨0, 0, 0, c0, c1, c2, c3, c4, c5, false, 0, false⟩

/-- `SEEDC`: its child, the first trunk cell, is below (`zm = SEED:zm`). -/
def seedcE : Entry := cE 0 0 0 0 5 0
/-- A trunk cell: parent above, child below (`zp = zm = SEED:zm`). -/
def trunkE : Entry := cE 0 0 0 0 5 5
/-- The hub: parent above (`zp = SEED:zm`), a child face `D_k = ρᵏ(yp)` carrying
`SEED:D_k` for each active side (`D_0 = yp`, `D_1 = xm`, `D_2 = ym`, `D_3 = xp`). -/
def hubE (mask : Fin 4 → Bool) : Entry :=
  cE (if mask 1 then 1 else 0) (if mask 3 then 2 else 0) (if mask 2 then 3 else 0)
    (if mask 0 then 4 else 0) 0 5
/-- A north-leg lane cell (`ym = yp = SEED:yp`). -/
def northE : Entry := cE 0 0 4 4 0 0
/-- The turn `(0, Yb, -32)`: parent south, child west. -/
def turnE : Entry := cE 1 0 4 0 0 0
/-- A west-leg lane cell (`xp = xm = SEED:xm`). -/
def westE : Entry := cE 1 1 0 0 0 0
/-- The corner `(Xb, Yb, -32)`: parent east, child above. -/
def cornerE : Entry := cE 0 1 0 0 0 6
/-- A riser cell (`zm = zp = SEED:zp`); the riser top's child is the branch head. -/
def riserE : Entry := cE 0 0 0 0 6 6

/-- Trunk cell `j` (`z = -15 - j`); the last one (`j = 17`, `z = -32`) is the hub. -/
def trunkT (mask : Fin 4 → Bool) (j : ℕ) : Entry := if j = 17 then hubE mask else trunkE

/-- North-leg cell `j` (`y = j + 1`); the last one is the turn. -/
def northT (n : ℕ) (j : ℕ) : Entry := if (j : ℤ) + 1 = laneY n then turnE else northE

/-- West-leg cell `j` (`x = -(j + 1)`); the last one is the corner. -/
def westT (n : ℕ) (j : ℕ) : Entry := if (j : ℤ) + 1 = -laneX n then cornerE else westE

theorem trunkT_17 (mask : Fin 4 → Bool) : trunkT mask 17 = hubE mask := if_pos rfl

theorem trunkT_code5 (mask : Fin 4 → Bool) (j : ℕ) : (trunkT mask j).code 5 = 5 := by
  unfold trunkT; split <;> rfl

theorem trunkT_of_ne (mask : Fin 4 → Bool) {j : ℕ} (h : j ≠ 17) : trunkT mask j = trunkE := by
  unfold trunkT; rw [if_neg h]

theorem northT_code2 (n j : ℕ) : (northT n j).code 2 = 4 := by
  unfold northT; split <;> rfl

theorem westT_code1 (n j : ℕ) : (westT n j).code 1 = 1 := by
  unfold westT; split <;> rfl

/-- The centre component: `SEEDC`, the trunk and the hub. -/
def centreM (mask : Fin 4 → Bool) : Manifest 3 ℕ :=
  ⟨centreRel, seedcE.tile⟩ ::
    (List.range 18).map fun j : ℕ => ⟨pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩

def northCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos 0 ((j : ℤ) + 1) (-32), (northT n j).tile⟩
def westCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos (-((j : ℤ) + 1)) (laneY n) (-32), (westT n j).tile⟩
def riserCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos (laneX n) (laneY n) (-31 + (j : ℤ)), riserE.tile⟩

/-- The side-`S` lane, cell for cell over `lanePath`. -/
def laneM (n : ℕ) : Manifest 3 ℕ :=
  (List.range (laneY n).toNat).map (northCell n) ++
    (List.range (-laneX n).toNat).map (westCell n) ++ (List.range 38).map (riserCell n)

/-- The side-`S` residue branch. -/
abbrev resM (n : ℕ) (w : List Bool) : Manifest 3 ℕ := seedManifest branchTemplates (resOrigin n) w

/-- Its positions. -/
abbrev resPos (n : ℕ) (w : List Bool) : List (Position 3) := (resM n w).map (·.position)

/-- One side-`S` piece: the lane and the residue branch. -/
def pieceM (n : ℕ) (w : List Bool) : Manifest 3 ℕ := laneM n ++ resM n w

/-- The side label map: private `SEED:d ↦ (ρᵏ d, 0)`, runtime `a ↦ (a, sideIdx k)`.
Branch `k` is turned by `qt k = rhoPow (sideIdx k)` and serves the edge `(y₀, sideIdx k)`,
so its runtime labels carry the frame tag of the side it serves (seed odd-branch repair,
`.tilecc/plans/SEED-ODD-BRANCH-REPAIR.md`, option a1; on the even sides `sideIdx k = k`). -/
def sideLabel (k : Fin 4) (a : ℕ) : ℕ × Fin 4 :=
  if a < 6 then (dirIndex ((qt k).rotateDirection (dirOf a)), 0)
  else (a, MacroSeedR5Lane.sideIdx k)

/-- The side-`S` key tiles. -/
def laneTiles : List SeedColumns.PTile :=
  [northE.tile, turnE.tile, westE.tile, cornerE.tile, riserE.tile]

/-- A side-`S` key: a lane tile or a residue-template tile. -/
def SideKey (t : SeedColumns.PTile) : Prop :=
  t ∈ laneTiles ∨ t ∈ SeedColumns.tileSet branchTemplates

/-- The centre key tiles for the mask. -/
def centreTiles (mask : Fin 4 → Bool) : List SeedColumns.PTile :=
  [seedcE.tile, trunkE.tile, (hubE mask).tile]

/-! ## 3. Positions -/

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = ReprR5.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [SeedColumns.colCell, cellPos, resOrigin, SeedColumns.pos, MacroSeedR5Census.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length = ScaleR5.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [MacroSeedR5Census.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    SeedColumns.seedManifest_position_nodup branchTemplates_checks (resOrigin n) w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [MacroSeedR5Census.pos] at h2; omega
  · simp [MacroSeedR5Census.pos] at h2; omega
  · simp [MacroSeedR5Census.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := SeedColumns.colTemplate_lo branchTemplates_checks w (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

/-- The four side regions, after the turn `ρᵏ`. -/
def Quad : Fin 4 → Position 3 → Prop
  | 0, p => p 0 ≤ 0 ∧ 1 ≤ p 1
  | 1, p => p 0 ≤ -1 ∧ p 1 ≤ 0
  | 2, p => 0 ≤ p 0 ∧ p 1 ≤ -1
  | 3, p => 1 ≤ p 0 ∧ 0 ≤ p 1

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

/-- The side cells of `seedRelM`. -/
abbrev sides (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) : List (Position 3) :=
  (List.finRange 4).flatMap fun k =>
    if mask k then (lanePath n ++ resPos n (words k)).map (rho k) else []

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [MacroSeedR5Census.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

/-! ## 4. Bond chains in the side-`S` frame -/

/-- A bond across direction `k` between two coded tiles is a restricted positive edge. -/
theorem edgeE {A : RawAssembly 3 (GluePort ℕ)} {p q : Position 3} {e e' : Entry} {k : ℕ}
    (hk : k < 6) (hq : q = Position.translate (dirOf k).step p)
    (hp : A p = some e.tile) (hq' : A q = some e'.tile) (hne : e.code k ≠ 0)
    (heq : e.code k = e'.code (opp k)) :
    RestrictedEdge (Bonded physics.interactionLaw A) A.support p q := by
  subst hq
  refine ⟨by simp [Configuration.support, hp], by simp [Configuration.support, hq'], ?_⟩
  refine ⟨Face.based p (dirOf k), rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength
  simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hp, hq']
  exact SeedColumns.bond_pos hk hne heq

theorem reach_symm {β : Type} {law : Model.InteractionLaw β} {A : RawAssembly 3 β}
    {p q : Position 3} (h : Reach law A p q) : Reach law A q p :=
  Geometry.reflTransGen_symm_of_symm (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) h

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)
include hC

theorem rawC_seedc : (centreM mask).raw (pos 0 0 (-14)) = some seedcE.tile := by
  rw [← centreRel_eq]
  exact Manifest.raw_apply_of_mem_of_position_nodup (cell := ⟨centreRel, seedcE.tile⟩)
    List.mem_cons_self hC

theorem rawC_trunk {j : ℕ} (hj : j < 18) :
    (centreM mask).raw (pos 0 0 (-15 - (j : ℤ))) = some (trunkT mask j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup
    (cell := ⟨pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) hC

/-- **The trunk and hub reach `SEEDC`.** -/
theorem centre_reach : ∀ j : ℕ, j < 18 →
    Reach physics.interactionLaw (centreM mask).raw (pos 0 0 (-15 - (j : ℤ))) (pos 0 0 (-14)) := by
  intro j
  induction j with
  | zero =>
      intro hj
      refine Relation.ReflTransGen.single (edgeE (k := 5) (by norm_num) ?_
        (rawC_trunk mask hC hj) (rawC_seedc mask hC) ?_ ?_)
      · rw [step5]; exact pos_ext rfl rfl (by norm_num)
      · rw [trunkT_code5]; norm_num
      · rw [trunkT_code5]; rfl
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 5) (by norm_num) ?_
        (rawC_trunk mask hC hj) (rawC_trunk mask hC (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step5]; exact pos_ext rfl rfl (by push_cast; ring)
      · rw [trunkT_code5]; norm_num
      · rw [trunkT_code5, trunkT_of_ne mask (by omega)]; rfl

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)
include hP

theorem rawP_north {j : ℕ} (hj : (j : ℤ) < laneY n) :
    (pieceM n w).raw (pos 0 ((j : ℤ) + 1) (-32)) = some (northT n j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := northCell n j)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))) hP

theorem rawP_west {j : ℕ} (hj : (j : ℤ) < -laneX n) :
    (pieceM n w).raw (pos (-((j : ℤ) + 1)) (laneY n) (-32)) = some (westT n j).tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := westCell n j)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))) hP

theorem rawP_riser {j : ℕ} (hj : j < 38) :
    (pieceM n w).raw (pos (laneX n) (laneY n) (-31 + (j : ℤ))) = some riserE.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := riserCell n j)
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) hP

theorem rawP_res {c : SeedCell 3 ℕ} (hc : c ∈ resM n w) :
    (pieceM n w).raw c.position = some c.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (List.mem_append_right _ hc) hP

/-- The lane's root: its first cell `(0, 1, -32)`, the hub's child. -/
abbrev lane1 : Position 3 := pos 0 1 (-32)

theorem north_reach : ∀ j : ℕ, (j : ℤ) < laneY n →
    Reach physics.interactionLaw (pieceM n w).raw (pos 0 ((j : ℤ) + 1) (-32)) lane1 := by
  intro j
  induction j with
  | zero => intro _; simp only [Nat.cast_zero, zero_add]; exact Relation.ReflTransGen.refl
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 2) (by norm_num) ?_
        (rawP_north n w hP hj) (rawP_north n w hP (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step2]; exact pos_ext rfl (by push_cast; ring) rfl
      · rw [northT_code2]; norm_num
      · rw [northT_code2, northT, if_neg (by push_cast at hj ⊢; omega)]; rfl

theorem west_reach : ∀ j : ℕ, (j : ℤ) < -laneX n →
    Reach physics.interactionLaw (pieceM n w).raw (pos (-((j : ℤ) + 1)) (laneY n) (-32)) lane1 := by
  have hY := laneY_pos n
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n := ⟨(laneY n - 1).toNat, by omega⟩
  intro j
  induction j with
  | zero =>
      intro hj
      have hturn := rawP_north n w hP (j := j0) (by omega)
      rw [hj0] at hturn
      refine Relation.ReflTransGen.head (edgeE (k := 1) (by norm_num) ?_
        (rawP_west n w hP hj) hturn ?_ ?_) ?_
      · rw [step1]; exact pos_ext (by norm_num) rfl rfl
      · rw [westT_code1]; norm_num
      · rw [westT_code1, northT, if_pos hj0]; rfl
      · have := north_reach n w hP j0 (by omega)
        rwa [hj0] at this
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 1) (by norm_num) ?_
        (rawP_west n w hP hj) (rawP_west n w hP (j := j) (by omega)) ?_ ?_) (ih (by omega))
      · rw [step1]; exact pos_ext (by push_cast; ring) rfl rfl
      · rw [westT_code1]; norm_num
      · rw [westT_code1, westT, if_neg (by push_cast at hj ⊢; omega)]; rfl

theorem riser_reach : ∀ j : ℕ, j < 38 →
    Reach physics.interactionLaw (pieceM n w).raw (pos (laneX n) (laneY n) (-31 + (j : ℤ))) lane1 := by
  have hX := laneX_neg n
  obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, (j1 : ℤ) + 1 = -laneX n := ⟨(-laneX n - 1).toNat, by omega⟩
  intro j
  induction j with
  | zero =>
      intro hj
      have hcorner := rawP_west n w hP (j := j1) (by omega)
      rw [show pos (-((j1 : ℤ) + 1)) (laneY n) (-32) = pos (laneX n) (laneY n) (-32) from
        pos_ext (by omega) rfl rfl] at hcorner
      refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_
        (rawP_riser n w hP hj) hcorner ?_ ?_) ?_
      · rw [step4]; exact pos_ext rfl rfl (by norm_num)
      · decide
      · rw [westT, if_pos hj1]; rfl
      · have := west_reach n w hP j1 (by omega)
        rwa [show pos (-((j1 : ℤ) + 1)) (laneY n) (-32) = pos (laneX n) (laneY n) (-32) from
          pos_ext (by omega) rfl rfl] at this
  | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_
        (rawP_riser n w hP hj) (rawP_riser n w hP (j := j) (by omega)) (by decide) rfl)
        (ih (by omega))
      rw [step4]; exact pos_ext rfl rfl (by push_cast; ring)

omit hP in
/-- The branch head sits at `(Xb, Yb, 7)`, just above the riser top. -/
theorem head_pos : cellPos (resOrigin n) 0 headEntry = pos (laneX n) (laneY n) 7 := by
  funext i
  fin_cases i <;>
    simp [cellPos, resOrigin, SeedColumns.pos, MacroSeedR5Census.pos, headEntry, laneX_eq,
      laneY_eq] <;> ring

omit hP in
theorem head_mem_col : headEntry ∈ colTemplate branchTemplates w 0 := by
  show headEntry ∈ branchTemplates _ true _
  exact head_mem _ _

omit hP in
theorem w_ne_nil (hlen : w.length = ScaleR5.wordLengthR5 n) : w ≠ [] := by
  intro h
  rw [h] at hlen
  simp [ScaleR5.wordLengthR5, ScaleR5.wordLength] at hlen

theorem head_reach (hlen : w.length = ScaleR5.wordLengthR5 n) :
    Reach physics.interactionLaw (pieceM n w).raw (cellPos (resOrigin n) 0 headEntry) lane1 := by
  have hw := w_ne_nil n w hlen
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  have hhead := rawP_res n w hP (c := colCell (resOrigin n) 0 headEntry)
    (mem_seedManifest.mpr ⟨0, hL, headEntry, head_mem_col w, rfl⟩)
  change (pieceM n w).raw (cellPos (resOrigin n) 0 headEntry) = some headEntry.tile at hhead
  have htop := rawP_riser n w hP (j := 37) (by norm_num)
  rw [head_pos n] at hhead ⊢
  refine Relation.ReflTransGen.head (edgeE (k := 4) (by norm_num) ?_ hhead htop (by decide) rfl)
    (riser_reach n w hP 37 (by norm_num))
  rw [step4]; exact pos_ext rfl rfl (by norm_num)

/-- **Every cell of a side-`S` piece reaches the lane root**, for every word of length `L`. -/
theorem piece_reach (hlen : w.length = ScaleR5.wordLengthR5 n) :
    ∀ c ∈ pieceM n w, Reach physics.interactionLaw (pieceM n w).raw c.position lane1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hq : c.position ∈ lanePath n := by
      rw [← laneM_pos]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases mem_lanePath hq with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ <;> rw [h]
    · exact north_reach n w hP j hj
    · exact west_reach n w hP j hj
    · exact riser_reach n w hP j hj
  · have hw := w_ne_nil n w hlen
    have hL : 0 < w.length := List.length_pos_iff.mpr hw
    obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
    have hsub : Configuration.IsSubconfiguration (resM n w).raw (pieceM n w).raw :=
      MacroSeedR5Glue.raw_isSub_of_subset (fun c hc => List.mem_append_right _ hc) hP
    have h1 := MacroSeedR5Glue.reach_mono hsub
      (SeedColumns.reach_root branchTemplates_checks (resOrigin n) w hw hi he)
    have h2 := MacroSeedR5Glue.reach_mono hsub
      (SeedColumns.reach_root branchTemplates_checks (resOrigin n) w hw hL
        (head_mem_col w))
    exact (reach_symm h1).trans (h2.trans (head_reach n w hP hlen))

end Piece

/-! ## 5. The emitted manifest over the platform labels -/

section Platform

variable {L : Type} [DecidableEq L]

/-- **The emitted macroseed manifest**: the centre component (no turn, labels
`sideLabel 0`) and, per active side `k`, the side-`S` piece turned by `qt k` and relabelled
by `sideLabel k`, all translated to the seed block and mapped to the platform by `ι`. -/
def fullM (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) : Manifest 3 L :=
  movedM .zero (vOff n y₀) (ι ∘ sideLabel 0) (centreM mask) ++
    (List.finRange 4).flatMap fun k =>
      if mask k then movedM (qt k) (vOff n y₀) (ι ∘ sideLabel k) (pieceM n (words k)) else []

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}
variable (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

theorem centreM_nodup : ((centreM mask).map SeedCell.position).Nodup := by
  rw [centreM_pos]
  have h := rel_nodup n words mask hlen
  rw [seedRelM_eq, ← List.cons_append] at h
  exact (List.nodup_append.mp h).1

omit hlen in
theorem pieceM_nodup (w : List Bool) :
    ((pieceM n w).map SeedCell.position).Nodup := by
  rw [pieceM_pos]; exact side_nodup n w

omit [DecidableEq L] hlen in
theorem mem_fullM_centre {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    moveCell .zero (vOff n y₀) (ι ∘ sideLabel 0) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

omit [DecidableEq L] hlen in
theorem mem_fullM_side {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k, List.mem_finRange k, by rw [if_pos hm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩)

theorem fullM_sub_centre :
    Configuration.IsSubconfiguration
      (movedM .zero (vOff n y₀) (ι ∘ sideLabel 0) (centreM mask)).raw
      (fullM ι n y₀ mask words).raw :=
  MacroSeedR5Glue.raw_isSub_of_subset (fun _ hc => List.mem_append_left _ hc)
    (fullM_nodup hlen)

theorem fullM_sub_side {k : Fin 4} (hm : mask k = true) :
    Configuration.IsSubconfiguration
      (movedM (qt k) (vOff n y₀) (ι ∘ sideLabel k) (pieceM n (words k))).raw
      (fullM ι n y₀ mask words).raw := by
  refine MacroSeedR5Glue.raw_isSub_of_subset (fun c hc => ?_) (fullM_nodup hlen)
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact mem_fullM_side hm hc0

theorem raw_fullM_moved {k : QuarterTurn} {f : ℕ → L} {c : SeedCell 3 ℕ}
    (hc : moveCell k (vOff n y₀) f c ∈ fullM ι n y₀ mask words) :
    (fullM ι n y₀ mask words).raw (move k (vOff n y₀) c.position) =
      some (mapTile f (rotateTile k c.tile)) :=
  Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

end Platform

/-! ## 6. The hub–lane bonds -/

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

/-- The hub's child direction toward side `k`. -/
abbrev hubDir (k : Fin 4) : Direction 3 := (qt k).rotateDirection (dirOf 3)

theorem hubDir_idx : ∀ k : Fin 4, dirIndex (hubDir k) = ![3, 0, 2, 1] k := by decide

theorem hubDir_idx_lt (k : Fin 4) : dirIndex (hubDir k) < 6 := SeedColumns.dirIndex_lt _

theorem hub_code {mask : Fin 4 → Bool} {k : Fin 4} (hm : mask k = true) :
    (hubE mask).code (dirIndex (hubDir k)) = dirIndex (hubDir k) + 1 := by
  rw [hubDir_idx]
  fin_cases k <;> simp_all [hubE, cE, Entry.code]

theorem lane1_move (k : Fin 4) (v : Position 3) :
    move (qt k) v (pos 0 1 (-32)) =
      Position.translate (hubDir k).step (move .zero v (pos 0 0 (-32))) := by
  have h1 : pos 0 1 (-32) = Position.translate (dirOf 3).step (pos 0 0 (-32)) := by
    rw [step3]; exact pos_ext rfl (by norm_num) rfl
  unfold move
  rw [h1, QuarterTurn.rotate_step, rotate_axis, rotate_axis, Position.translate_commute]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond between two tiles with matching glue across `dir`. -/
theorem edgeL {A : RawAssembly 3 (GluePort L)} {p q : Position 3} {dir : Direction 3}
    {t u : PhysicalTile 3 L} {a : L} (hq : q = Position.translate dir.step p)
    (hp : A p = some t) (hq' : A q = some u) (ht : t dir = some a) (hu : u dir.opposite = some a)
    (hs : 0 < G.strength a) :
    RestrictedEdge (Bonded G.interactionLaw A) A.support p q := by
  subst hq
  refine ⟨by simp [Configuration.support, hp], by simp [Configuration.support, hq'], ?_⟩
  refine ⟨Face.based p dir, rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength
  simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hp, hq']
  unfold bondStrength
  rw [ht, hu]
  simp [GluePhysics.interactionLaw, GluePhysics.bond, hs]

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

/-- **The hub bonds to the first lane cell of every active side.** -/
theorem hub_edge (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    (hglue : ∀ a, 0 < G.strength (ι a)) {k : Fin 4} (hm : mask k = true) :
    RestrictedEdge (Bonded G.interactionLaw (fullM ι n y₀ mask words).raw)
      (fullM ι n y₀ mask words).raw.support
      (move .zero (vOff n y₀) (pos 0 0 (-32))) (move (qt k) (vOff n y₀) (pos 0 1 (-32))) := by
  have hhubc : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have hhub := raw_fullM_moved hlen (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) hhubc)
  rw [show pos 0 0 (-15 - ((17 : ℕ) : ℤ)) = pos 0 0 (-32) from pos_ext rfl rfl (by norm_num)]
    at hhub
  have hlanec : northCell n 0 ∈ pieceM n (words k) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := laneY_pos n; omega), rfl⟩)))
  have hlane := raw_fullM_moved hlen (mem_fullM_side (ι := ι) (y₀ := y₀) hm hlanec)
  rw [show (northCell n 0).position = pos 0 1 (-32) from pos_ext rfl (by norm_num) rfl] at hlane
  refine edgeL (lane1_move k _) hhub hlane (a := ι (dirIndex (hubDir k), 0)) ?_ ?_ (hglue _)
  · -- the hub face
    simp only [mapTile, rotateTile_zero, trunkT_17, Entry.tile]
    rw [hub_code hm]
    simp [decodePort, sideLabel, hubDir_idx_lt k, qt_zero, rotateDirection_zero,
      SeedColumns.dirOf_dirIndex]
  · -- the lane face
    simp only [mapTile, rotateTile, northCell]
    rw [QuarterTurn.rotateDirection_opposite, QuarterTurn.rotateDirection_inverse,
      SeedColumns.opposite_dirOf (by norm_num)]
    show Option.map _ (decodePort ((northT n 0).code (dirIndex (dirOf (opp 3))))) = _
    rw [SeedColumns.dirIndex_dirOf (by decide), show opp 3 = 2 from rfl, northT_code2]
    simp [decodePort, sideLabel]

end Hub

/-! ## 7. Connectivity of the emitted seed -/

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))
include hlen hglue

/-- The placed `SEEDC`. -/
abbrev rootW (n : ℕ) (y₀ : Position 2) : Position 3 := move .zero (vOff n y₀) (pos 0 0 (-14))

theorem centre_reachW {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    Reach G.interactionLaw (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) c.position)
      (rootW n y₀) := by
  have hC := centreM_nodup (mask := mask) hlen
  have hS : Reach physics.interactionLaw (centreM mask).raw c.position (pos 0 0 (-14)) := by
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [centreRel_eq]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      exact centre_reach mask hC j (List.mem_range.mp hj)
  exact MacroSeedR5Glue.reach_mono (fullM_sub_centre hlen)
    (MacroSeedR5Glue.reach_move physics G (fun a => hglue _) .zero (vOff n y₀) _ hS)

theorem side_reachW {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    Reach G.interactionLaw (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) c.position)
      (rootW n y₀) := by
  have hP := pieceM_nodup (n := n) (words k)
  have h1 := MacroSeedR5Glue.reach_mono (fullM_sub_side hlen hm)
    (MacroSeedR5Glue.reach_move physics G (fun a => hglue _) (qt k) (vOff n y₀) _
      (piece_reach n (words k) hP (hlen k) c hc))
  have hhub : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have h2 := centre_reachW (y₀ := y₀) hlen hglue hhub
  rw [show (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ).position =
    pos 0 0 (-32) from pos_ext rfl rfl (by norm_num)] at h2
  exact h1.trans (Relation.ReflTransGen.head
    (let e := hub_edge (y₀ := y₀) hlen hglue hm; ⟨e.2.1, e.1, e.2.2.symm⟩) h2)

/-- **The emitted seed is binding-connected**, for every `n`, mask and words of length `L`. -/
theorem fullM_bindingConnected :
    BindingConnected G.interactionLaw (fullM ι n y₀ mask words).raw := by
  refine MacroSeedR5Glue.bindingConnected_of_reach_root (rootW n y₀) (fun p hp => ?_)
  rw [Manifest.support_raw] at hp
  simp only [Manifest.supportFinset, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact centre_reachW hlen hglue hc0
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      exact side_reachW hlen hglue hm hc0
    · rw [if_neg hm] at hk; simp at hk

omit hglue in
theorem rootW_mem :
    rootW n y₀ ∈ (fullM ι n y₀ mask words).raw.support := by
  have h := raw_fullM_moved (ι := ι) (words := words) (mask := mask) (y₀ := y₀) hlen
    (mem_fullM_centre (c := ⟨centreRel, seedcE.tile⟩) List.mem_cons_self)
  rw [centreRel_eq] at h
  simp [Configuration.support, h]

end Connect

/-! ## 8. Program ids and the headline -/

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

open Classical in
/-- The platform id of an optional tile: `idOf` when it is a platform tile, else `0`. -/
noncomputable def tidOf (index : PlatformTileIndex platform) :
    Option (PhysicalTile 3 L) → ℕ
  | some t => if h : t ∈ platform.tileSet then (index.idOf t h : ℕ) else 0
  | none => 0

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

/-- **The program id of the cell at signed offset `r`**: the platform index of the exact
tile the emitted manifest has at `placeR5 n y₀ r`. -/
noncomputable def r5Tid (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L) (n : ℕ)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) (r : Position 3) : ℕ :=
  tidOf index ((fullM ι n y₀ mask words).raw (placeR5 n y₀ r))

/-- **The emitted R5 program with its platform ids.** -/
noncomputable def r5ValidProgram (scalePred : ℕ) (decoder : List (Option ℕ))
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5Program scalePred decoder n y₀ mask words (r5Tid index ι n y₀ mask words centreRel)
    (r5Tid index ι n y₀ mask words)

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := rfl

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact SeedColumns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

/-- **P13 `SeedValid`: the R5 macroseed program is a valid temperature-one seed**, for every
target size `n`, every placement `y₀`, every branch mask and every family of words of the R5
length `L = wordLengthR5 n`.

Hypotheses: `hstockC`/`hstockS` say that the finitely many seed key tiles (`SEEDC`, trunk,
the hub for this mask; the five lane tiles and the residue-template tiles, turned and
relabelled for each active side) are platform tiles under the label map `ι`; `hglue` says
that every glue in the image of `ι` is positive.  No other premise. -/
theorem r5Seed_valid (scalePred : ℕ) (decoder : List (Option ℕ))
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).SeedValid index 1 := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hdec := decodeSeed_eq_raw (index := index) (y₀ := y₀) hlen hstockC hstockS scalePred
    decoder
  have hconn := fullM_bindingConnected (G := platform.glue) (y₀ := y₀) (mask := mask) hlen hglue
  refine
    { coords_length := ?_
      tileId_lt := ?_
      positions_nodup := ?_
      isAssembly := ?_
      stable := ?_ }
  · intro entry hmem
    rw [hseed] at hmem
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hmem
    rfl
  · intro entry hmem
    rw [hseed] at hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    show r5Tid index ι n y₀ mask words r < index.tileCount
    unfold r5Tid
    rw [ht, tidOf_some index htm]
    exact (index.idOf t htm).isLt
  · rw [hseed, List.map_map]
    rw [show ((fun e : SeedPlacementCode => e.position 3) ∘ fun r =>
        (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ : SeedPlacementCode)) =
        placeR5 n y₀ from funext fun r => position_posCode _ _]
    exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  · rw [hdec]
    exact ⟨⟨_, rootW_mem (ι := ι) (words := words) (mask := mask) (y₀ := y₀) hlen⟩,
      bindingConnected_gridConnected hconn⟩
  · rw [hdec]
    exact stable_one_of_bindingConnected hconn

end Program

end Tile.Section4.Round3.MacroSeedR5Valid

#print axioms Tile.Section4.Round3.MacroSeedR5Valid.rel_nodup
#print axioms Tile.Section4.Round3.MacroSeedR5Valid.piece_reach
#print axioms Tile.Section4.Round3.MacroSeedR5Valid.hub_edge
#print axioms Tile.Section4.Round3.MacroSeedR5Valid.fullM_bindingConnected
#print axioms Tile.Section4.Round3.MacroSeedR5Valid.decodeSeed_eq_raw
#print axioms Tile.Section4.Round3.MacroSeedR5Valid.r5Seed_valid
#check @Tile.Section4.Round3.MacroSeedR5Valid.r5Seed_valid
