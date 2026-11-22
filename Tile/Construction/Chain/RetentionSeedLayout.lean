/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.RetentionCommit
import all Tile.Construction.Race.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The affine layout of the R5 macroseed

For every occupied seed cell one wants a block offset `K` from the seed block and a
centred offset `w` that meets only the receiving strip facing the seed block.  This file
proves the box facts behind it, uniformly in `n`, for the **layout** in which every occupied seed
cell is `at_ n p₀ r` for a signed seed-centred offset `r` in one of eight boxes whose corners are
affine in `H = c/2` and `L`.  `at_ n p₀ r` is the the source analysis placement
`origin(c, p₀) + (c/2, c/2, c/2) + r` (`at_eq_origin_add`, which is
`Tile.Construction.Seed.MacroSeedDecode.placeR5` in `Position` form).

## The boxes (signed seed-centred frame; side k is side 0 turned k quarter turns counter-clockwise)

The side-0 branch, from `macroseed.py` (the source analysis §2) and `P13-SEED-PLAN.md` §a: SEEDC
`(0,0,-14)`; trunk and hub `(0,0,-15..-32)`; lane `(0,1..Yb,-32)`, `(-1..Xb,Yb,-32)`,
riser `(Xb,Yb,-31..0)` with `Yb = c+yd-39 = H+75` and `Xb = px-41 = -32L-58`; residue
within `[px-41, px+32L] × [c+yd-38, c+yd+25] × [-2, 18]`, i.e. inside
`[-32L-58, -17] × [H+76, H+139] × [-2, 18]`.  (The residue is the TDN_12 delivered pass
placed at `y₀ = c+yd-17` with `+(0,0,7)` (P13 a3e9dec7), measured at `y ∈ [c+yd-18, c+yd+8]`,
`z ∈ [-1, 18]`; the earlier R4 DRP residue reached `z ≤ 11`.)
So the side-0 branch lies in two boxes:

* in the seed block, `K = 0`: `{0} × [0, H-1] × [-32, -14]`;
* in the north neighbour, `K = (0,1,0)`: `[-32L-58, 0] × [H, H+139] × [-32, 18]`.

The other three sides are the quarter turns `(x,y) ↦ (-y,x)`, except that the cube is
half-open: the turned image of the cell at `y = H` lies at `x = -H` (side 1) or
`y = -H` (side 2), which is still in the seed block.  So `seedBoxes` lists all eight
boxes explicitly, each split at the block boundary.

## Results

* `seedBox_ok`: every `r` in a listed box satisfies `InCube H (r - c·K)` and
  `InStrip H f (r - c·K) → dirOf f = K`, for every `n`.  The proof is `omega` on the
  affine corners, with `H ≥ 32L + 671` from `Tile.Construction.Model.Scale.scaleR5_closed_form`, the
  same route as `strip_of_outside`.

## The Lean macroseed

`Tile.Construction.Seed.MacroSeedProgram.seedLayout_r5` (P13, 23f4e4ae) proves `SeedLayout` for the
emitted program `r5SeedList` from the column templates, for every `n` and every word family of
length `L`.  `seed_layout_check.py` cross-checks the Python `macroseed.build` with the
TDN_12 residue against the same eight boxes: 14 small cases and the real n = 1, 2, 3
seeds (3745223 / 3881691 / 4082699 cells), 0 outside, 0 in a wrong block; the residue
extents relative to `(px, c+yd)` are `y ∈ [-18, 8]`, `z ∈ [-1, 18]`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Native.RetentionHome
open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit
open Tile.ATAM.R5Service
open Tile.Construction.Model.Scale (Pt)

/-- An axis-aligned box `[lo, hi]` of signed seed-centred offsets, with the block
offset `K` (from the seed block) that its cells lie in. -/
structure SeedBox where
  lo : Pt
  hi : Pt
  K : Pt

/-- `r` lies in the box. -/
def InBox (B : SeedBox) (r : Pt) : Prop :=
  B.lo.1 ≤ r.1 ∧ r.1 ≤ B.hi.1 ∧ B.lo.2.1 ≤ r.2.1 ∧ r.2.1 ≤ B.hi.2.1 ∧
    B.lo.2.2 ≤ r.2.2 ∧ r.2.2 ≤ B.hi.2.2

/-- The eight boxes of the R5 macroseed, in the seed block's signed frame, with
`H = c/2` and `L` the word length.  Sides 0..3 (branches into the neighbours
`(0,1,0)`, `(-1,0,0)`, `(0,-1,0)`, `(1,0,0)`), for each first the part in the seed
block and then the part in the neighbour. -/
def seedBoxes (n : ℕ) : List SeedBox :=
  let H := Tile.Construction.Model.Repr.halfScale n
  let L := Lz n
  [ ⟨(0, 0, -32), (0, H - 1, -14), (0, 0, 0)⟩,
    ⟨(-32 * L - 58, H, -32), (0, H + 139, 18), (0, 1, 0)⟩,
    ⟨(-H, 0, -32), (0, 0, -14), (0, 0, 0)⟩,
    ⟨(-H - 139, -32 * L - 58, -32), (-H - 1, 0, 18), (-1, 0, 0)⟩,
    ⟨(0, -H, -32), (0, 0, -14), (0, 0, 0)⟩,
    ⟨(0, -H - 139, -32), (32 * L + 58, -H - 1, 18), (0, -1, 0)⟩,
    ⟨(0, 0, -32), (H - 1, 0, -14), (0, 0, 0)⟩,
    ⟨(H, 0, -32), (H + 139, 32 * L + 58, 18), (1, 0, 0)⟩ ]

/-- The offset of `r` inside block `K`: `r - c·K`. -/
def local_ (n : ℕ) (K r : Pt) : Pt :=
  (r.1 - Tile.Construction.Model.Scale.scaleR5 n * K.1, r.2.1 -
      Tile.Construction.Model.Scale.scaleR5 n * K.2.1,
    r.2.2 - Tile.Construction.Model.Scale.scaleR5 n * K.2.2)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

/-- **Every listed box sits in its block and meets only the strip facing the seed
block**, for every `n`. -/
theorem seedBox_ok (n : ℕ) {B : SeedBox} (hB : B ∈ seedBoxes n) {r : Pt} (hr : InBox B r) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (local_ n B.K r) ∧
      ∀ f : Fin 4, InStrip (Tile.Construction.Model.Repr.halfScale n) f (local_ n B.K r) → dirOf f =
          B.K := by
  have hw := half_ge_width n
  have hc := scale_eq_two_half n
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  obtain ⟨x, y, z⟩ := r
  simp only [seedBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [InBox] at hr <;>
    exact ⟨by simp only [InCube, local_, hc]; omega, fun f hf => by
      simp only [local_, hc] at hf
      fin_cases f <;> simp only [InStrip, dirOf] at hf ⊢ <;> first | rfl | omega⟩

/-- Moving the signed offset to block `K`: `at_ n q r = at_ n (q + K) (r - c·K)`. -/
theorem at_local (n : ℕ) (q : Position 3) (K r : Pt) :
    at_ n q r = at_ n (q + vec K) (local_ n K r) := by
  funext k
  simp only [at_, scaleInt_eq, local_, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

/-- `at_ n q r` is the the source analysis placement `origin(c, q) + (c/2, c/2, c/2) + r`
(`Tile.Construction.Seed.MacroSeedDecode.placeR5` with `q = slice.embed p₀`). -/
theorem at_eq_origin_add (n : ℕ) (q : Position 3) (r : Pt) :
    at_ n q r = Position.translate (Blocks.origin (Tile.Construction.Model.Repr.blockScale n) q)
      (Position.translate (Tile.Construction.Model.Repr.frameShift n) (vec r)) := by
  funext k
  simp only [at_, Position.translate, Blocks.origin, Tile.Construction.Model.Repr.frameShift,
      Pi.add_apply]
  fin_cases k <;> simp [Tile.Construction.Race.Generated.pos, vec] <;> ring

variable {SL : Type} [DecidableEq SL]

/-- **The layout hypothesis**: every occupied seed cell is the placement of a signed
offset in one of the eight boxes. -/
def SeedLayout (n : ℕ) (p₀ : Position 3) (S : System 3 SL) : Prop :=
  ∀ p : Position 3, S.seedState.1 p ≠ none →
    ∃ B ∈ seedBoxes n, ∃ r : Pt, InBox B r ∧ p = at_ n p₀ r

#print axioms seedBox_ok
#print axioms at_eq_origin_add

end Tile.Construction.Chain.RetentionSeedLayout
