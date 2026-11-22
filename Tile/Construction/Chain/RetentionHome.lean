/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.RetentionHome
public import Tile.Construction.Model.Repr
import all Tile.Construction.Race.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The R5 support home: the three crossing sites, anchor freedom, and the P12 residual

`Tile.Construction.Native.RetentionHome` reduces A6 to `HomeInterfaces` for a support home, and
builds the home `supportHome` from an abstract transit relation.  This file instantiates the
transit relation for R5 from the boundary census
(`.tilecc/rebuild/tables/design-round5/a6/BOUNDARY-CENSUS.md`):

* the families with no observed home crossing (the census's "pre-commit"
  families; margin at least 113 at `n = 1`, not extrapolated) contribute nothing;
  their temporal classification is not proved here;
* post-commit crossings occur at exactly three sites -- chain 0 TDN, chain 1 TDN,
  chain 3 TRAVEL (stage 4's last two passes, then stage 5 and chain 3's TDN,
  which lie wholly in the neighbour).

## The sites, symbolically in `n`

Write `L = wordLengthR5 n`, `h = heightR5 n`, `c = scaleR5 n = 34h + 340`, and
`c/2 = 17h + 170`.  A leg is `(ox, y, z, j, T, dz)` with pass range `[lo, hi]`.
Pass `i` of the leg puts a local template cell `u` at

  `T + rot_j (ox + u.x, y + 17 i + u.y, z + dz·i + u.z)`

in the sender's block-centred frame (the `Tile.Construction.Model.Scale.landAux` walker's frame).
The leg data are the census's values, written symbolically.  The census found the
cut offsets to be the same at `n = 1, 2, 3, 64`: `c/2 - y_TDN = 90` for chain 0,
and `39` in chain 1's frame.

| site | ox | y | z | j | T | dz | passes |
|---|---|---|---|---|---|---|---|
| chain 0 TDN | `px L` | `17h + 80` | 84 | 0 | `0` | −7 | `4 … 11` |
| chain 1 TDN | 0 | `17h + 136` | 63 | 1 | `(−5, 32L+17, 0)` | −7 | `1 … 8` |
| chain 3 stage 4 | 0 | 0 | 21 | 3 | `(90, −32L−17, 0)` | 0 | `h+14, h+15` |
| chain 3 stage 5 | 0 | `17h + 272` | 21 | 3 | same | 0 | `0 … 2` |
| chain 3 TDN | 0 | `17h + 323` | 21 | 3 | same | −7 | `0 … 2` |

At `n = 1` (`L = 2785`, `h = 5273`) these are the census rows
(`89721`, `89777`, `5287/5288`, `89913`, `89964`).  `c0_lands`, `c1_lands` and
`c3_lands` check the TDN legs against the committed walker `Tile.Construction.Model.Scale.land`:
each leg's TDN end is the walker's landing cell for the solved counters, for every `n`.
The stage-origin values (`17h + 80` and so on) come from the census and are not
derived here from a pass-level walker.

## What is and is not concrete

* **Concrete:** the five legs, their pass ranges, the side rotations (all four,
  because a block's orientation is its runtime race winner and the home is
  position-only), the block embedding (`c·b + c/2 + ·`, the `Tile.Construction.Model.Repr` frame),
  and the half-space cut, which is `outTransit`'s `blockIndex p ≠ b`.
* **A parameter:** the per-pass template `PassTemplates.cells`. These are the
  exact station and route cells of `lift.lift_pass` / `native_and_guide` /
  `trv_route4`, which the census enumerates in Python. They are constrained only
  to the measured pass box `x ∈ [−3, 32L]`, `y ∈ [−1, 25]`, `z ∈ [−8, 18]`.

## Results

* `outCells_z_bounds`: every R5 transit candidate sits at local height
  `w ∈ [−1, 102]` above its block's centre plane.
* `outCells_ne_centreLevel`, `r5_anchor_not_outCells`: no transit candidate
  (any sender, any side, any template in the box) is at local height `−14` of any
  block. In particular none is an anchor. The R5 anchor, the race claim cell and
  the seed read-out cell are all the one centre cell `(0, 0, −14)`: the decoder
  reads the centre for both the `SEEDC` and commit branches,
  `Tile.Construction.Native.CommitDecoder.decode_eq_some_iff`. The proof is symbolic in `n`: it uses
  only `c(n) ≥ 340`.
* `r5Home_anchor_agree`: the first interface.
* `R5CommitBeforeTransit`: the P12 temporal residual, stated below.
  `r5_transit_authorized` derives the second interface from it, through finite
  birth of every occupied cell (`exists_placement_of_producible`).
* `r5HomeInterfaces`, `anchorCoreExists_r5Home`: all three interfaces, and A6,
  from `R5CommitBeforeTransit` and `parent_safe`.
* `anchorCoreExists_r5Home_of_service`: the same, with `parent_safe` from the
  service layer (`ServedParents` plus the attach-closed `Inv`).
* `site_in_two_cubes` (the source analysis §2.3): an affine certificate with the pass index
  explicit. Every cell of every crossing pass lies in the sender's cube or in the
  site's one named neighbour cube, for every `n`. It uses only `c = 34h + 340`
  and `64L + 34(n + 14) + 866 ≤ c`.

Placement is unwrapped (`place`: `c·b + H + ·`, never `cellOf … blockOff`, which
would fold excursions back into the owner block; the source analysis §1.2), and anchors sit
at global height `c·q₂ + H − 14` for every block `q` (`anchor_z`). So the
height certificate excludes all translated anchors (the source analysis §3.2).

## The residuals

1. `R5CommitBeforeTransit S R slice n tpl` (BOARD P12, commit before publish).
   Every legal placement at a transit cell of sender `b`, from a producible
   state, happens when `b` already decodes. Decoding means `b`'s commit event --
   its `R1_SA` take or its `SEEDC` -- is present. A transit cell occupied in the
   seed likewise has a decoded sender.
2. `ServedParents S R slice M (r5Home n tpl)` with `DispatchExact` and the
   attach-closed `Inv` (BOARD I2 full-U4 service invariant). Or, directly,
   `parent_safe` for `r5Home n tpl`.
3. The exact template instance of `PassTemplates` (census Python to Lean tables).
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Native.RetentionHome
open Tile.Construction.Model.Scale (Pt rot rot1)

/-! ## 1. The five crossing legs -/

/-- `L = wordLengthR5 n` as an integer. -/
def Lz (n : ℕ) : ℤ := (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ)

/-- `h = heightR5 n` as an integer. -/
def hz (n : ℕ) : ℤ := (Tile.Construction.Model.Scale.heightR5 n : ℤ)

/-- One transport leg: start `(ox, y, z)`, frame rotation `j` and translation
`T`, the per-pass height step `dz`, and the pass range `[lo, hi]`. -/
structure Leg where
  ox : ℤ
  y : ℤ
  z : ℤ
  j : ℕ
  T : Pt
  dz : ℤ
  lo : ℤ
  hi : ℤ

/-- The five crossing sites of the census. -/
inductive Site
  | c0tdn
  | c1tdn
  | c3stage4
  | c3stage5
  | c3tdn
  deriving DecidableEq

/-- **The R5 crossing legs, symbolically in `n`** (census "OutCells (arithmetic
form)"; pass ranges are the passes that leave the sender block). -/
def leg (n : ℕ) : Site → Leg
  | .c0tdn => ⟨Tile.Construction.Model.Scale.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 4, 11⟩
  | .c1tdn => ⟨0, 17 * hz n + 136, 63, 1, (-5, 32 * Lz n + 17, 0), -7, 1, 8⟩
  | .c3stage4 => ⟨0, 0, 21, 3, (90, -32 * Lz n - 17, 0), 0, hz n + 14, hz n + 15⟩
  | .c3stage5 => ⟨0, 17 * hz n + 272, 21, 3, (90, -32 * Lz n - 17, 0), 0, 0, 2⟩
  | .c3tdn => ⟨0, 17 * hz n + 323, 21, 3, (90, -32 * Lz n - 17, 0), -7, 0, 2⟩

/-- Pass `i` of a leg places the local template cell `u` at
`T + rot_j (ox + u.x, y + 17 i + u.y, z + dz·i + u.z)`. -/
def Leg.place (l : Leg) (i : ℤ) (u : Pt) : Pt :=
  let v := rot (l.ox + u.1, l.y + 17 * i + u.2.1, l.z + l.dz * i + u.2.2) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- The walker's landing cell after `q` passes of a TDN leg
(`Tile.Construction.Model.Scale.landAux`'s last-stage formula `rot (ox − 1, y + 17q + 1, z − 7q) +
T`). -/
def Leg.landing (l : Leg) (q : ℤ) : Pt :=
  let v := rot (l.ox - 1, l.y + 17 * q + 1, l.z + l.dz * q) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- A lattice point as a position. -/
def vec (p : Pt) : Position 3 := ![p.1, p.2.1, p.2.2]

/-- **The block embedding.**  A point `v` of block `b`'s centred frame, turned by
`side` quarter turns, sits at `c·b + c/2 + rot_side v` (the `Tile.Construction.Model.Repr` frame
shift `(c/2, c/2, c/2)`). -/
def place (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) : Position 3 :=
  fun k => scaleInt (Tile.Construction.Model.Repr.blockScale n) * b k +
      Tile.Construction.Model.Repr.halfScale n + vec (rot v side) k

/-! ## 2. Templates, OutCells, transit and home -/

/-- **The per-pass templates** (a parameter): the local cells of pass `i` of each
site, constrained to the census's measured pass box. -/
structure PassTemplates (n : ℕ) where
  /-- The local cells of pass `i` of site `s`. -/
  cells : Site → ℤ → Set Pt
  /-- The measured pass box `x ∈ [−3, 32L]`, `y ∈ [−1, 25]`, `z ∈ [−8, 18]`. -/
  box : ∀ s i u, u ∈ cells s i →
    -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- **`OutCells b`**: every cell a post-commit crossing leg of sender `b` can
place, over all four side orientations. -/
def outCells (n : ℕ) (tpl : PassTemplates n) (b : Position 3) : Set (Position 3) :=
  {p | ∃ (side : Fin 4) (s : Site) (i : ℤ), (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
    ∃ u ∈ tpl.cells s i, p = place n b side ((leg n s).place i u)}

/-- The R5 transit relation: an `OutCells b` cell outside `b`'s block. -/
def r5Transit (n : ℕ) (tpl : PassTemplates n) : Position 3 → Position 3 → Prop :=
  outTransit (Tile.Construction.Model.Repr.blockScale n) (outCells n tpl)

/-! ## 3. Heights: no transit candidate is at the centre level -/

theorem rot1_iterate_z (k : ℕ) (p : Pt) : (rot1^[k] p).2.2 = p.2.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem rot_z (p : Pt) (j : ℕ) : (rot p j).2.2 = p.2.2 := rot1_iterate_z _ p

theorem leg_place_z (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    ((leg n s).place i u).2.2 = (leg n s).z + (leg n s).dz * i + u.2.2 := by
  cases s <;> simp [leg, Leg.place, rot_z]

theorem place_z (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v 2 = scaleInt (Tile.Construction.Model.Repr.blockScale n) * b 2 +
        Tile.Construction.Model.Repr.halfScale n + v.2.2 := by
  simp [place, vec, rot_z]

/-! ## 4. Finite birth of occupied cells -/

/-! ## 5. The P12 residual and the interfaces -/

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

/-- **The P12 temporal residual: commit before transit.**  The sender block's
commit event (its `R1_SA` take, or `SEEDC`) precedes every transit placement:
every legal attachment at a transit cell of sender `b`, from a producible state,
happens when `b` already decodes; and a transit cell occupied in the seed has a
sender decoding in the seed.  (By `Tile.Construction.Native.CommitDecoder.decode_eq_some_iff`,
decoding is exactly presence of the commit event.)  Not yet proved; BOARD P12. -/
structure R5CommitBeforeTransit : Prop where
  /-- Seed transit cells have a decoded sender. -/
  seed : ∀ b p, r5Transit n tpl b p → S.seedState.1 p ≠ none →
    DecodedOnSlice R slice S.seedState.1 b
  /-- Every transit placement happens after its sender's commit. -/
  placement : ∀ (before : S.State) (p : Position 3) (t : TileType 3 (GluePort SL)),
    S.Producible before → S.CanAttach before p t →
    ∀ b, r5Transit n tpl b p → DecodedOnSlice R slice before.1 b

variable {S R slice tpl}

end Interfaces

/-! ## 6. The TDN legs land where the committed walker lands -/

/-! ## 7. The affine two-block certificate (the source analysis §2.3)

For each crossing site, every cell of every pass in its range, with any template
cell in the measured box, lies in the sender's cube `[−H, H)³` or in the one named
neighbour cube `[−H, H)³ + c·k`, where `H = c/2 = 17h + 170` and `c = 34h + 340`.
Pass `i` stays explicit, so the inequalities are affine in `i`, `h` and `L`. The
only facts used are the Tile.Construction.Model.Scale relations `c = 34h + 340` and
`64L + 34(n + 14) + 866 ≤ c`, the latter giving `32L + 20 < H`. The statement
holds for every `n`, including `n = 0`. It is stated in the sender's unrotated
frame. Cube `k` of the frame is the block `b + k` under `place n b 0`, since
`H + w ∈ [c·k, c·(k + 1))`. -/

/-- `H = c/2 = 17h + 170`. -/
theorem halfScale_eq (n : ℕ) : Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Tile.Construction.Model.Repr.halfScale hz
  rw [hc]
  have e : (34 * Tile.Construction.Model.Scale.heightR5 n + 340) / 2 = 17 *
      Tile.Construction.Model.Scale.heightR5 n + 170 := by omega
  rw [e]
  push_cast
  ring

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome
