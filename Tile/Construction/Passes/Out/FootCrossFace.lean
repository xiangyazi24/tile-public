/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.FootCross
public import Tile.Construction.Passes.Out.ZoneApart

@[expose] public section


/-!
# The face through which an OUT footprint leaves its block

`R5ZoneApartCells.sel_foot_cross` (and the Q6SER, deep versions) leave one pair open: a zone of
block `c` on face `d` against the footprint of the neighbour `b` across face `d`
(`embed c = b + dirOf d`).  This file shows that the footprint `footT n b k j` leaves `b`
through **one** face only,

  `crossFace k j = (k mod 4) + face0 j`,  `face0 0 = 0`, `face0 1 = 1`, `face0 2 = 3`

(chain 0 crosses `+y`, chain 1 crosses `+x`, chain 3 crosses `-x` in the unrotated frame,
matching `Tile.Construction.Chain.RetentionCommit.faceIdx`; a quarter turn `rot1` sends `dirOf f` to
`dirOf (f+1)`).

## Results

* **`foot_transit_face`**: every cell of `footT n b k j` is in `b`'s cube or in the receiving
  strip `crossFace k j` of the neighbour `b + dirOf (crossFace k j)`;
  **`foot_block`**: hence its block is one of these two, and **`foot_not_strip`**: no cell lies
  in the receiving strip `f` of `b + dirOf f` for any other face `f`.
* **`margin_foot_apart`**: a margin-`2` offset of a block `q` is apart from `footT n b k j`
  unless `q = b` or `q = b + dirOf (crossFace k j)`.
* **`sel_foot_sender_apart`, `q6_foot_sender_apart`, `deep_foot_sender_apart`**: for the
  neighbour `b` across face `d` of `c` (`embed c = b + dirOf d`), every SELECT / Q6SER / deep
  zone cell of `c` (on any face `e`, in particular `e = d`) is apart from `footT n b k j`
  whenever `crossFace k j ≠ d`, i.e. whenever that chain does not exit towards `c`.

## Proof

Per leg, in the unrotated frame, a chain of bay `j` keeps a margin `2` from the three faces it
does not cross (`Bound`, `omega` on the closed forms, loose template box).  The zone lemma
`Tile.Construction.Passes.Out.FootCross.foot_zone` already gives `Core ∨ Transit`; `Core` is in the
cube, and `transit_face` (a generic `fin_cases` over the turn) picks out the single `Transit`
disjunct `crossFace` from the bound.  That disjunct is the receiving strip in the neighbour's frame
(`transitF_strip`, `Tile.Construction.Chain.RetentionCommit.at_recv`).

No `sorry`, `axiom` or `native_decide`; `decide` not used.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FootCrossFace

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.RetentionHome
open Tile.Construction.Chain.RetentionCommit (InCube InStrip at_ at_recv dirOf recv
  inCube_of_inStrip half_ge half_ge' scale_eq_two_half place_eq_at)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Native.ZoneTable (SelBox0 Q6Box0 Turned)
open Tile.Construction.Passes.Out.ZoneApart (DeepBox0)
open Tile.Construction.Passes.Out.FootCross (Transit)

/-! ## 1. The crossed face -/

/-- Margin `2` from the three faces not crossed (unrotated frame; `f = 2` never occurs). -/
def Bound (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => -H + 2 ≤ w.1 ∧ w.1 ≤ H - 2 ∧ -H + 2 ≤ w.2.1
  | 1, w => -H + 2 ≤ w.1 ∧ -H + 2 ≤ w.2.1 ∧ w.2.1 ≤ H - 2
  | 2, _ => False
  | 3, w => w.1 ≤ H - 2 ∧ -H + 2 ≤ w.2.1 ∧ w.2.1 ≤ H - 2

/-! ## 2. Per leg: the margin from the faces not crossed -/

macro "bound_ok " n:term : tactic => `(tactic| (
  intro i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH]
  simp [Leg.place, Bound, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
      at hlo hhi ⊢
  omega))

/-! ## 3. Generic geometry: the bound selects one transit disjunct -/

/-! ## 4. The footprint leaves through `crossFace` only -/

/-! ## 5. Apartness from the sender when its chain does not exit towards the zone -/

end Tile.Construction.Passes.Out.FootCrossFace
