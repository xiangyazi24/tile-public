/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetentionHome
public import Tile.Section4.Round3.ReprR5
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The R5 support home: the three crossing sites, anchor freedom, and the P12 residual

`RetentionHome` reduces A6 to `HomeInterfaces` for a support home, and builds the
home `supportHome` from an abstract transit relation.  This file instantiates the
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

in the sender's block-centred frame (the `ScaleR5.landAux` walker's frame). The
leg data are the census's values, written symbolically.  The census found the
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
`c3_lands` check the TDN legs against the committed walker `ScaleR5.land`: each
leg's TDN end is the walker's landing cell for the solved counters, for every `n`.
The stage-origin values (`17h + 80` and so on) come from the census and are not
derived here from a pass-level walker.

## What is and is not concrete

* **Concrete:** the five legs, their pass ranges, the side rotations (all four,
  because a block's orientation is its runtime race winner and the home is
  position-only), the block embedding (`c·b + c/2 + ·`, the `ReprR5` frame), and
  the half-space cut, which is `outTransit`'s `blockIndex p ≠ b`.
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
  `CommitDecoder.decode_eq_some_iff`. The proof is symbolic in `n`: it uses only
  `c(n) ≥ 340`.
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

namespace Tile.Section4.Round3.RetentionR5Home

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Round3 Tile.Section4.Round3.RetentionHome
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

/-! ## 1. The five crossing legs -/

/-- `L = wordLengthR5 n` as an integer. -/
def Lz (n : ℕ) : ℤ := (ScaleR5.wordLengthR5 n : ℤ)

/-- `h = heightR5 n` as an integer. -/
def hz (n : ℕ) : ℤ := (ScaleR5.heightR5 n : ℤ)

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
  | .c0tdn => ⟨ScaleR5.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 4, 11⟩
  | .c1tdn => ⟨0, 17 * hz n + 136, 63, 1, (-5, 32 * Lz n + 17, 0), -7, 1, 8⟩
  | .c3stage4 => ⟨0, 0, 21, 3, (90, -32 * Lz n - 17, 0), 0, hz n + 14, hz n + 15⟩
  | .c3stage5 => ⟨0, 17 * hz n + 272, 21, 3, (90, -32 * Lz n - 17, 0), 0, 0, 2⟩
  | .c3tdn => ⟨0, 17 * hz n + 323, 21, 3, (90, -32 * Lz n - 17, 0), -7, 0, 2⟩

/-- Pass `i` of a leg places the local template cell `u` at
`T + rot_j (ox + u.x, y + 17 i + u.y, z + dz·i + u.z)`. -/
def Leg.place (l : Leg) (i : ℤ) (u : Pt) : Pt :=
  let v := rot (l.ox + u.1, l.y + 17 * i + u.2.1, l.z + l.dz * i + u.2.2) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- The walker's landing cell after `q` passes of a TDN leg (`ScaleR5.landAux`'s
last-stage formula `rot (ox − 1, y + 17q + 1, z − 7q) + T`). -/
def Leg.landing (l : Leg) (q : ℤ) : Pt :=
  let v := rot (l.ox - 1, l.y + 17 * q + 1, l.z + l.dz * q) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- A lattice point as a position. -/
def vec (p : Pt) : Position 3 := ![p.1, p.2.1, p.2.2]

/-- **The block embedding.**  A point `v` of block `b`'s centred frame, turned by
`side` quarter turns, sits at `c·b + c/2 + rot_side v` (the `ReprR5` frame shift
`(c/2, c/2, c/2)`). -/
def place (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) : Position 3 :=
  fun k => scaleInt (ReprR5.blockScale n) * b k + ReprR5.halfScale n + vec (rot v side) k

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
  outTransit (ReprR5.blockScale n) (outCells n tpl)

/-- **The R5 support home.** -/
noncomputable abbrev r5Home (n : ℕ) (tpl : PassTemplates n) : Position 3 → Position 3 :=
  supportHome (ReprR5.blockScale n) (r5Transit n tpl)

/-! ## 3. Heights: no transit candidate is at the centre level -/

theorem rot1_iterate_z (k : ℕ) (p : Pt) : (rot1^[k] p).2.2 = p.2.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem rot_z (p : Pt) (j : ℕ) : (rot p j).2.2 = p.2.2 := rot1_iterate_z _ p

theorem leg_place_z (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    ((leg n s).place i u).2.2 = (leg n s).z + (leg n s).dz * i + u.2.2 := by
  cases s <;> simp [leg, Leg.place, rot_z]

/-- **Every transit candidate is at local height `[−1, 102]`**: the lowest is
the last TDN pass (`84 − 7·11 − 8`, `63 − 7·8 − 8`, `21 − 7·2 − 8`), the
highest `84 + 18`. -/
theorem leg_place_z_bounds (n : ℕ) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi) (hu1 : -8 ≤ u.2.2) (hu2 : u.2.2 ≤ 18) :
    -1 ≤ ((leg n s).place i u).2.2 ∧ ((leg n s).place i u).2.2 ≤ 102 := by
  rw [leg_place_z]
  cases s <;> simp only [leg] at hlo hhi ⊢ <;> omega

theorem place_z (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v 2 = scaleInt (ReprR5.blockScale n) * b 2 + ReprR5.halfScale n + v.2.2 := by
  simp [place, vec, rot_z]

theorem outCells_z_bounds {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (hp : p ∈ outCells n tpl b) :
    ∃ w : ℤ, -1 ≤ w ∧ w ≤ 102 ∧
      p 2 = scaleInt (ReprR5.blockScale n) * b 2 + ReprR5.halfScale n + w := by
  obtain ⟨side, s, i, hlo, hhi, u, hu, rfl⟩ := hp
  obtain ⟨-, -, -, -, hz1, hz2⟩ := tpl.box s i u hu
  obtain ⟨h1, h2⟩ := leg_place_z_bounds n s i u hlo hhi hz1 hz2
  exact ⟨_, h1, h2, place_z n b side _⟩

/-- **No transit candidate is at the centre level of any block** (local height
`−14`).  If `c·b₂ + c/2 + w = c·q₂ + c/2 − 14` then `c·(q₂ − b₂) = w + 14 ∈ [13, 116]`,
impossible for `c ≥ 340`.  Symbolic in `n`. -/
theorem outCells_ne_centreLevel {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (hp : p ∈ outCells n tpl b) (q : Position 3) :
    p 2 ≠ scaleInt (ReprR5.blockScale n) * q 2 + ReprR5.halfScale n - 14 := by
  obtain ⟨w, hw1, hw2, hpz⟩ := outCells_z_bounds hp
  have hc : ScaleR5.scaleR5 n = 34 * ScaleR5.heightR5 n + 340 :=
    (ScaleR5.scaleR5_closed_form n).2.1
  have hs : scaleInt (ReprR5.blockScale n) = (ScaleR5.scaleR5 n : ℤ) := rfl
  have hc' : (340 : ℤ) ≤ scaleInt (ReprR5.blockScale n) := by rw [hs]; omega
  intro heq
  rw [hpz] at heq
  have key : scaleInt (ReprR5.blockScale n) * (q 2 - b 2) = w + 14 := by linarith
  rcases le_or_gt (q 2 - b 2) 0 with hk | hk
  · have : scaleInt (ReprR5.blockScale n) * (q 2 - b 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hk
    linarith
  · have : scaleInt (ReprR5.blockScale n) * 1 ≤ scaleInt (ReprR5.blockScale n) * (q 2 - b 2) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    linarith

/-- The anchor cell of any block is at local height `−14`: the R5 anchor
`centerOff n` is the offset of `(c/2, c/2, c/2 − 14)`, in bounds for every `n`. -/
theorem anchor_z (n : ℕ) (q : Position 3) :
    cellOf (ReprR5.blockScale n) q (ReprR5.centerOff n) 2 =
      scaleInt (ReprR5.blockScale n) * q 2 + ReprR5.halfScale n - 14 := by
  obtain ⟨h0, h1⟩ := ReprR5.centerOff_shift_inBounds n 2
  have hval : Position.translate (ReprR5.frameShift n)
      (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) 2 = ReprR5.halfScale n - 14 := by
    simp [ReprR5.frameShift, PassDriverRaceGenerated.cellPos, PassDriverRaceGenerated.pos,
      PassDriverRace.centreCell, Position.translate_apply]
    ring
  show scaleInt (ReprR5.blockScale n) * q 2 +
      (((ReprR5.centerOff n 2 : Fin (ReprR5.blockScale n)) : ℕ) : ℤ) = _
  rw [ReprR5.centerOff, ReprR5.blockOff, offset_coe]
  show scaleInt (ReprR5.blockScale n) * q 2 +
      Int.emod (Position.translate (ReprR5.frameShift n)
        (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) 2) (scaleInt (ReprR5.blockScale n)) = _
  have he : Int.emod (Position.translate (ReprR5.frameShift n)
      (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) 2)
        (scaleInt (ReprR5.blockScale n)) =
      Position.translate (ReprR5.frameShift n)
        (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) 2 :=
    Int.emod_eq_of_lt h0 h1
  rw [he, hval]
  ring

/-- **No anchor, claim or seed-readout cell is an R5 transit candidate**, for
every `n`, every sender, every side and every template in the pass box.  (Anchor,
race claim and `SEEDC` read-out are the one centre cell `(0,0,−14)`.) -/
theorem r5_anchor_not_outCells (n : ℕ) (tpl : PassTemplates n)
    (slice : SliceEmbedding 2 3) (y : Position 2) (b : Position 3) :
    cellOf (ReprR5.blockScale n) (slice.embed y) (ReprR5.centerOff n) ∉ outCells n tpl b :=
  fun hp => outCells_ne_centreLevel hp (slice.embed y) (anchor_z n _)

/-- **First interface: anchor agreement for the R5 home.** -/
theorem r5Home_anchor_agree (n : ℕ) (tpl : PassTemplates n)
    (slice : SliceEmbedding 2 3) (y : Position 2) :
    r5Home n tpl (cellOf (ReprR5.blockScale n) (slice.embed y) (ReprR5.centerOff n))
      = slice.embed y := by
  show supportHome (ReprR5.blockScale n) (r5Transit n tpl) _ = _
  rw [supportHome_of_not_transit (fun ⟨b, hb⟩ => r5_anchor_not_outCells n tpl slice y b hb.1),
    blockIndex_cellOf]

/-! ## 4. Finite birth of occupied cells -/

section Birth

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (S : System d Label)

/-- **Finite birth.**  An occupied cell of a finitely produced state is a seed
cell, or was placed by a legal attachment at a finitely produced state below. -/
theorem exists_placement_of_finite {st : S.State}
    (h : S.FiniteProduces S.seedState st) {p : Position d}
    {τ : TileType d (GluePort Label)} (hp : st.1 p = some τ) :
    S.seedState.1 p = some τ ∨
      ∃ before : S.State, S.FiniteProduces S.seedState before ∧
        Configuration.IsSubconfiguration before.1 st.1 ∧ S.CanAttach before p τ := by
  change Relation.ReflTransGen S.OneStep S.seedState st at h
  induction h generalizing τ with
  | refl => exact Or.inl hp
  | @tail a b ha hab ih =>
      obtain ⟨q, t, hcan, rfl⟩ := (S.oneStep_iff_exists_canAttach a b).1 hab
      have hab' : Configuration.IsSubconfiguration a.1 (S.attachState a q t hcan).1 :=
        System.Produces.isSubconfiguration S (System.FiniteProduces.toProduces S
          (Relation.ReflTransGen.single (S.canAttach_oneStep a q t hcan)))
      by_cases hpq : p = q
      · subst hpq
        rw [S.attachState_val, Configuration.place_same] at hp
        cases hp
        exact Or.inr ⟨a, ha, hab', hcan⟩
      · rw [S.attachState_val, Configuration.place_of_ne _ _ hpq] at hp
        rcases ih hp with hseed | ⟨before, hb, hsub, hc⟩
        · exact Or.inl hseed
        · exact Or.inr ⟨before, hb, fun x v hx => hab' x v (hsub x v hx), hc⟩

/-- **Finite birth for every producible state** (finite or omega): an omega
limit's tile is present at a finite stage (`limitRaw_eq_some_iff`). -/
theorem exists_placement_of_producible {st : S.State} (h : S.Producible st)
    {p : Position d} {τ : TileType d (GluePort Label)} (hp : st.1 p = some τ) :
    S.seedState.1 p = some τ ∨
      ∃ before : S.State, S.Producible before ∧
        Configuration.IsSubconfiguration before.1 st.1 ∧ S.CanAttach before p τ := by
  rcases h with hfin | ⟨run, hres⟩
  · rcases exists_placement_of_finite S hfin hp with h1 | ⟨b, hb, hs, hc⟩
    · exact Or.inl h1
    · exact Or.inr ⟨b, System.FiniteProduces.toProduces S hb, hs, hc⟩
  · subst hres
    rw [System.OmegaSequence.limitState_val] at hp
    obtain ⟨k, hk⟩ := (System.OmegaSequence.limitRaw_eq_some_iff S run p τ).1 hp
    have hle := System.OmegaSequence.stage_le_limitRaw S run k
    rcases exists_placement_of_finite S (System.omega_stage_finiteProduces S run k) hk with
      h1 | ⟨b, hb, hs, hc⟩
    · exact Or.inl h1
    · exact Or.inr ⟨b, System.FiniteProduces.toProduces S hb,
        fun x v hx => hle x v (hs x v hx), hc⟩

end Birth

/-! ## 5. The P12 residual and the interfaces -/

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (ReprR5.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

/-- **The P12 temporal residual: commit before transit.**  The sender block's
commit event (its `R1_SA` take, or `SEEDC`) precedes every transit placement:
every legal attachment at a transit cell of sender `b`, from a producible state,
happens when `b` already decodes; and a transit cell occupied in the seed has a
sender decoding in the seed.  (By `CommitDecoder.decode_eq_some_iff`, decoding
is exactly presence of the commit event.)  Not yet proved; BOARD P12. -/
structure R5CommitBeforeTransit : Prop where
  /-- Seed transit cells have a decoded sender. -/
  seed : ∀ b p, r5Transit n tpl b p → S.seedState.1 p ≠ none →
    DecodedOnSlice R slice S.seedState.1 b
  /-- Every transit placement happens after its sender's commit. -/
  placement : ∀ (before : S.State) (p : Position 3) (t : TileType 3 (GluePort SL)),
    S.Producible before → S.CanAttach before p t →
    ∀ b, r5Transit n tpl b p → DecodedOnSlice R slice before.1 b

variable {S R slice tpl}

/-- **Second interface: occupied transit is authorized**, from the temporal
residual, finite birth and monotonicity of decoding. -/
theorem r5_transit_authorized (H : R5CommitBeforeTransit S R slice tpl) :
    ∀ st : S.State, S.Producible st → ∀ b p, r5Transit n tpl b p →
      st.1 p ≠ none → DecodedOnSlice R slice st.1 b := by
  intro st hst b p htr hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  rcases exists_placement_of_producible S hst hτ with hseed | ⟨before, hb, hsub, hcan⟩
  · exact DecodedOnSlice.mono (System.Produces.isSubconfiguration S hst)
      (H.seed b p htr (by rw [hseed]; exact Option.some_ne_none _))
  · exact DecodedOnSlice.mono hsub (H.placement before p τ hb hcan b htr)

/-- **The three interfaces for the R5 home**, from the P12 residual and
`parent_safe` for the R5 home. -/
theorem r5HomeInterfaces (H : R5CommitBeforeTransit S R slice tpl)
    (hparent : ∀ (s before : S.State), S.Producible s →
      R.AnchorDecoded slice (ReprR5.centerOff n) s.1 → S.Produces s before →
      ∀ (p : Position 3) (t : TileType 3 (GluePort SL))
        (ha : S.CanAttach before p t) (r : S.State),
        S.Produces (S.attachState before p t ha) r →
        DecodedOnSlice R slice r.1 (r5Home n tpl p) →
        ∃ (e : Direction 3) (u : TileType 3 (GluePort SL)),
          before.1 (Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          (r5Home n tpl (Position.translate e.step p) = r5Home n tpl p ∨
            Position.translate e.step p ∈ s.1.support ∨
            DecodedOnSlice R slice before.1 (r5Home n tpl (Position.translate e.step p)))) :
    HomeInterfaces S R slice (ReprR5.centerOff n) (r5Home n tpl) :=
  HomeInterfaces.of_transit
    (fun y b hb => r5_anchor_not_outCells n tpl slice y b hb.1)
    (r5_transit_authorized H) hparent

/-- **A6 for the R5 home**, from the P12 residual and `parent_safe`. -/
theorem anchorCoreExists_r5Home (htemperature : S.TemperatureOne)
    (H : R5CommitBeforeTransit S R slice tpl)
    (hparent : ∀ (s before : S.State), S.Producible s →
      R.AnchorDecoded slice (ReprR5.centerOff n) s.1 → S.Produces s before →
      ∀ (p : Position 3) (t : TileType 3 (GluePort SL))
        (ha : S.CanAttach before p t) (r : S.State),
        S.Produces (S.attachState before p t ha) r →
        DecodedOnSlice R slice r.1 (r5Home n tpl p) →
        ∃ (e : Direction 3) (u : TileType 3 (GluePort SL)),
          before.1 (Position.translate e.step p) = some u ∧
          0 < bondStrength S.glue.interactionLaw t u e ∧
          (r5Home n tpl (Position.translate e.step p) = r5Home n tpl p ∨
            Position.translate e.step p ∈ s.1.support ∨
            DecodedOnSlice R slice before.1 (r5Home n tpl (Position.translate e.step p)))) :
    AnchorCoreExists R slice (ReprR5.centerOff n) S :=
  anchorCoreExists_of_homeInterfaces htemperature (r5HomeInterfaces H hparent)

end Interfaces

section ServiceRoute

open Tile.ATAM.R5Service

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  {S : System 3 SL}
  {R : Representation 3 2 (ReprR5.blockScale n) (Tile3 SL) (TileType 2 (GluePort TL))}
  {slice : SliceEmbedding 2 3} {tpl : PassTemplates n}

/-- **A6 for the R5 home from the service layer**: the P12 residual, the service
certificate `ServedParents` for the R5 home, `DispatchExact`, and the
attach-closed service invariant with its limit clause. -/
theorem anchorCoreExists_r5Home_of_service (htemperature : S.TemperatureOne)
    {M : Model S (TileType 2 (GluePort TL))}
    (H : R5CommitBeforeTransit S R slice tpl)
    (hseed : Inv R slice M S.seedState) (hclosed : WorldAttachClosed R slice M)
    (hlimit : ∀ run : S.OmegaSequence S.seedState,
      (∀ k, Inv R slice M (run.state k)) → Inv R slice M (run.limitState S))
    (hD : DispatchExact R slice M) (hS : ServedParents S R slice M (r5Home n tpl)) :
    AnchorCoreExists R slice (ReprR5.centerOff n) S :=
  anchorCoreExists_r5Home htemperature H
    (parentSafe_of_birthParents
      (fun _ hst => birthParents_of_attachClosed hseed hclosed hlimit hD hS hst))

end ServiceRoute

/-! ## 6. The TDN legs land where the committed walker lands -/

/-- **Chain 0's TDN leg ends at the walker's landing cell**, for every `n`: with
the solved counters, `ScaleR5.land` returns the end of 12 TDN passes of
`leg n .c0tdn`. -/
theorem c0_lands (n : ℕ) :
    ScaleR5.land (Lz n) (ScaleR5.radiusR5 n) (ScaleR5.passRows n) 0
      ((ScaleR5.counters n (ScaleR5.widths n).1 (ScaleR5.widths n).2 0).map
        (fun m : ℕ => (m : ℤ))) = some ((leg n .c0tdn).landing 12) := by
  have ha := ScaleR5.radius_eq n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have hR := ScaleR5.passRows_add_le_height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  simp only [ScaleR5.counters, List.map_cons, List.map_nil]
  rw [ScaleR5.land_chain0]
  simp [leg, Leg.landing, rot, ScaleR5.px, Lz, hz, ScaleR5.heightR5, ScaleR5.radiusR5,
    ScaleR5.wordLengthR5]
  all_goals omega


/-- **Chain 1's TDN leg ends at the walker's landing cell**, for every `n`. -/
theorem c1_lands (n : ℕ) :
    ScaleR5.land (Lz n) (ScaleR5.radiusR5 n) (ScaleR5.passRows n) 1
      ((ScaleR5.counters n (ScaleR5.widths n).1 (ScaleR5.widths n).2 1).map
        (fun m : ℕ => (m : ℤ))) = some ((leg n .c1tdn).landing 9) := by
  have ha := ScaleR5.radius_eq n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have hR := ScaleR5.passRows_add_le_height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  simp only [ScaleR5.counters, List.map_cons, List.map_nil]
  rw [ScaleR5.land_chain1]
  simp [leg, Leg.landing, rot, rot1, Lz, hz, ScaleR5.heightR5, ScaleR5.radiusR5,
    ScaleR5.wordLengthR5]
  all_goals omega


/-- **Chain 3's TDN leg ends at the walker's landing cell**, for every `n`. -/
theorem c3_lands (n : ℕ) :
    ScaleR5.land (Lz n) (ScaleR5.radiusR5 n) (ScaleR5.passRows n) 3
      ((ScaleR5.counters n (ScaleR5.widths n).1 (ScaleR5.widths n).2 3).map
        (fun m : ℕ => (m : ℤ))) = some ((leg n .c3tdn).landing 3) := by
  have ha := ScaleR5.radius_eq n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have hR := ScaleR5.passRows_add_le_height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  simp only [ScaleR5.counters, List.map_cons, List.map_nil]
  rw [ScaleR5.land_chain3]
  simp [leg, Leg.landing, rot, rot1, Lz, hz, ScaleR5.heightR5, ScaleR5.radiusR5,
    ScaleR5.wordLengthR5]
  all_goals omega


#print axioms leg_place_z_bounds
#print axioms outCells_ne_centreLevel
#print axioms anchor_z
#print axioms r5_anchor_not_outCells
#print axioms r5Home_anchor_agree
#print axioms exists_placement_of_finite
#print axioms exists_placement_of_producible
#print axioms r5_transit_authorized
#print axioms r5HomeInterfaces
#print axioms anchorCoreExists_r5Home
#print axioms anchorCoreExists_r5Home_of_service
#print axioms c0_lands
#print axioms c1_lands
#print axioms c3_lands

/-! ## 7. The affine two-block certificate (the source analysis §2.3)

For each crossing site, every cell of every pass in its range, with any template
cell in the measured box, lies in the sender's cube `[−H, H)³` or in the one named
neighbour cube `[−H, H)³ + c·k`, where `H = c/2 = 17h + 170` and `c = 34h + 340`.
Pass `i` stays explicit, so the inequalities are affine in `i`, `h` and `L`. The
only facts used are the ScaleR5 relations `c = 34h + 340` and
`64L + 34(n + 14) + 866 ≤ c`, the latter giving `32L + 20 < H`. The statement
holds for every `n`, including `n = 0`. It is stated in the sender's unrotated
frame. Cube `k` of the frame is the block `b + k` under `place n b 0`, since
`H + w ∈ [c·k, c·(k + 1))`. -/

/-- `H = c/2 = 17h + 170`. -/
theorem halfScale_eq (n : ℕ) : ReprR5.halfScale n = 17 * hz n + 170 := by
  have hc := (ScaleR5.scaleR5_closed_form n).2.1
  unfold ReprR5.halfScale hz
  rw [hc]
  have e : (34 * ScaleR5.heightR5 n + 340) / 2 = 17 * ScaleR5.heightR5 n + 170 := by omega
  rw [e]
  push_cast
  ring

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (ScaleR5.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (ScaleR5.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (ScaleR5.scaleR5_closed_form n).2.2.1
  have hc := (ScaleR5.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

/-- The frame cube `k`: `[−H, H)³ + c·k`. -/
def inCube (n : ℕ) (k : Pt) (v : Pt) : Prop :=
  -ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.1 ≤ v.1 ∧
    v.1 < ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.1 ∧
  -ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.2.1 ≤ v.2.1 ∧
    v.2.1 < ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.2.1 ∧
  -ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.2.2 ≤ v.2.2 ∧
    v.2.2 < ReprR5.halfScale n + (ScaleR5.scaleR5 n : ℤ) * k.2.2

/-- The neighbour each site crosses into (census: `(0,1,0)`, `(1,0,0)`, `(−1,0,0)`). -/
def neighbour : Site → Pt
  | .c0tdn => (0, 1, 0)
  | .c1tdn => (1, 0, 0)
  | .c3stage4 => (-1, 0, 0)
  | .c3stage5 => (-1, 0, 0)
  | .c3tdn => (-1, 0, 0)

/-- **The affine two-block certificate.**  Every cell of every crossing pass lies
in the sender's cube or in the site's one neighbour cube, for every `n`, with the
pass index explicit. -/
theorem site_in_two_cubes (n : ℕ) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18) :
    inCube n (0, 0, 0) ((leg n s).place i u) ∨
      inCube n (neighbour s) ((leg n s).place i u) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  cases s <;>
    simp [leg, Leg.place, rot, rot1, neighbour, inCube, ScaleR5.px] at hlo hhi ⊢ <;>
    omega

#print axioms site_in_two_cubes

end Tile.Section4.Round3.RetentionR5Home
