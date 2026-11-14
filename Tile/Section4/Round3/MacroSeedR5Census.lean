/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Decode
public import Tile.Section4.Round3.SeedColumns
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Init.Prelude
import all Init.Data.Int.Basic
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
import all Mathlib.Topology.EMetricSpace.Defs
import all Mathlib.Algebra.Order.CauSeq.Basic
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.NNReal.Defs
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Topology.Instances.Int
import all Mathlib.Data.Nat.Bits
import all Mathlib.Data.Rat.Init
import all Mathlib.Order.CompleteBooleanAlgebra
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Real.Basic
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.SetNotation
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Init.Data.Nat.Gcd
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Order.GaloisConnection.Basic
import all Mathlib.Topology.Order
import all Mathlib.Order.OrderDual
import all Mathlib.Topology.UniformSpace.Defs
import all Init.Data.Zero
import all Mathlib.Topology.Defs.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Topology.UniformSpace.Basic
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Topology.Bornology.Constructions
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all Init.Data.Nat.Div.Basic
import all Mathlib.Data.Rel
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Topology.MetricSpace.Pseudo.Constructions
import all Mathlib.Order.BoundedOrder.Basic
import all Mathlib.Order.GaloisConnection.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Int
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Topology.Defs.Induced
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Rat
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Set.Operations
import all Init.Classical
import all Mathlib.Order.TypeTags
import all Mathlib.Order.Defs.Prop
import all Mathlib.Data.ENNReal.Basic
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Topology.Bornology.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Ring.Lemmas
import all Mathlib.Algebra.Field.Rat
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Topology.MetricSpace.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Order.Filter.Defs
import all Init.Data.Nat.Coprime
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Order.Notation
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Order.BooleanAlgebra.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Abs
import all Init.Data.Fin.Basic
import all Mathlib.Order.BooleanAlgebra.Set
import all Mathlib.Order.CompleteLattice.Defs
import all Mathlib.Data.Multiset.Bind
import all Init.Data.Rat.Basic
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Data.Quot
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Analysis.Normed.Ring.Basic
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Topology.MetricSpace.Defs
import all Mathlib.Topology.UniformSpace.OfFun
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Mathlib.Data.Rat.Defs
import all Mathlib.Algebra.Order.CauSeq.Completion

@[expose] public section


/-!
# P13: the centre census of the emitted R5 macroseed, for every `n` (A2, A3)

`MacroSeedR5Decode` reduces the P13 fields `seed_decodes` (A2) and `seed_quiescent`
(A3) of `R5Residuals` to the **centre census** `SeedCentreCensus`: the seed block's
centre holds the `SEEDC`, every other slice block's centre is vacant.  This file proves
the census for the macroseed geometry that `macroseed.py` emits
(`.tilecc/rebuild/tables/design-round5/macroseed/macroseed.py`, `build`), uniformly in
the target size `n`, the four words and the residue origins, with one constant-size
kernel check on the eight committed column templates.

## The emitted geometry (signed seed-centred frame, `P13-SEED-PLAN.md` §a)

With `L = wordLengthR5 n`, `a = radiusR5 n`, `c = scaleR5 n`:

* `SEEDC` at `(0,0,-14)` (`centreCell`), the only cell not in `seedRel`;
* trunk and hub `(0,0,z)`, `z = -15, …, -32` (`trunk`);
* for each side `k` (rotated by `rho k`, `ρ(x,y,z) = (-y,x,z)`, `comp.rot_vec`):
  the lane `(0,y,-32)` for `y = 1..Yb`, `(x,Yb,-32)` for `x = -1..Xb`, the riser
  `(Xb,Yb,z)` for `z = -31..6` (`lanePath`), with `Yb = c - a - 55` (`= c + yd - 56`)
  and `Xb = -(32L + 58)` (`= px - 41`); then the residue branch, a
  `SeedColumns.seedManifest T o w` with `o` on the plane `z = 0` (for the TDN_12 residue
  `o = (px, c + yd - 17, 0)` and the branch head is the template cell `(-41, -39, 7)`).

## Why the census holds for every `n`

A cell at the centre of any slice block has signed coordinates `(c·dx, c·dy, -14)`.
Among the non-`SEEDC` cells only the four risers reach `z = -14`: the trunk is at
`z ≤ -15`, the lanes at `z = -32`, and every residue cell has the `z` of its template
entry, which is never `-14` (`templates_z_ne`, one `decide +kernel` over the eight
committed templates).  A riser cell at `z = -14` has one lateral coordinate `±Xb` with
`0 < |Xb| = 32L + 58 < c`, so it is not a multiple of `c` (`seedRel_centre_free`).

Hence (`census_emitted`): for any program whose seed list is the `SEEDC` placement
followed by placements of `seedRel` cells, all through the placement
`placeR5 n y₀` of the source analysis §2.1, and any `R5CodeData` whose scale and centre are R5's
(`blockScale n`, `centerOff n`), the census holds; A2 and A3 follow
(`seed_decodes_emitted`, `seed_quiescent_emitted`).

## What is still assumed

The emitted list's *shape* is a hypothesis (`hprog`, `hrest`): no Lean `r5Program`
exists yet (plan §c.6); the residue templates are the committed `templates` or any `T`
whose entries avoid `z = -14` (the branch-head variant `T'` of plan §c.2 changes one
face, not a coordinate).  The seed-table fact `D.seedOf SEEDC = some t₀` is a
hypothesis on the frozen decoder tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Census

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Rebuild
open Tile.Section4.Round3.R5Witness Tile.Section4.Round3.MacroSeedR5Decode

/-! ## The emitted relative geometry -/

/-- A lattice point `(x, y, z)`. -/
abbrev pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The quarter turns of `comp.rot_vec`: `ρ(x,y,z) = (-y,x,z)`, applied `k` times. -/
def rho : Fin 4 → Position 3 → Position 3
  | 0, p => pos (p 0) (p 1) (p 2)
  | 1, p => pos (-p 1) (p 0) (p 2)
  | 2, p => pos (-p 0) (-p 1) (p 2)
  | 3, p => pos (p 1) (-p 0) (p 2)

/-- `Yb = c + yd - 17 - 39 = c - a - 55`: the lane's turning row.  The residue is the
TDN_12 delivered residue (`seed_tdn12.py`), whose column origin is `(px, c + yd - 17, 0)`
(it reads the row 17 rows below the delivered row); the branch head sits at the column
coordinates `(-41, -39, 7)`. -/
def laneY (n : ℕ) : ℤ := (ScaleR5.scaleR5 n : ℤ) - ScaleR5.radiusR5 n - 55

/-- `Xb = px - 41 = -(32L + 58)`: the riser column. -/
def laneX (n : ℕ) : ℤ := -(32 * (ScaleR5.wordLengthR5 n : ℤ) + 58)

/-- The trunk and hub `(0,0,-15..-32)` below the `SEEDC`. -/
def trunk : List (Position 3) := (List.range 18).map fun j : ℕ => pos 0 0 (-15 - (j : ℤ))

/-- The side-`S` lane from the hub (exclusive) to the branch head (exclusive):
north along `(0, y, -32)`, west along `(x, Yb, -32)`, up the riser `(Xb, Yb, -31..6)`. -/
def lanePath (n : ℕ) : List (Position 3) :=
  (List.range (laneY n).toNat).map (fun j : ℕ => pos 0 ((j : ℤ) + 1) (-32)) ++
    (List.range (-laneX n).toNat).map (fun j : ℕ => pos (-((j : ℤ) + 1)) (laneY n) (-32)) ++
      (List.range 38).map (fun j : ℕ => pos (laneX n) (laneY n) (-31 + (j : ℤ)))

/-- **All non-`SEEDC` cells of the emitted macroseed**, in the signed frame: the trunk,
and for each side `k` the rotated lane and the rotated residue branch
`seedManifest T (o k) (words k)`. -/
def seedRel (n : ℕ) (T : SeedColumns.Templates) (o : Fin 4 → Position 3)
    (words : Fin 4 → List Bool) : List (Position 3) :=
  trunk ++ (List.finRange 4).flatMap fun k =>
    (lanePath n ++ (SeedColumns.seedManifest T (o k) (words k)).map (·.position)).map (rho k)

/-! ## The kernel check on the templates -/

/-! ## No non-`SEEDC` cell sits at a block centre -/

theorem rho_z (k : Fin 4) (p : Position 3) : rho k p 2 = p 2 := by
  fin_cases k <;> rfl

/-- The riser column is strictly inside one block side: `0 < 32L + 58 < c`. -/
theorem laneX_bounds (n : ℕ) : 0 < -laneX n ∧ -laneX n < ScaleR5.scaleR5 n := by
  have h := (ScaleR5.scaleR5_closed_form n).2.2.1
  unfold laneX
  omega

/-- An integer strictly between `0` and `c` in absolute value is not a multiple of `c`. -/
theorem ne_mul_of_bounds {c v d : ℤ} (hv : 0 < v) (hvc : v < c) : v ≠ c * d ∧ -v ≠ c * d := by
  constructor
  · intro h
    rcases lt_trichotomy d 0 with hd | hd | hd
    · nlinarith
    · subst hd; omega
    · nlinarith
  · intro h
    rcases lt_trichotomy d 0 with hd | hd | hd
    · nlinarith
    · subst hd; omega
    · nlinarith

/-- The residue cells of a template family avoiding `z = -14`, on an origin in the plane
`z = 0`, avoid `z = -14`. -/
theorem residue_z_ne {T : SeedColumns.Templates}
    (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14) {o : Position 3} (ho : o 2 = 0)
    {w : List Bool} {p : Position 3}
    (hp : p ∈ (SeedColumns.seedManifest T o w).map (·.position)) : p 2 ≠ -14 := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, -, e, he, rfl⟩ := SeedColumns.mem_seedManifest.mp hc
  have hez := hT _ _ _ e he
  change (o + SeedColumns.pos _ e.y e.z) 2 ≠ -14
  simp [SeedColumns.pos, ho, hez]

/-- A lane cell at `z = -14` is the riser cell `(Xb, Yb, -14)`. -/
theorem lanePath_z (n : ℕ) {p : Position 3} (hp : p ∈ lanePath n) (hz : p 2 = -14) :
    p = pos (laneX n) (laneY n) (-14) := by
  unfold lanePath at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp [pos] at hz
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp [pos] at hz
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    have hj : (j : ℤ) = 17 := by simp [pos] at hz; omega
    rw [hj]
    norm_num

/-- **No non-`SEEDC` cell of the emitted macroseed is at a slice-block centre**, for every
`n`, every word family and every residue origin in the plane `z = 0`. -/
theorem seedRel_centre_free (n : ℕ) {T : SeedColumns.Templates}
    (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14) {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0)
    (words : Fin 4 → List Bool) {r : Position 3} (hr : r ∈ seedRel n T o words)
    (dx dy : ℤ) : r ≠ pos ((ScaleR5.scaleR5 n : ℤ) * dx) ((ScaleR5.scaleR5 n : ℤ) * dy) (-14) := by
  intro hre
  have hz : r 2 = -14 := by rw [hre]; rfl
  unfold seedRel at hr
  rcases List.mem_append.mp hr with ht | hr
  · unfold trunk at ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    simp [pos] at hz
    omega
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    rw [rho_z] at hz
    rcases List.mem_append.mp hq with hq | hq
    · have hqe := lanePath_z n hq hz
      subst hqe
      obtain ⟨h1, h2⟩ := laneX_bounds n
      have hne := ne_mul_of_bounds h1 h2 (d := dx)
      have hne' := ne_mul_of_bounds h1 h2 (d := dy)
      have h0 := congrFun hre 0
      have h1' := congrFun hre 1
      fin_cases k <;> simp [rho, pos] at h0 h1' <;> first
        | exact hne.2 (by linarith) | exact hne'.2 (by linarith)
        | exact hne.1 (by linarith) | exact hne'.1 (by linarith)
    · exact residue_z_ne hT (ho k) hq hz

/-! ## The census for an emitted program -/

/-- The macroseed placement differs between two target blocks by `c` times their
difference, laterally, and not at all vertically. -/
theorem placeR5_apply (n : ℕ) (p : Position 2) (r : Position 3) (i : Fin 3) :
    placeR5 n p r i =
      scaleInt (ReprR5.blockScale n) * Paper.GridLayout.slice.embed p i +
        ReprR5.frameShift n i + r i := by
  simp [placeR5, Position.translate_apply, Blocks.origin, add_assoc]

/-- If a placed cell of block `y₀` is the placed race centre of block `y`, its signed
coordinates are `(c·(y-y₀), -14)`. -/
theorem rel_of_placeR5_eq (n : ℕ) {y₀ y : Position 2} {r : Position 3}
    (h : placeR5 n y₀ r = placeR5 n y (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell)) :
    r = pos ((ScaleR5.scaleR5 n : ℤ) * (y 0 - y₀ 0)) ((ScaleR5.scaleR5 n : ℤ) * (y 1 - y₀ 1)) (-14) := by
  have hs : scaleInt (ReprR5.blockScale n) = (ScaleR5.scaleR5 n : ℤ) := rfl
  funext i
  have hi := congrFun h i
  rw [placeR5_apply, placeR5_apply, hs] at hi
  fin_cases i <;>
    simp [Paper.GridLayout.slice, SliceEmbedding.plane2In3_embed, PassDriverRaceGenerated.cellPos,
      PassDriverRaceGenerated.pos, PassDriverRace.centreCell, pos] at hi ⊢ <;> linarith

/-- Two target blocks with the same placed race centre are equal. -/
theorem eq_of_placeR5_centre_eq (n : ℕ) {y₀ y : Position 2}
    (h : placeR5 n y₀ (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) =
      placeR5 n y (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell)) : y₀ = y := by
  have hr := rel_of_placeR5_eq n h
  have hc : (0 : ℤ) < ScaleR5.scaleR5 n := by
    have := (ScaleR5.scaleR5_closed_form n).2.1; omega
  have h0 := congrFun hr 0
  have h1 := congrFun hr 1
  simp [PassDriverRaceGenerated.cellPos, PassDriverRaceGenerated.pos, PassDriverRace.centreCell,
    pos] at h0 h1
  funext i
  fin_cases i
  · rcases h0 with h0 | h0
    · omega
    · simp; omega
  · rcases h1 with h1 | h1
    · omega
    · simp; omega

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- The decoder's centre cell of `D` is the placed race centre, when `D` has R5's scale
and centre (`D.scale_eq` and the centre agreeing with `centerOff D.n` coordinatewise). -/
theorem centreCell_eq_placeR5 (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    (y : Position 2) :
    centreCell D Paper.GridLayout.slice y =
      placeR5 D.n y (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) := by
  rw [placeR5_centre]
  funext i
  simp only [centreCell, cellOf]
  rw [hcenter i, D.scale_eq]

/-- **The centre census of the emitted macroseed**, for every `n`: if the program's seed
list is the `SEEDC` placement at the placed race centre of `y₀` followed by placements
of `seedRel` cells (all through `placeR5 D.n y₀`), and the seed table names the `SEEDC`
tile `t₀`, then `SeedCentreCensus` holds. -/
theorem census_emitted (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    {T : SeedColumns.Templates} (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14)
    {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0) (words : Fin 4 → List Bool)
    {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 =
      placeR5 D.n y₀ (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell))
    (hrest : ∀ e ∈ rest, ∃ r ∈ seedRel D.n T o words, e.position 3 = placeR5 D.n y₀ r)
    (htable : D.seedOf (index.decodeTileId seedc.tileId) = some t₀) :
    SeedCentreCensus D Paper.GridLayout.slice y₀ t₀ := by
  have hsim : D.simulator.seed = D.program.decodeSeed index := rfl
  constructor
  · refine ⟨index.decodeTileId seedc.tileId, ?_, htable⟩
    rw [hsim, centreCell_eq_placeR5 D hcenter, ← hseedc]
    exact ProgramData.decodeSeed_eq_of_no_earlier (pre := []) (post := rest) (by simpa using hprog)
      (by simp)
  · intro y hy
    rw [hsim]
    cases hdec : D.program.decodeSeed index (centreCell D Paper.GridLayout.slice y) with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hdec
        rw [centreCell_eq_placeR5 D hcenter] at hpos
        rw [hprog, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · rw [hseedc] at hpos
          exact hy (eq_of_placeR5_centre_eq D.n hpos).symm
        · obtain ⟨r, hr, hre⟩ := hrest entry hmem
          rw [hre] at hpos
          exact seedRel_centre_free D.n hT ho words hr _ _ (rel_of_placeR5_eq D.n hpos)

/-- **A2 for the emitted macroseed**: `seed_decodes`, for every `n`. -/
theorem seed_decodes_emitted (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    {T : SeedColumns.Templates} (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14)
    {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0) (words : Fin 4 → List Bool)
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 =
      placeR5 D.n (e.1.decode 2) (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell))
    (hrest : ∀ x ∈ rest, ∃ r ∈ seedRel D.n T o words, x.position 3 = placeR5 D.n (e.1.decode 2) r)
    (htable : D.seedOf (index.decodeTileId seedc.tileId) = some (code.tileOfId e.2)) :
    D.representation.represented Paper.GridLayout.slice D.simulator.seed = (code.system hcode).seed :=
  seed_decodes_of_census hseed (census_emitted D hcenter hT ho words hprog hseedc hrest htable)

/-- **A3 for the emitted macroseed**: `seed_quiescent` (exactly `AnchorDecoded`), for every
`n`. -/
theorem seed_quiescent_emitted (D : R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    {T : SeedColumns.Templates} (hT : ∀ b f l, ∀ e ∈ T b f l, e.z ≠ -14)
    {o : Fin 4 → Position 3} (ho : ∀ k, o k 2 = 0) (words : Fin 4 → List Bool)
    {y₀ : Position 2} {t₀ : TileType 2 (GluePort code.Label)}
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 =
      placeR5 D.n y₀ (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell))
    (hrest : ∀ x ∈ rest, ∃ r ∈ seedRel D.n T o words, x.position 3 = placeR5 D.n y₀ r)
    (htable : D.seedOf (index.decodeTileId seedc.tileId) = some t₀) :
    D.representation.AnchorDecoded Paper.GridLayout.slice D.anchor D.simulator.seed :=
  seed_quiescent_of_census (census_emitted D hcenter hT ho words hprog hseedc hrest htable)

#print axioms seedRel_centre_free
#print axioms eq_of_placeR5_centre_eq
#print axioms centreCell_eq_placeR5
#print axioms census_emitted
#print axioms seed_decodes_emitted
#print axioms seed_quiescent_emitted

end Tile.Section4.Round3.MacroSeedR5Census
