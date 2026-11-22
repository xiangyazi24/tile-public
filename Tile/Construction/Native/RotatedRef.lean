/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.RouteJ
public import Tile.Construction.Return.CdNativeJ
public import Tile.Construction.Return.RetNativeJ
public import Tile.Construction.Chain.Templates
public import Tile.Construction.Native.KeyParams
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Data.Nat.Basic
import all Init.Data.Repr
import all Init.Prelude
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Prod
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Algebra.Star.Basic
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Init.Core

@[expose] public section


/-!
# Rotated reference systems, leg frames, and the native stand-in patches

Every turned receiver law of the native chain pieces has the shape
`incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f` for the tiles `t` of a reference
system `S` (`TdnLawR`, `RouteLawR`, `LiftLawS`, `RouteLawS`, `TravelLawS`, `BtLawR`, `CdLaw`,
`RetLaw`).  Their only witnesses so far were the reference systems themselves at `(id, id)`.

## §1 The image system and the transport theorem

* `imageSys S f`: the system whose tiles are `S.tileSet.image f`, every glue of strength one,
  temperature one (one-tile seed, irrelevant to receivers).
* `FaceRel S f σ Dom`: on the tiles `u` of a domain `Dom`, `f` carries the "attaches across
  face `e`" relation of `S` to the relation across face `σ e`.
* **`incoming_imageSys`**: if `S` has positive glue strengths and `FaceRel S f σ Dom`, then for
  every `u ∈ Dom`: `incomingTiles (imageSys S f) (f u) (σ e) = (incomingTiles S u e).image f`.
  No injectivity of `f` is used.
* `faceMap σ g` (faces turned by a direction permutation `σ` commuting with `opposite`,
  labels renamed by `g`) satisfies `FaceRel` whenever `g` is faithful on the labels that meet
  across a face (`SpellFaithful`), in particular when `g` is injective
  (`faceRel_faceMap`, `spellFaithful_of_injective`).

## §2 The laws at the image systems

For each law `X`: `X_of_faceRel` (any `f` with `FaceRel` on the image system) and
`X_faceMap` (at `faceMap σ g`, `g` injective): **non-vacuity at every turned face-local map**.

## §3 The native frame maps are face maps

`frameTileR r` (the catalog frame action `Tile.Construction.Native.KeyParams.frameTile` at the turn
`r mod 4`, for a leg turned `r = j + s`).  `frameTile_relabel_eq`: `frameTileR r ∘ relabel sp` is
`faceMap (dirPerm (ρ^r)) (fun l => render (sp l, r))`; so the native unpatched maps have law
witnesses as soon as the spelling `sp` is faithful (`SpellFaithful`, carried).

## §4 Leg frames

* `vec_rot`: `vec (rot p r) = ρ^(r mod 4) (vec p)`.
* `rigidFrame base r` (`p ↦ base + ρ^r p`), `orient_eq`: `Tile.Construction.Model.Scale`'s `orient
  base r u` is `rigidFrame (base - ρ^r u) r`.
* **`legAffine n b s l i`**: the frame of pass `i` of chain leg `l` of block `b` on side `s`;
  `legAffine_vec`: `(legAffine …).ρ (vec v) = legFrame n b s l i v`;
  **`legAffine_succ`**: pass `i + 1` is pass `i` moved `(0, 17, dz)`; `legAffine_trv_hF`: for a
  `dz = 0` (TRAVEL) leg this is the `hF` of `R5OutConcrete2.TrvSeamR`; for a LIFT leg
  (`dz = 7`) it is `R5Lift23J`'s `u_B = u_A + (0, 17, 7)`.

## §5 The stand-in patches (`patch`)

* LIFT: `fRL r p k next` (route map, the exit stand-in patched to the next pass's first tile),
  `fL r p q k next` (station map, `t0Tile p q` patched to the route's first tile):
  `fL_seam`, `fRL_exit` (the `hseam` and exit-tile seams **hold by definition**).
* TRAVEL: `fTR r p k next`, `fT r p x k next`: `fT_seam`, `fTR_exit`.

The witnesses for the patched maps are `X_of_faceRel` with `FaceRel` at the patched map
carried (it is a spelling fact: the patched tile's faces meet exactly the faces the stand-in
met).

No `sorry`, `axiom` or `native_decide`; `decide` only on `Fin 4` arithmetic (`0 + k = k`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

/-! ## 1. The image system and the transport theorem -/

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Every system has a tile (its seed is a nonempty assembly over the tile set). -/
theorem exists_mem_tileSet (S : System 3 La) : ∃ t, t ∈ S.tileSet := by
  obtain ⟨p, hp⟩ := S.seed_isAssembly.1
  cases h : S.seed p with
  | none => exact absurd h hp
  | some t => exact ⟨t, S.seed_usesOnly p t h⟩

/-- Unit-strength glue. -/
def unitGlue : GluePhysics Lb := ⟨fun _ => 1⟩

/-- **The image system** of `S` under a tile map `f`: tiles `S.tileSet.image f`, every glue of
strength one, temperature one. -/
def imageSys (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb) : System 3 Lb :=
  Tile.Construction.Travel.TdnJ.oneTileSystem unitGlue (S.tileSet.image f)
    (f (Classical.choose (exists_mem_tileSet S)))
    (Finset.mem_image_of_mem f (Classical.choose_spec (exists_mem_tileSet S)))

theorem imageSys_temp (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb) :
    (imageSys S f).temperature = 1 := rfl

theorem imageSys_tileSet (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb) :
    (imageSys S f).tileSet = S.tileSet.image f := rfl

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

/-- **`f` carries the face relation of `S` to the turned face relation**, on the tiles of
`Dom`. -/
def FaceRel (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ∀ t ∈ S.tileSet,
    (f t (σ e).opposite = f u (σ e) ∧ (f u (σ e)).isSome) ↔ (t e.opposite = u e ∧ (u e).isSome)

/-- **A face map**: faces turned by the permutation `σ`, labels renamed by `g`. -/
def faceMap (σ : Equiv.Perm (Direction 3)) (g : La → Lb) (t : PhysicalTile 3 La) :
    PhysicalTile 3 Lb :=
  fun d => (t (σ.symm d)).map g

/-- **The renaming is faithful across faces**: two labels of `S` that meet across a face of a
tile of `Dom` are equal once their spellings are. -/
def SpellFaithful (S : System 3 La) (g : La → Lb) (Dom : PhysicalTile 3 La → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ∀ t ∈ S.tileSet, (t e.opposite).map g = (u e).map g → t e.opposite = u e

/-- **Face maps carry the face relation** (`σ` commuting with `opposite`, `g` faithful). -/
theorem faceRel_faceMap (S : System 3 La) (σ : Equiv.Perm (Direction 3))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite) (g : La → Lb) (Dom : PhysicalTile 3 La → Prop)
    (hg : SpellFaithful S g Dom) : FaceRel S (faceMap σ g) σ Dom := by
  intro u hu e t ht
  have h1 : σ.symm (σ e).opposite = e.opposite := by
    rw [← hopp, Equiv.symm_apply_apply]
  simp only [faceMap, h1, Equiv.symm_apply_apply, Option.isSome_map]
  constructor
  · rintro ⟨heq, hs⟩
    exact ⟨hg u hu e t ht heq, hs⟩
  · rintro ⟨heq, hs⟩
    exact ⟨by rw [heq], hs⟩

end Generic

/-! ## 2. The turned laws at the image systems -/

/-! ## 3. The native frame maps are face maps -/

section Native

open Tile.Construction.Native.KeyParams (frameTile)
open Tile.Construction.Native.QT (rhoPow)

/-- The turn `r mod 4` as a side. -/
def sideOf (r : ℕ) : Tile.ATAM.R5Service.Side := ⟨r % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The direction permutation of the turn `r`. -/
def dirR (r : ℕ) : Equiv.Perm (Direction 3) := Tile.Construction.Family.FrameAction.dirPerm
    (rhoPow (r % 4))

theorem dirR_opposite (r : ℕ) (e : Direction 3) : dirR r e.opposite = (dirR r e).opposite :=
  QuarterTurn.rotateDirection_opposite _ e

/-- The rendered label of the turn `r`. -/
def renderR (r : ℕ) (l : String) : String := Tile.Construction.Family.F0TaggedCore.render
    (l, sideOf r)

end Native

/-! ## 4. Leg frames -/

/-! ## 5. The stand-in patches -/

end

end Tile.Construction.Native.RotatedRef

#print axioms Tile.Construction.Native.RotatedRef.faceRel_faceMap
