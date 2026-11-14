/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TdnRouteJ
public import Tile.Section4.Round3.R5CdNativeJ
public import Tile.Section4.Round3.R5RetNativeJ
public import Tile.Section4.Round3.R5ChainTemplatesGen
public import Tile.Section4.Round3.R5NativeKeyParams
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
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
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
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

`frameTileR r` (the catalog frame action `R5NativeKeyParams.frameTile` at the turn `r mod 4`,
for a leg turned `r = j + s`).  `frameTile_relabel_eq`: `frameTileR r ∘ relabel sp` is
`faceMap (dirPerm (ρ^r)) (fun l => render (sp l, r))`; so the native unpatched maps have law witnesses as soon as the spelling `sp` is
faithful (`SpellFaithful`, carried).

## §4 Leg frames

* `vec_rot`: `vec (rot p r) = ρ^(r mod 4) (vec p)`.
* `rigidFrame base r` (`p ↦ base + ρ^r p`), `orient_eq`: `ScaleR5`'s `orient base r u` is
  `rigidFrame (base - ρ^r u) r`.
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

namespace Tile.Section4.Round3.R5RotatedRef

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
  Tile.Section4.U4.TravelTdnJ.oneTileSystem unitGlue (S.tileSet.image f)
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

/-- **The transport theorem**: on the image system, the receivers of `f u` across `σ e` are the
images of the receivers of `u` across `e`. -/
theorem incoming_imageSys (S : System 3 La) (hS : ∀ l, 0 < S.glue.strength l)
    {f : PhysicalTile 3 La → PhysicalTile 3 Lb} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} (h : FaceRel S f σ Dom) {u : PhysicalTile 3 La}
    (hu : Dom u) (e : Direction 3) :
    incomingTiles (imageSys S f) (f u) (σ e) = (incomingTiles S u e).image f := by
  have hU : ∀ a b : GluePort Lb,
      0 < (imageSys S f).glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
    fun a b => pos_bond_iff unitGlue (fun _ => Nat.one_pos) a b
  have hS' : ∀ a b : GluePort La,
      0 < S.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
    fun a b => pos_bond_iff S.glue hS a b
  ext x
  simp only [incomingTiles, imageSys_tileSet, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hpos⟩
    exact ⟨t, ⟨ht, (hS' _ _).mpr ((h u hu e t ht).mp ((hU _ _).mp hpos))⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hpos⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, (hU _ _).mpr ((h u hu e t ht).mpr ((hS' _ _).mp hpos))⟩

/-- **A face map**: faces turned by the permutation `σ`, labels renamed by `g`. -/
def faceMap (σ : Equiv.Perm (Direction 3)) (g : La → Lb) (t : PhysicalTile 3 La) :
    PhysicalTile 3 Lb :=
  fun d => (t (σ.symm d)).map g

/-- **The renaming is faithful across faces**: two labels of `S` that meet across a face of a
tile of `Dom` are equal once their spellings are. -/
def SpellFaithful (S : System 3 La) (g : La → Lb) (Dom : PhysicalTile 3 La → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ∀ t ∈ S.tileSet, (t e.opposite).map g = (u e).map g → t e.opposite = u e

theorem spellFaithful_of_injective (S : System 3 La) {g : La → Lb} (hg : Function.Injective g)
    (Dom : PhysicalTile 3 La → Prop) : SpellFaithful S g Dom :=
  fun _ _ _ _ _ h => Option.map_injective hg h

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

section Laws

variable {L' : Type} [DecidableEq L']

open Tile.Section4.Round3.R5TdnRouteJ (TdnLawR RouteLawR)
open Tile.Section4.Round3.R5CdNativeJ (CdLaw)
open Tile.Section4.Round3.R5RetNativeJ (RetLaw refRet)

theorem tdnLawR_of_faceRel {f : PhysicalTile 3 Tile.Section4.Round3.R5TdnStructJ.GLab →
    PhysicalTile 3 L'} {σ : Direction 3 → Direction 3}
    (h : FaceRel Tile.Section4.Round3.R5TdnStructJ.globSys f σ (fun _ => True)) :
    TdnLawR f σ (imageSys Tile.Section4.Round3.R5TdnStructJ.globSys f) :=
  ⟨rfl, fun _ _ _ _ _ e => incoming_imageSys _ (fun _ => Nat.one_pos) h trivial e⟩

theorem routeLawR_of_faceRel {f : PhysicalTile 3 Tile.Section4.Round3.R5TdnRouteJ.GR →
    PhysicalTile 3 L'} {σ : Direction 3 → Direction 3}
    (h : FaceRel Tile.Section4.Round3.R5TdnRouteJ.routeSys f σ (fun _ => True)) :
    RouteLawR f σ (imageSys Tile.Section4.Round3.R5TdnRouteJ.routeSys f) :=
  ⟨fun _ _ _ _ e => incoming_imageSys _ (fun _ => Nat.one_pos) h trivial e⟩

theorem cdLaw_of_faceRel {f : PhysicalTile 3 Tile.Section4.U4.CDprimeStructural.Port →
    PhysicalTile 3 L'} {σ : Direction 3 → Direction 3}
    (h : FaceRel Tile.Section4.Round3.R5CdNativeJ.refSys f σ (fun _ => True)) :
    CdLaw f σ (imageSys Tile.Section4.Round3.R5CdNativeJ.refSys f) :=
  ⟨rfl, fun _ e => incoming_imageSys _ (fun _ => Nat.one_pos) h trivial e⟩

theorem retLaw_of_faceRel {f : PhysicalTile 3 Tile.Section4.Round3.PassDriverReturnGenerated.Label →
    PhysicalTile 3 L'} {σ : Direction 3 → Direction 3}
    (h : FaceRel refRet f σ (fun _ => True)) :
    RetLaw σ f (imageSys refRet f) (fun _ _ => False) :=
  ⟨rfl, fun _ _ e _ => incoming_imageSys _ (fun _ => Nat.one_pos) h trivial e⟩

variable (σ : Equiv.Perm (Direction 3)) (hopp : ∀ e, σ e.opposite = (σ e).opposite)
include hopp

theorem tdnLawR_faceMap (g : Tile.Section4.Round3.R5TdnStructJ.GLab → L') (hg : Function.Injective g) :
    TdnLawR (faceMap σ g) σ (imageSys Tile.Section4.Round3.R5TdnStructJ.globSys (faceMap σ g)) :=
  tdnLawR_of_faceRel (faceRel_faceMap _ σ hopp g _ (spellFaithful_of_injective _ hg _))

theorem routeLawR_faceMap (g : Tile.Section4.Round3.R5TdnRouteJ.GR → L') (hg : Function.Injective g) :
    RouteLawR (faceMap σ g) σ
      (imageSys Tile.Section4.Round3.R5TdnRouteJ.routeSys (faceMap σ g)) :=
  routeLawR_of_faceRel (faceRel_faceMap _ σ hopp g _ (spellFaithful_of_injective _ hg _))

theorem cdLaw_faceMap (g : Tile.Section4.U4.CDprimeStructural.Port → L')
    (hg : Function.Injective g) :
    CdLaw (faceMap σ g) σ (imageSys Tile.Section4.Round3.R5CdNativeJ.refSys (faceMap σ g)) :=
  cdLaw_of_faceRel (faceRel_faceMap _ σ hopp g _ (spellFaithful_of_injective _ hg _))

theorem retLaw_faceMap (g : Tile.Section4.Round3.PassDriverReturnGenerated.Label → L')
    (hg : Function.Injective g) :
    RetLaw σ (faceMap σ g) (imageSys refRet (faceMap σ g)) (fun _ _ => False) :=
  retLaw_of_faceRel (faceRel_faceMap _ σ hopp g _ (spellFaithful_of_injective _ hg _))

end Laws

/-! ## 3. The native frame maps are face maps -/

section Native

open Tile.Section4.Round3.R5NativeKeyParams (frameTile)
open Tile.Section4.Round3.QT (rhoPow)

/-- The turn `r mod 4` as a side. -/
def sideOf (r : ℕ) : Tile.ATAM.R5Service.Side := ⟨r % 4, Nat.mod_lt _ (by norm_num)⟩

/-- **The catalog frame action at the turn `r`** (a leg turned `j + s`). -/
def frameTileR (r : ℕ) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  frameTile (sideOf r) t

/-- The direction permutation of the turn `r`. -/
def dirR (r : ℕ) : Equiv.Perm (Direction 3) := Tile.Section4.U4.FrameAction.dirPerm (rhoPow (r % 4))

theorem dirR_opposite (r : ℕ) (e : Direction 3) : dirR r e.opposite = (dirR r e).opposite :=
  QuarterTurn.rotateDirection_opposite _ e

/-- The rendered label of the turn `r`. -/
def renderR (r : ℕ) (l : String) : String := Tile.Section4.U4.FamilyF0TaggedCore.render (l, sideOf r)

/-- **The native frame map of a spelling is a face map.** -/
theorem frameTile_relabel_eq {α : Type} (r : ℕ) (sp : α → String) :
    (fun t => frameTileR r (Tile.Section4.Round3.R5Lift1J.relabel sp t)) =
      faceMap (dirR r) (fun l => renderR r (sp l)) := by
  have h0 : ∀ k : Fin 4, (0 : Fin 4) + k = k := by decide
  funext t d
  simp only [frameTileR, frameTile, faceMap, renderR, GlueLift.liftTile_apply,
    Tile.Section4.U4.FrameAction.rotateTile_apply, Tile.Section4.U4.FrameAction.standard_rotDir_symm_apply,
    Tile.Section4.U4.FrameAction.standard_rotLabel, Tile.Section4.Round3.R5Lift1J.relabel, Option.map_map]
  congr 1
  funext l
  simp [Tile.Section4.U4.FrameAction.tagAdd, Tile.Section4.U4.FrameAction.tag0, h0, sideOf]

end Native

/-! ## 4. Leg frames -/

section Legs

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame vec_rotSide)
open Tile.Section4.Round3.QT (rhoPow)
open Tile.Section4.Round3.RetentionR5Home (vec Leg)
open Tile.Section4.Round3.ScaleR5 (Pt rot)
open Tile.Section4.Round3.R5ChainTemplatesGen (legFrame legBase legFrame_eq orient toPt vec_toPt
  leg_place_shift)
open Tile.Section4.Round3.R5ChainFootprint (ChainLeg)

/-- **`ScaleR5.rot` on lattice vectors is the quarter turn `ρ^(r mod 4)`.** -/
theorem vec_rot (p : Pt) (r : ℕ) : vec (rot p r) = (rhoPow (r % 4)).rotatePosition (vec p) := by
  have h : rot p r = rot p (sideOf r).val := by
    show Tile.Section4.Round3.ScaleR5.rot1^[r % 4] p = Tile.Section4.Round3.ScaleR5.rot1^[r % 4 % 4] p
    rw [Nat.mod_mod]
  rw [h, Tile.Section4.Round3.R5ServiceInstallLayout.rot_eq_rotSide, vec_rotSide]
  rfl

/-- **The rigid frame** `p ↦ base + ρ^r p`. -/
def rigidFrame (base : Position 3) (r : ℕ) : AffineFrame where
  ρ q := Position.translate base ((rhoPow (r % 4)).rotatePosition q)
  σ := QuarterTurn.rotateDirection (rhoPow (r % 4))
  L := (rhoPow (r % 4)).rotatePosition
  inj p q h := QuarterTurn.rotatePosition_injective _ (Position.translate_injective _ h)
  surj d := ⟨QuarterTurn.rotateDirection (rhoPow (r % 4)).inverse d,
    QuarterTurn.rotateDirection_inverse_right _ d⟩
  step p e := by
    show Position.translate base ((rhoPow (r % 4)).rotatePosition (Position.translate e.step p)) =
      Position.translate (QuarterTurn.rotateDirection (rhoPow (r % 4)) e).step
        (Position.translate base ((rhoPow (r % 4)).rotatePosition p))
    rw [QuarterTurn.rotatePosition_translate, QuarterTurn.rotateDirection_step,
      Position.translate_commute]
  lin v p := by
    show Position.translate base ((rhoPow (r % 4)).rotatePosition (Position.translate v p)) =
      Position.translate ((rhoPow (r % 4)).rotatePosition v)
        (Position.translate base ((rhoPow (r % 4)).rotatePosition p))
    rw [QuarterTurn.rotatePosition_translate, Position.translate_commute]

/-- **`ScaleR5`'s carriage is a rigid frame**: `orient base r u = rigidFrame (base - ρ^r u) r`. -/
theorem orient_eq (base u q : Position 3) (r : ℕ) :
    orient base r u q = (rigidFrame (base - (rhoPow (r % 4)).rotatePosition u) r).ρ q := by
  unfold orient
  rw [vec_rot, vec_toPt]
  show base + (rhoPow (r % 4)).rotatePosition (q - u) =
    Position.translate (base - (rhoPow (r % 4)).rotatePosition u) ((rhoPow (r % 4)).rotatePosition q)
  rw [sub_eq_add_neg q u, QuarterTurn.rotatePosition_add, QuarterTurn.rotatePosition_neg]
  funext k
  simp only [Position.translate_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- **The frame of pass `i` of chain leg `l`** of block `b` on side `s`. -/
def legAffine (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) : AffineFrame :=
  rigidFrame (legBase n b s l i) (l.leg.j + s)

/-- The pass frame on leg-local cells is the leg frame. -/
theorem legAffine_vec (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) (v : Pt) :
    (legAffine n b s l i).ρ (vec v) = legFrame n b s l i v := by
  rw [legFrame_eq, vec_rot]
  rfl

/-- Pass `i + 1` of a leg is pass `i` moved `(0, 17, dz)`. -/
theorem place_succ (l : Leg) (i : ℤ) (v : Pt) : l.place (i + 1) v = l.place i (v + (0, 17, l.dz)) := by
  obtain ⟨x, y, z⟩ := v
  rw [leg_place_shift l (i + 1) x y z,
    show ((x, y, z) + ((0 : ℤ), (17 : ℤ), l.dz) : Pt) = (x + 0, y + 17, z + l.dz) from rfl,
    leg_place_shift l i]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- **The step of a leg in its frames**: the frame of pass `i + 1` is the frame of pass `i`
moved `(0, 17, dz)` (TRAVEL `dz = 0`; LIFT `dz = 7`). -/
theorem legAffine_succ (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) (q : Position 3) :
    (legAffine n b s l (i + 1)).ρ q =
      (legAffine n b s l i).ρ (Position.translate (vec (0, 17, l.leg.dz)) q) := by
  have hb : legBase n b s l (i + 1) =
      legBase n b s l i + (rhoPow ((l.leg.j + s) % 4)).rotatePosition (vec (0, 17, l.leg.dz)) := by
    rw [← vec_rot, ← legFrame_eq]
    unfold legBase legFrame
    rw [place_succ, zero_add]
  show Position.translate (legBase n b s l (i + 1)) ((rhoPow ((l.leg.j + s) % 4)).rotatePosition q) =
    Position.translate (legBase n b s l i)
      ((rhoPow ((l.leg.j + s) % 4)).rotatePosition (Position.translate (vec (0, 17, l.leg.dz)) q))
  rw [hb, QuarterTurn.rotatePosition_translate]
  funext k
  simp only [Position.translate_apply, Pi.add_apply]
  ring

/-- **The TRAVEL inter-pass frame step** (`R5OutConcrete2.TrvSeamR.hF`) on a `dz = 0` leg. -/
theorem legAffine_trv_hF (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ)
    (hdz : l.leg.dz = 0) (q : Position 3) :
    (legAffine n b s l (i + 1)).ρ q =
      (legAffine n b s l i).ρ (Position.translate (Tile.Section4.Round3.R5OutBtermLiftJ.P (0, 17, 0)) q) := by
  rw [legAffine_succ, hdz]
  rfl

end Legs

/-! ## 5. The stand-in patches -/

section Patch

/-- Change a map at one point. -/
def patch {α β : Type} (F : α → β) (a : α) (b : β) : α → β :=
  open Classical in fun t => if t = a then b else F t

theorem patch_self {α β : Type} (F : α → β) (a : α) (b : β) : patch F a b a = b := by
  simp [patch]

theorem patch_ne {α β : Type} (F : α → β) (a : α) (b : β) {t : α} (h : t ≠ a) :
    patch F a b t = F t := by
  simp [patch, h]

open Tile.Section4.Round3.R5Lift1J (relabel t0Tile Parity)
open Tile.Section4.Round3.R5Lift1RouteJ (tagR headE eT luTileR spellGR)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)

/-- **The native LIFT route map** at turn `r`: frame action of the route spelling, with the exit
stand-in (`luTileR` of `(p, k)`) patched to the next pass's first tile `next`. -/
def fRL (r : ℕ) (p : Parity) (k : RouteKey) (next : PhysicalTile 3 String) :
    PhysicalTile 3 Tile.Section4.Round3.R5Lift1RouteJ.GR → PhysicalTile 3 String :=
  patch (fun t => frameTileR r (relabel spellGR t)) (relabel (tagR p k) luTileR) next

/-- **The native LIFT station map** at turn `r`: frame action of the station spelling, with
the route stand-in `t0Tile p q` patched to the route's first tile. -/
def fL (r : ℕ) (p : Parity) (q : Tile.Section4.U4.LiftLft1R5Control.State) (k : RouteKey)
    (next : PhysicalTile 3 String) :
    PhysicalTile 3 Tile.Section4.Round3.R5Lift1J.GLab → PhysicalTile 3 String :=
  patch (fun t => frameTileR r (relabel Tile.Section4.Round3.R5Lift1J.spellG t)) (t0Tile p q)
    (fRL r p k next (relabel (tagR p k) (headE eT).t))

/-- **The LIFT station → route seam holds by definition** (`LiftDataR.hseam` with
`q = step (lastStation …)`). -/
theorem fL_seam (r : ℕ) (p : Parity) (q : Tile.Section4.U4.LiftLft1R5Control.State)
    (k : RouteKey) (next : PhysicalTile 3 String) :
    fL r p q k next (t0Tile p q) = fRL r p k next (relabel (tagR p k) (headE eT).t) :=
  patch_self _ _ _

/-- **The LIFT exit is the next pass's first tile, by definition** (the tile part of
`LiftSeamR.move`, `LiftTrvSeamRB.move`). -/
theorem fRL_exit (r : ℕ) (p : Parity) (k : RouteKey) (next : PhysicalTile 3 String) :
    fRL r p k next (relabel (tagR p k) luTileR) = next :=
  patch_self _ _ _

open Tile.Section4.Round3.R5TravelJ (portSpell spellRL tail0RL tail0J)

/-- **The native TRAVEL route map** at turn `r`: frame action, with the exit stand-in
(`luTile` spelled for `(p, k)`) patched to the next pass's first tile. -/
def fTR (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (next : PhysicalTile 3 String) :
    PhysicalTile 3 String → PhysicalTile 3 String :=
  patch (frameTileR r) (relabel (portSpell p k) Tile.Section4.Round3.R5OutBtermLiftJ.luTile) next

/-- **The native TRAVEL station map** at turn `r`: frame action of the station spelling, the
route stand-in `t0Tile p x` patched to the route's reset-tail head. -/
def fT (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (x : Tile.Section4.U4.TravelTrvR5Control.State) (k : Tile.Section4.U4.TravelTrvR5Key.Key)
    (next : PhysicalTile 3 String) :
    PhysicalTile 3 Tile.Section4.Round3.R5TravelJ.GLab → PhysicalTile 3 String :=
  patch (fun t => frameTileR r (relabel Tile.Section4.Round3.R5TravelJ.spellG t))
    (Tile.Section4.Round3.R5TravelJ.t0Tile p x) (tail0J (fTR r p k next) p k)

/-- **The TRAVEL station → route seam holds by definition** (`TrvPassR.hseamT`). -/
theorem fT_seam (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (x : Tile.Section4.U4.TravelTrvR5Control.State) (k : Tile.Section4.U4.TravelTrvR5Key.Key)
    (next : PhysicalTile 3 String) :
    fT r p x k next (Tile.Section4.Round3.R5TravelJ.t0Tile p x) = tail0J (fTR r p k next) p k :=
  patch_self _ _ _

/-- **The TRAVEL exit is the next pass's first tile, by definition** (`TrvSeamR.tile`). -/
theorem fTR_exit (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (next : PhysicalTile 3 String) :
    Tile.Section4.Round3.R5TravelJ.routeF (fTR r p k next) p k
      Tile.Section4.Round3.R5OutBtermLiftJ.luTile = next :=
  patch_self _ _ _

end Patch

end

end Tile.Section4.Round3.R5RotatedRef

#print axioms Tile.Section4.Round3.R5RotatedRef.incoming_imageSys
#print axioms Tile.Section4.Round3.R5RotatedRef.faceRel_faceMap
#print axioms Tile.Section4.Round3.R5RotatedRef.tdnLawR_faceMap
#print axioms Tile.Section4.Round3.R5RotatedRef.routeLawR_faceMap
#print axioms Tile.Section4.Round3.R5RotatedRef.cdLaw_faceMap
#print axioms Tile.Section4.Round3.R5RotatedRef.retLaw_faceMap
#print axioms Tile.Section4.Round3.R5RotatedRef.frameTile_relabel_eq
#print axioms Tile.Section4.Round3.R5RotatedRef.vec_rot
#print axioms Tile.Section4.Round3.R5RotatedRef.orient_eq
#print axioms Tile.Section4.Round3.R5RotatedRef.legAffine_vec
#print axioms Tile.Section4.Round3.R5RotatedRef.legAffine_succ
#print axioms Tile.Section4.Round3.R5RotatedRef.legAffine_trv_hF
#print axioms Tile.Section4.Round3.R5RotatedRef.fL_seam
#print axioms Tile.Section4.Round3.R5RotatedRef.fT_seam
#print axioms Tile.Section4.Round3.R5RotatedRef.fTR_exit
