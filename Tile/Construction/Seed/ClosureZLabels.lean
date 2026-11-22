/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.RootedNative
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
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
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
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# The `+z` label grammar of `seedClosure` (board input 3, presenter obstruction)

`Tile.Construction.Seed.RootedNative.presenter S seedClosure t` asks for a `seedClosure` type whose
`+z` label equals `t`'s `−z` label.  `Tile.Construction.Seed.RootedNative.x_side` describes the
labels of `seedClosure` only *off* `+z` (`DTile` leaves `+z` free).  This file closes that gap:

* **`up_label`**: every `+z` label of a `seedClosure` type is in `ZLabel`, i.e.
  - a SEED bond `SEED:d` (`seedLabel`; trees and centres),
  - a `c43-r1-DRP:`-prefixed label (`drpLabel`; DRP station and route faces, the
    `Tile.Construction.Labels.DRPString.contLaunch` continuation launches, and the SEED-root
    `Tile.Construction.Family.Seed.launch` variants),
  - a framed TDN₁₂ launch `Tile.Construction.Frames.Frozen.label j
    Tile.Construction.Family.SeedFrozenRoots.tdnLaunch` (the four v7g roots `tdnRoot`/`oddRoot`), or
  - a framed Q6SER port `Tile.Construction.Frames.Frozen.label j
    Tile.Construction.Labels.DRPString.portLabel` (the `+z` face of
    `Tile.Construction.Labels.DRPString.repairedHead`, in frame `j`).
  The two retired B0 launches `Tile.Construction.Labels.DRPString.oldLaunch` do **not** occur: their
  heads are removed by `keepRaw`, and the head chain's last serial tile (the only other carrier of
  the launch) is cut by `routeBodyTiles = (routeTiles …).dropLast`.
* **`presenter_zDown_ZLabel`**: a presenter's `−z` label is in `ZLabel`.
* **`not_presenter_of_zDown_none`, `not_presenter_of_not_ZLabel`,
  `not_presenter_of_prefixFree`**: a type whose `−z` face is blank, or whose `−z` label
  starts with none of `SEED:`, `c43-r1-DRP:`, `c43-r1-north[`, is not a presenter.

## Method

Constructor arguments only: the SEED family is the normalized image of
`node`/`root`/`centre` plus the four v7g `rootAtLaunch` roots; the DRP family is
`Tile.Construction.Frames.Frozen.tile j` of station tiles, route-body tiles, continuation heads and
the repaired head.  Every DRP generator except `repairedHead` carries `drpLabel`s on **all**
faces (`AllDrp`), proved by the serial-tile and fork constructors and a `dropLast` lemma
for the route body.  No `decide` over a stock or generated table; the only `decide`s are
on single literal strings.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ClosureZLabels

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Seed.RootedNative
  (seedClosure seedLabel drpLabel XLabel seedLabel_dir normalize_seed tile_face
    drp_drp native_tile_drp)

/-! ## The label set -/

/-- **The `+z` labels of `seedClosure`**: SEED bonds, the `c43-r1-DRP:` namespace, the
framed TDN₁₂ launch and the framed Q6SER port label. -/
def ZLabel (ℓ : String) : Prop :=
  XLabel ℓ ∨ ∃ j : Fin 4,
    ℓ = Tile.Construction.Frames.Frozen.label j Tile.Construction.Family.SeedFrozenRoots.tdnLaunch ∨
      ℓ = Tile.Construction.Frames.Frozen.label j Tile.Construction.Labels.DRPString.portLabel

/-- `contLaunch` is in the DRP namespace (so it is covered by `drpLabel`). -/
theorem contLaunch_drp (p : Bool) : drpLabel (Tile.Construction.Labels.DRPString.contLaunch p) :=
    ⟨_, rfl⟩

/-! ## SEED side -/

/-! ## DRP side: every source generator but `repairedHead` is all-DRP -/

/-- A DRP source tile all of whose faces (including `+z`) are in the DRP namespace. -/
def AllDrp (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → drpLabel a

theorem native_allDrp (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    AllDrp (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  rcases native_tile_drp t d a ha with h | h
  · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Tile.Construction.Seed.RootedNative.nativeLabel_drp g
  · exact h

theorem fork_allDrp (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : AllDrp t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_drp s

theorem station_allDrp (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : AllDrp t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_allDrp u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_allDrp u
  · apply fork_allDrp
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩

/-- A serial tile with DRP incoming/edge labels and a DRP final face is all-DRP. -/
theorem serial_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (i : Fin points.length) :
    AllDrp (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

/-- A **non-final** serial tile is all-DRP whatever its final face (it never shows it). -/
theorem serial_nonlast_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n)) (i : Fin points.length)
    (hi : i.val + 1 < points.length) :
    AllDrp (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hi, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | (exfalso; omega)

theorem serial_list_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : AllDrp t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_allDrp points producer incoming edge finalFace hin hedge hfinal i

/-- Membership in `dropLast` of a `finRange` image: a non-final index. -/
theorem mem_dropLast_map_finRange {α : Type} {n : ℕ} (f : Fin n → α) (t : α)
    (ht : t ∈ ((List.finRange n).map f).dropLast) :
    ∃ i : Fin n, i.val + 1 < n ∧ f i = t := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  simp only [List.length_dropLast, List.length_map, List.length_finRange] at hk
  refine ⟨⟨k, by omega⟩, by simp only; omega, ?_⟩
  simp [List.getElem_dropLast]

theorem headPoints_ne_nil : Tile.Construction.Labels.DRPString.headPoints ≠ [] := by
  rw [Tile.Construction.Labels.DRPString.headPoints, Tile.Construction.Labels.DRPString.polyline]
  exact List.cons_ne_nil _ _

theorem headTiles_ne_nil (p : Bool) (key launch : String) :
    Tile.Construction.Labels.DRPString.headTiles p key launch ≠ [] := by
  apply List.ne_nil_of_length_pos
  simp only [Tile.Construction.Labels.DRPString.headTiles,
      Tile.Construction.Labels.DRPString.serialTiles, List.length_map,
    List.length_finRange]
  exact List.length_pos_of_ne_nil headPoints_ne_nil

/-- **Route body.**  Every tile of `routeBodyTiles` is all-DRP: the only route tile that
shows the launch (`oldLaunch`/`contLaunch`) on `+z` is the head chain's last serial tile,
which `dropLast` removes. -/
theorem routeBody_allDrp (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeBodyTiles p cont n) : AllDrp t := by
  simp only [Tile.Construction.Labels.DRPString.routeBodyTiles,
      Tile.Construction.Labels.DRPString.routeTiles] at ht
  rw [List.dropLast_append_of_ne_nil (headTiles_ne_nil _ _ _)] at ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (((ht | rfl) | ht) | ht)
  · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
  · apply fork_allDrp
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · apply fork_allDrp
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_dropLast_map_finRange _ t ht
    exact serial_nonlast_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) i hi

/-- **Every kept DRP source role is all-DRP.**  Stations and route bodies by constructor;
the heads with `cont = true` show `contLaunch` (DRP namespace); the heads with
`cont = false` are the retired B0 heads `oldHead p`, excluded by `keepRaw`. -/
theorem raw_allDrp (i : Tile.Construction.Labels.DRPString.SourceRole)
    (hk : Tile.Construction.Labels.DRPString.keepRaw i) :
    AllDrp (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_allDrp _ _ _ (List.getElem_mem k.isLt)
  · exact routeBody_allDrp _ _ _ _ (List.getElem_mem k.isLt)
  · cases cont
    · exfalso
      have he : Tile.Construction.Labels.DRPString.rawGen (.inr (p, false)) =
          Tile.Construction.Labels.DRPString.oldHead p := rfl
      cases p
      · exact hk.1 he
      · exact hk.2 he
    · intro d a ha
      simp only [Tile.Construction.Labels.DRPString.rawGen,
          Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile,
        ↓reduceIte] at ha
      split_ifs at ha
      · cases ha; exact drp_drp _
      · cases ha; exact contLaunch_drp p

/-- The repaired head: DRP on `−z`, the Q6SER port label on `+z`, blank elsewhere. -/
theorem repaired_face (d : Direction 3) (a : String)
    (ha : Tile.Construction.Labels.DRPString.repairedHead d = some a) :
    drpLabel a ∨ a = Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha
  · cases ha; exact Or.inl (drp_drp _)
  · cases ha; exact Or.inr rfl

/-! ## The characterization and the presenter corollaries -/

/-! ### A literal-string test -/

/-- **Prefix-free test**: the label starts with none of `SEED:`, `c43-r1-DRP:`,
`c43-r1-north[` (the common prefix of `tdnLaunch` and `portLabel`).  Decidable on one
literal string. -/
def PrefixFree (ℓ : String) : Prop :=
  ¬ ("SEED:".toList <+: ℓ.toList) ∧ ¬ ("c43-r1-DRP:".toList <+: ℓ.toList) ∧
    ¬ ("c43-r1-north[".toList <+: ℓ.toList)

instance (ℓ : String) : Decidable (PrefixFree ℓ) := by unfold PrefixFree; infer_instance

end Tile.Construction.Seed.ClosureZLabels

#print axioms Tile.Construction.Seed.ClosureZLabels.raw_allDrp
