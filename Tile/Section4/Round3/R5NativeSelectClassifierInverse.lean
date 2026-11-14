/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSelectClassifierSourceWrite
public import Tile.Section4.Round3.R5SelectRowNamesBridge
import all Init.Data.Repr
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Data.List.Basic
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
import all Init.Data.Bool
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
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
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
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
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Core

@[expose] public section


/-!
# SELECT station provenance and structured source inverse

The station constructor inverse only examines the four symbolic slot shapes
and the five fixed extras in each source leaf. It never enumerates transition
rows or the physical stock. Physical source writes are reflected through the fixed frame and cannot come
from the structural keyed-return branch. The remaining boundary is the
class-template renderer: the read bit and bond suffix must recover the
structured store class. This module does not claim that final converse.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeSelectClassifier

open Tile.ATAM Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Checker.FiniteSingletonTrace

/-- The actual source leaf after the odd elbow transformation. -/
def installedData (d : Fin 4) (odd : Bool) : Data :=
  if odd then (FamilySelect.oddData d).elbow else FamilySelect.evenData d

/-- The store-class filter of each symbolic shape is either empty or the
single commit constructor. No source transition table is unfolded. -/
theorem store_slots (d : Fin 4) (odd b bp' bp : Bool) :
    ((installedData d odd).slots b bp').filter
      (fun x => decide (x.2.1.classAt zp = some (storeClass odd bp))) =
    if b = false ∧ bp' = bp then
      [(pos 0 (-1) 0, commitKind d odd bp, Mode.choice)] else [] := by
  fin_cases d <;> cases odd <;> cases b <;> cases bp' <;> cases bp <;> rfl

/-- A store class in a source shape identifies read zero, the written bit,
and the complete commit kind, including every non-store face. -/
theorem select_store_slot_inv (d : Fin 4) (odd b bp' bp : Bool) (x : Slot)
    (hx : x ∈ (installedData d odd).slots b bp')
    (hc : x.2.1.classAt zp = some (storeClass odd bp)) :
    b = false ∧ bp' = bp ∧ x.2.1 = commitKind d odd bp := by
  have hfilter : x ∈ ((installedData d odd).slots b bp').filter
      (fun y => decide (y.2.1.classAt zp = some (storeClass odd bp))) :=
    List.mem_filter.mpr ⟨hx, by simpa using hc⟩
  rw [store_slots] at hfilter
  split_ifs at hfilter with h
  · have heq := List.mem_singleton.mp hfilter
    exact ⟨h.1, h.2, congrArg (fun y : Slot => y.2.1) heq⟩
  · exact False.elim (List.not_mem_nil hfilter)

/-- None of the five fixed extras has an upward SELECT store class. -/
theorem extras_store_filter (d : Fin 4) (odd bp : Bool) :
    ((installedData d odd).extras).filter
      (fun t => decide ((t zp).map Prod.fst = some (storeClass odd bp))) = [] := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

/-- The installed source stock's structured store face recovers an actual
transition row and its commit tile. Renderer injectivity is not assumed. -/
theorem source_store_inv (d : Fin 4) (odd bp : Bool) (t : PTile)
    (ht : t ∈ (installedData d odd).stock)
    (hc : (t zp).map Prod.fst = some (storeClass odd bp)) :
    ∃ r ∈ (selectData d odd).rows,
      r.b = false ∧ r.bp = bp ∧ t = commitTile d odd bp r := by
  rcases ((installedData d odd).mem_stock t).mp ht with ⟨r, hr, x, hx, rfl⟩ | he
  · have hclass : x.2.1.classAt zp = some (storeClass odd bp) := by
      simpa only [Data.tile, Kind.classAt, Option.map_map, Function.comp_def] using hc
    obtain ⟨hb, hbp, hk⟩ := select_store_slot_inv d odd r.b r.bp bp x hx hclass
    refine ⟨r, ?_, hb, hbp, ?_⟩
    · cases odd <;> exact hr
    · rw [hk]
      cases odd <;> rfl
  · have hm : t ∈ ((installedData d odd).extras).filter
        (fun v => decide ((v zp).map Prod.fst = some (storeClass odd bp))) :=
      List.mem_filter.mpr ⟨he, by simpa using hc⟩
    rw [extras_store_filter] at hm
    exact False.elim (List.not_mem_nil hm)

/-- Inverting physical family membership yields the actual source station
leaf or the actual symbolic keyed-return constructor, with no stock census. -/
theorem physical_source_inv (d : Fin 4) (τ : PhysicalTile 3 String)
    (ht : τ ∈ (FamilySelect.physicalFamily d).stock) :
    (∃ (odd : Bool) (t : PTile), t ∈ (installedData d odd).stock ∧
      τ = renderSelect d odd t) ∨
    (∃ i : FamilySelectKeyedRouteStructural.Index,
      τ = FrozenFrames.tile (CBPElbow.cbpFrameIndex d)
        (FamilySelectKeyedRouteStructural.sourceTile d i)) := by
  rw [FamilySelect.stock_physicalFamily] at ht
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
  change σ ∈ ((FamilySelect.stationStringFamily d).union
    (FamilySelectKeyedRouteStructural.stringFamily d)).stock at hσ
  rw [Family.stock_union] at hσ
  rcases Finset.mem_union.mp hσ with hs | hr
  · rw [FamilySelect.stationStringFamily, Family.stock_lift] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily] at hu
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp he
      left
      refine ⟨false, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp ho
      left
      refine ⟨true, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
  · obtain ⟨i, hi⟩ := Family.mem_stock.mp hr
    exact Or.inr ⟨i, congrArg (FrozenFrames.tile (CBPElbow.cbpFrameIndex d)) hi.symm⟩

/-- Cancel only the fixed frame of the upward source face. This reflects a
physical write into an actual structured label and its source spelling. -/
theorem renderSelect_sourceWrite_face (d : Fin 4) (odd bp : Bool) (t : PTile)
    (hw : R5CommonSelectSourceDecoder.SourceWrite d bp (renderSelect d odd t)) :
    ∃ (l : Label) (p : SourceSpell.Parity)
      (s u : R5CommonSelectSourceDecoder.StateName),
      t zp = some l ∧ FamilySelectSpelling.spell d (odd, l) =
        R5CommonSelectSourceDecoder.storeLabel d p bp s u := by
  obtain ⟨p, s, u, h⟩ := hw
  have hz : (FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  unfold renderSelect at h
  rw [FrozenFrames.tile_apply, hz, GlueLift.liftTile_apply] at h
  simp only [Option.map_map] at h
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨l, p, s, u, hl,
    FrozenFrames.label_injective (CBPElbow.cbpFrameIndex d) he⟩

set_option maxHeartbeats 800000 in
/-- Every keyed-return spelling has a route or launch header, which is
incompatible with the store header before either variable state field. -/
theorem keyed_spell_ne_store (d : Fin 4) (odd : Bool)
    (key : FamilySelectKeyedRouteStructural.Key)
    (port : FamilySelectKeyedRouteStructural.Port)
    (p : SourceSpell.Parity) (bp : Bool)
    (s t : R5CommonSelectSourceDecoder.StateName) :
    FamilySelectKeyedRouteStructural.spell d odd key port ≠
      R5CommonSelectSourceDecoder.storeLabel d p bp s t := by
  intro h
  have hlist := congrArg String.toList h
  fin_cases d <;> cases port <;> cases key <;>
    simp [FamilySelectKeyedRouteStructural.spell,
      FamilySelectKeyedRouteStructural.launchSpell,
      FamilySelectKeyedRouteStructural.stem,
      R5CommonSelectSourceDecoder.storeLabel,
      R5CommonSelectSourceDecoder.wrap_eq, SourceSpell.lab,
      String.toList_append, toString, Nat.repr, Nat.toDigits] at hlist

/-- A framed symbolic keyed-return tile cannot carry a source store face.
The proof inspects the port constructor rather than the physical stock. -/
theorem keyed_source_not_sourceWrite (d : Fin 4)
    (i : FamilySelectKeyedRouteStructural.Index) (bp : Bool) :
    ¬ R5CommonSelectSourceDecoder.SourceWrite d bp
      (FrozenFrames.tile (CBPElbow.cbpFrameIndex d)
        (FamilySelectKeyedRouteStructural.sourceTile d i)) := by
  rintro ⟨p, s, t, h⟩
  have hz : (FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  rw [FrozenFrames.tile_apply, hz] at h
  simp only [FamilySelectKeyedRouteStructural.sourceTile, Option.map_map] at h
  change ((FamilySelectKeyedRouteStructural.sourceFaces i.role zp).map
    (fun port => FrozenFrames.label (CBPElbow.cbpFrameIndex d)
      (FamilySelectKeyedRouteStructural.spell d i.parity i.key port))) = _ at h
  obtain ⟨port, _, he⟩ := Option.map_eq_some_iff.mp h
  exact keyed_spell_ne_store d i.parity i.key port p bp s t
    (FrozenFrames.label_injective (CBPElbow.cbpFrameIndex d) he)

/-- A physical store face in the SELECT family must belong to an installed
station leaf: the independent keyed-return branch is impossible. -/
theorem physical_sourceWrite_station (d : Fin 4) (bp : Bool)
    (τ : PhysicalTile 3 String)
    (ht : τ ∈ (FamilySelect.physicalFamily d).stock)
    (hw : R5CommonSelectSourceDecoder.SourceWrite d bp τ) :
    ∃ (odd : Bool) (t : PTile), t ∈ (installedData d odd).stock ∧
      τ = renderSelect d odd t ∧
      R5CommonSelectSourceDecoder.SourceWrite d bp (renderSelect d odd t) := by
  rcases physical_source_inv d τ ht with ⟨odd, t, ht, he⟩ | ⟨i, he⟩
  · exact ⟨odd, t, ht, he, he ▸ hw⟩
  · exact False.elim (keyed_source_not_sourceWrite d i bp (he ▸ hw))

/-- Once the source upward face has a read-zero store class, the actual
row certificate supplies semantic names and hence its written-bit grammar. -/
theorem sourceWrite_of_storeClass (d : Fin 4) (odd bp : Bool) (t : PTile)
    (ht : t ∈ (installedData d odd).stock)
    (hc : (t zp).map Prod.fst = some (storeClass odd bp)) :
    R5CommonSelectSourceDecoder.SourceWrite d bp (renderSelect d odd t) := by
  obtain ⟨r, hr, _, _, rfl⟩ := source_store_inv d odd bp t ht hc
  exact R5SelectSkipRows.renderedCommit_sourceWrite_of_rowNames d odd bp r
    (R5SelectRowNamesBridge.selectData_skipRowNames d odd r hr)

/-- A physical take face selects the true bit among the two structured
read-zero store classes. No source-state indices or rows are enumerated. -/
theorem sourceWrite_true_storeClass_bit (d : Fin 4) (odd bp : Bool) (t : PTile)
    (ht : t ∈ (installedData d odd).stock)
    (hc : (t zp).map Prod.fst = some (storeClass odd bp))
    (hw : R5CommonSelectSourceDecoder.SourceWrite d true (renderSelect d odd t)) :
    bp = true := by
  cases bp
  · exact False.elim (R5CommonSelectSourceDecoder.sourceWrite_not_both d _ hw
      (sourceWrite_of_storeClass d odd false t ht hc))
  · rfl

/-- The remaining renderer classifier only needs to recognize one of the
two read-zero commit store classes. The physical write determines which one. -/
theorem sourceWrite_true_commit_of_storeClass (d : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (installedData d odd).stock)
    (hc : ∃ bp, (t zp).map Prod.fst = some (storeClass odd bp))
    (hw : R5CommonSelectSourceDecoder.SourceWrite d true (renderSelect d odd t)) :
    ∃ r ∈ (selectData d odd).rows,
      r.b = false ∧ r.bp = true ∧ t = commitTile d odd true r := by
  obtain ⟨bp, hc⟩ := hc
  have hb := sourceWrite_true_storeClass_bit d odd bp t ht hc hw
  subst bp
  exact source_store_inv d odd true t ht hc

end Tile.Section4.Round3.R5NativeSelectClassifier

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.select_store_slot_inv
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.source_store_inv
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.physical_source_inv

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.keyed_source_not_sourceWrite

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.renderSelect_sourceWrite_face

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.physical_sourceWrite_station

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.sourceWrite_of_storeClass
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.sourceWrite_true_storeClass_bit
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.sourceWrite_true_commit_of_storeClass
