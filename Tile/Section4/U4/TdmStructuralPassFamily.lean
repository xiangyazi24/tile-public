/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdmStructuralStationShear
public import Tile.Section4.U4.TdmStructuralForkFamily
public import Std.Data.String.ToNat
import all Init.Prelude
import all Init.Data.List.Basic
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
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Zero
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
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.Finset.Card
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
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
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Data.Fintype.Card
import all Init.Data.Nat.Basic

@[expose] public section


/-!
The finite structural physical family for one TDM component, assembled from
the source-native station, guide, decision fork, and keyed return-route role
grammars.  The station and return route already include the outer `dz = -7`
cut edits and their private seven-tile bridges.  The guide and fork have no
edge crossing the cut, so only their exact source String relabelling is
needed here.

This module assembles physical roles.  Occurrence translations and the
ordered three-pass schedule are separate semantic data and cannot create a
new physical tile type.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TdmStructuralPassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TdmStructuralCore
open Tile.Section4.U4.FamilyF0TdmStructural

namespace Guide

open Tile.Section4.U4.TdmStructuralGuideFamily
open Tile.Section4.U4.FanStructuralGuide (toward prevPoint thisPoint)

/-- Exact physical spelling of one structured guide connector after the
source's mode suffixing pass. -/
def relabel (q : Params) (g : GuidePort) : String :=
  modeSpell q.2.1 (guidePortSpell q.1 q.2.2 g)

/-- Distinct fixed prefixes separate arbitrary suffixes without unfolding
those suffixes into character lists. -/
private theorem fixed_prefixes_disjoint (n : Nat) (a b x y : String)
    (ha : n ≤ a.toList.length) (hb : n ≤ b.toList.length)
    (hne : a.toList.take n ≠ b.toList.take n) : a ++ x ≠ b ++ y := by
  intro h
  have ht := congrArg (fun s : String => s.toList.take n) h
  rw [String.toList_append, String.toList_append,
    List.take_append_of_le_length ha, List.take_append_of_le_length hb] at ht
  exact hne ht

/-- The seven-character pass/parity field determines its parameters and
leaves its arbitrary following suffix unchanged. Only the six semantic
parameter pairs are inspected; edge indices remain symbolic. -/
private theorem guide_payload_injective (j j' : Pass) (p p' : Parity) (x y : String)
    (h : (parityName p ++ "," ++ passName j) ++ x =
      (parityName p' ++ "," ++ passName j') ++ y) :
    (j, p) = (j', p') ∧ x = y := by
  cases p <;> cases p' <;> fin_cases j <;> fin_cases j'
  all_goals
    first
    | exact ⟨rfl, (String.append_right_inj _).mp h⟩
    | (exfalso
       revert h
       apply fixed_prefixes_disjoint 7
       all_goals decide)

/-- Constructor equations keep serialization reduction separate from the
injectivity proof and retain symbolic decimal suffixes. -/
private theorem guide_entrance_eq (j : Pass) (p : Parity) :
    guidePortSpell j p .entrance =
      "c43-r1-guide-in[" ++ ((parityName p ++ "," ++ passName j) ++ "]") := by
  change ("c43-r1-guide-in[" ++ parityName p ++ "," ++ passName j ++ "]") = _
  simp only [String.append_assoc]

private theorem guide_edge_eq (j : Pass) (p : Parity) (k : Fin 62) :
    guidePortSpell j p (.edge k) =
      "c43-r1-edge[guide," ++
        ((parityName p ++ "," ++ passName j) ++ ("," ++ toString k.val ++ "]")) := by
  change ("c43-r1-edge[guide," ++ parityName p ++ "," ++ passName j ++
    "," ++ toString k.val ++ "]") = _
  simp only [String.append_assoc]

private theorem guide_fork_eq (j : Pass) (p : Parity) :
    guidePortSpell j p .fork =
      "c43-r1-guide-fork[" ++ ((parityName p ++ "," ++ passName j) ++ "]") := by
  change ("c43-r1-guide-fork[" ++ parityName p ++ "," ++ passName j ++ "]") = _
  simp only [String.append_assoc]

/-- The pre-mode guide spelling recovers its finite semantic parameters. Mixed
port constructors are separated by their literal source prefixes; only the
edge/edge case uses decimal-string injectivity. -/
theorem guidePortSpell_product_injective :
    Function.Injective
      (fun x : (Pass × Parity) × GuidePort => guidePortSpell x.1.1 x.1.2 x.2) := by
  rintro ⟨⟨j, p⟩, g⟩ ⟨⟨j', p'⟩, g'⟩ h
  change guidePortSpell j p g = guidePortSpell j' p' g' at h
  have cancelPrefix {pre a b : String} (h' : pre ++ a = pre ++ b) : a = b :=
    (String.append_right_inj pre).mp h'
  cases g with
  | entrance =>
      cases g' with
      | entrance =>
          have hc : (parityName p ++ "," ++ passName j) ++ "]" =
              (parityName p' ++ "," ++ passName j') ++ "]" := by
            apply cancelPrefix (pre := "c43-r1-guide-in[")
            rw [guide_entrance_eq j p, guide_entrance_eq j' p'] at h
            exact h
          obtain ⟨hjp, _⟩ := guide_payload_injective j j' p p' "]" "]" hc
          cases hjp
          rfl
      | edge k =>
          rw [guide_entrance_eq j p, guide_edge_eq j' p' k] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-guide-in[" "c43-r1-edge[guide,"
            _ _ (by decide) (by decide) (by decide) h
      | fork =>
          rw [guide_entrance_eq j p, guide_fork_eq j' p'] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-guide-in[" "c43-r1-guide-fork["
            _ _ (by decide) (by decide) (by decide) h
  | edge k =>
      cases g' with
      | entrance =>
          rw [guide_edge_eq j p k, guide_entrance_eq j' p'] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-edge[guide," "c43-r1-guide-in["
            _ _ (by decide) (by decide) (by decide) h
      | edge k' =>
          have hc : (parityName p ++ "," ++ passName j) ++ ("," ++ toString k.val ++ "]") =
              (parityName p' ++ "," ++ passName j') ++ ("," ++ toString k'.val ++ "]") := by
            apply cancelPrefix (pre := "c43-r1-edge[guide,")
            rw [guide_edge_eq j p k, guide_edge_eq j' p' k'] at h
            exact h
          obtain ⟨hjp, hk⟩ := guide_payload_injective j j' p p'
            ("," ++ toString k.val ++ "]") ("," ++ toString k'.val ++ "]") hc
          have hnum : toString k.val = toString k'.val :=
            (String.append_right_inj ",").mp ((String.append_left_inj "]").mp hk)
          change Nat.repr k.val = Nat.repr k'.val at hnum
          have hkk : k = k' := Fin.ext (Nat.repr_injective hnum)
          cases hjp
          cases hkk
          rfl
      | fork =>
          rw [guide_edge_eq j p k, guide_fork_eq j' p'] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-edge[guide," "c43-r1-guide-fork["
            _ _ (by decide) (by decide) (by decide) h
  | fork =>
      cases g' with
      | entrance =>
          rw [guide_fork_eq j p, guide_entrance_eq j' p'] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-guide-fork[" "c43-r1-guide-in["
            _ _ (by decide) (by decide) (by decide) h
      | edge k =>
          rw [guide_fork_eq j p, guide_edge_eq j' p' k] at h
          exfalso
          exact fixed_prefixes_disjoint 14 "c43-r1-guide-fork[" "c43-r1-edge[guide,"
            _ _ (by decide) (by decide) (by decide) h
      | fork =>
          have hc : (parityName p ++ "," ++ passName j) ++ "]" =
              (parityName p' ++ "," ++ passName j') ++ "]" := by
            apply cancelPrefix (pre := "c43-r1-guide-fork[")
            rw [guide_fork_eq j p, guide_fork_eq j' p'] at h
            exact h
          obtain ⟨hjp, _⟩ := guide_payload_injective j j' p p' "]" "]" hc
          cases hjp
          rfl

/-- Appending one fixed mode suffix does not identify two source labels. -/
theorem modeSpell_fixed_injective (mu : Mode) :
    Function.Injective (modeSpell mu) := by
  intro a b h
  cases mu with
  | false =>
      exact (String.append_left_inj "~D").mp
        (by simpa [modeSpell] using h)
  | true =>
      exact (String.append_left_inj "~T").mp
        (by simpa [modeSpell] using h)

/-- The final source suffix recovers the D/T mode. -/
theorem modeSpell_mode_of_eq {mu nu : Mode} {a b : String}
    (h : modeSpell mu a = modeSpell nu b) : mu = nu := by
  cases mu <;> cases nu
  · rfl
  · have hz := congrArg (fun s : String => s.toList.getLast?) h
    simp [modeSpell, String.toList_append, List.getLast?_append] at hz
  · have hz := congrArg (fun s : String => s.toList.getLast?) h
    simp [modeSpell, String.toList_append, List.getLast?_append] at hz
  · rfl

/-- The exact physical guide spelling recovers pass, mode, parity, and port. -/
theorem relabel_product_injective :
    Function.Injective (fun x : Params × GuidePort => relabel x.1 x.2) := by
  rintro ⟨⟨j, ⟨mu, p⟩⟩, g⟩ ⟨⟨j', ⟨mu', p'⟩⟩, g'⟩ h
  have hmu : mu = mu' := modeSpell_mode_of_eq h
  subst mu'
  have hbase : guidePortSpell j p g = guidePortSpell j' p' g' :=
    modeSpell_fixed_injective mu h
  have htag : ((j, p), g) = ((j', p'), g') :=
    guidePortSpell_product_injective hbase
  cases htag
  rfl

theorem relabel_injective (q : Params) : Function.Injective (relabel q) := by
  intro a b h
  have htag : (q, a) = (q, b) := relabel_product_injective h
  exact congrArg Prod.snd htag

/-- All 63 guide roles for three passes, two modes, and two parities, rendered
directly into the physical String alphabet. -/
def family : Family String :=
  baseFamily.product Params (fun q t => GlueLift.liftTile (relabel q) t)

/-- The physical String tile recovers both its semantic parameters and its
source guide position. -/
theorem family_gen_injective : Function.Injective family.gen := by
  rintro ⟨q, k⟩ ⟨q', k'⟩ h
  change GlueLift.liftTile (relabel q) (baseTile k) =
    GlueLift.liftTile (relabel q') (baseTile k') at h
  let d := toward (thisPoint k) (prevPoint k)
  have hk : baseTile k d = some (inputPort k) := by
    simp [d, baseTile]
  have hf := congrFun h d
  simp only [GlueLift.liftTile_apply, hk, Option.map_some] at hf
  cases hsrc : baseTile k' d with
  | none => simp [hsrc] at hf
  | some g' =>
      have hlabel : relabel q (inputPort k) = relabel q' g' := by
        simpa [hsrc] using hf
      have htag : (q, inputPort k) = (q', g') :=
        relabel_product_injective hlabel
      have hq : q = q' := congrArg Prod.fst htag
      subst q'
      have hbase : baseTile k = baseTile k' :=
        GlueLift.liftTile_injective (relabel q) (relabel_injective q) h
      have hkk : k = k' := baseTile_injective hbase
      subst k'
      rfl

theorem family_stock_card : family.stock.card = 756 := by
  rw [Family.stock, Finset.card_image_of_injective _ family_gen_injective]
  change Fintype.card (Params × Fin 63) = 756
  simp [Params]

theorem stock :
    family.stock = Finset.univ.biUnion fun q : Params =>
      baseFamily.stock.image (GlueLift.liftTile (relabel q)) := by
  exact Family.stock_product Params
    (fun q t => GlueLift.liftTile (relabel q) t) baseFamily

theorem relabel_eq_guideSpelling (q : Params) (g : GuidePort) :
    relabel q g = guideSpelling
      { pass := q.1, mode := q.2.1, parity := q.2.2,
        n0 := ⟨0, by decide⟩, seed := ⟨0, by decide⟩ } g := by
  rfl

end Guide

open Tile.Section4.U4.TdmStructuralStationShear
open Tile.Section4.U4.TdmStructuralForkFamily
open Tile.Section4.U4.TdmStructuralRouteShear

theorem forkFamily_gen_injective : Function.Injective forkFamily.gen := by
  rintro ⟨j, ⟨mu, p⟩⟩ ⟨j', ⟨mu', p'⟩⟩ h
  have hf := congrFun h incomingDir
  change forkTile j mu p incomingDir = forkTile j' mu' p' incomingDir at hf
  rw [forkTile_incoming, forkTile_incoming] at hf
  have hlabel : guideForkSpelling j mu p = guideForkSpelling j' mu' p' :=
    Option.some.inj hf
  have htag :
      ((⟨j, ⟨mu, p⟩⟩, GuidePort.fork) :
        Tile.Section4.U4.TdmStructuralGuideFamily.Params × GuidePort) =
      (⟨j', ⟨mu', p'⟩⟩, GuidePort.fork) :=
    Guide.relabel_product_injective (by
      simpa [Guide.relabel, guideForkSpelling] using hlabel)
  exact congrArg Prod.fst htag

theorem forkFamily_stock_card : forkFamily.stock.card = 12 := by
  rw [Family.stock, Finset.card_image_of_injective _ forkFamily_gen_injective]
  change Fintype.card Tile.Section4.U4.TdmStructuralForkFamily.Params = 12
  simp [Tile.Section4.U4.TdmStructuralForkFamily.Params]

/-- The complete finite physical-role image of a TDM component.  Family
union preserves duplicates only at the index level; `stock` is the exact
deduplicated physical tile set. -/
def componentFamily : Family String :=
  ((shearedStationFamily.union Guide.family).union forkFamily).union
    shearedRouteFamily

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Family.stock_union]

theorem station_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedStationFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem guide_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ Guide.family.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem fork_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ forkFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem route_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedRouteFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

#print axioms Guide.stock
#print axioms Guide.relabel_eq_guideSpelling
#print axioms Guide.guidePortSpell_product_injective
#print axioms Guide.modeSpell_fixed_injective
#print axioms Guide.modeSpell_mode_of_eq
#print axioms Guide.relabel_product_injective
#print axioms Guide.relabel_injective
#print axioms Guide.family_gen_injective
#print axioms Guide.family_stock_card
#print axioms forkFamily_gen_injective
#print axioms forkFamily_stock_card
#print axioms component_stock
#print axioms station_mem_component
#print axioms guide_mem_component
#print axioms fork_mem_component
#print axioms route_mem_component

end Tile.Section4.U4.TdmStructuralPassFamily
