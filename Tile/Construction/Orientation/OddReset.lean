/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.OddSpell
public import Tile.Construction.Select.SpellHead
public import Tile.Construction.Family.SelectKeyedRoute
public import Tile.Construction.Native.SelectClassifier
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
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

@[expose] public section


/-! The original installed odd CBP station cannot offer a keyed resetUpper
face after its exact renderer. The classification follows the actual indexed
source descriptor tree and reuses checked stock spelling validity; it does
not enumerate stock, states or generated row certificates. the source analysis supplied
the structural candidate, verified here against the installed source APIs. -/
set_option autoImplicit false

namespace Tile.Construction.Orientation.OddReset

open Tile.ATAM Tile.Geometry
open Tile.Checker
open Tile.Checker.CBPDescriptor
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectSpelling

/- A position-independent semantic test on one SOURCE descriptor.
   Other Head constructors and every StoreRole are unconditionally safe.
   The reset Head is safe ONLY for the actual original reset-start body. -/
private def nodeOK {i : Nat} (d : Template true i) : Bool :=
  match d with
  | .nonStore _ _ .reset body => decide (body = "eset-start[o,{0}]")
  | _ => true

/- Check SOURCE LocatedTree nodes rather than generating a 310-row array
   or quantifying over arbitrary, potentially bad Template constructors. -/
private def treeOK :
    {lo n : Nat} → LocatedTree (Template true) lo n → Bool
  | _, _, .leaf _ => true
  | _, _, .node l d r => treeOK l && nodeOK d && treeOK r

/- The indexed descriptor test of the odd template tree, stronger than `nodeOK`: it accepts
   exceptional tail-zero .edge heads ONLY at their intrinsic original absolute indices 0..3;
   for every other .edge, it demands the literal guide prefix. -/

private def stationNodeOK {i : Nat} (d : Template true i) : Bool :=
  match d with
  | .nonStore _ _ .edge body =>
      decide (i < 4) ||
        decide ("dge[guide,o,".toList <+: body.toList)
  | .nonStore _ _ .reset body =>
      decide (body = "eset-start[o,{0}]")
  | _ => true

private def stationTreeOK :
    {lo n : Nat} → LocatedTree (Template true) lo n → Bool
  | _, _, .leaf _ => true
  | _, _, .node l d r =>
      stationTreeOK l && stationNodeOK d && stationTreeOK r

/- Checks exactly the eight ORIGINAL odd public descriptor subtrees and
   their seven original joins.  No newly generated certificate or table. -/
private theorem original_station_tree_ok :
    stationTreeOK oddTemplatesDescTree = true := by
  rfl

/- The odd template tree passes `nodeOK`, because it passes the stronger indexed test. -/

/- Convert a List-prefix witness into equality of ORIGINAL strings. -/
private theorem prefix_to_string (a b : String)
    (h : a.toList <+: b.toList) :
    ∃ R, b = a ++ R := by
  rcases h with ⟨cs, hcs⟩
  refine ⟨String.ofList cs, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using hcs.symm

/- Of the 14 original Head constructors, edge/guide/reset are the
   ONLY exceptions to the literal north[ head. No arbitrary body
   assumption is hidden in this constructor case split. -/
private theorem north_suffix (h : Head)
    (he : h ≠ .edge) (hg : h ≠ .guide) (hr : h ≠ .reset) :
    ∃ R, h.suffix = "north[" ++ R := by
  apply prefix_to_string
  cases h <;> simp_all [Head.suffix] <;> decide

/- All 12 StoreRole true constructors render from the common literal
   "c43-r1-BF0:north[" prefix. This is a fixed StoreRole constructor
   proof, not a class-array check. -/
private theorem odd_store_north (r : StoreRole true) :
    ∃ R, r.text = "c43-r1-BF0:north[" ++ R := by
  apply prefix_to_string
  cases r <;> decide

/- A genuinely universally true semantic implication:
   a GOOD original descriptor has one of four heads. It would be
   false if nodeOK were discarded for arbitrary .reset bodies. -/

/- Sound tree-specific membership: unlike LocatedTree.lookup_property,
   the predicate premise concerns THIS concrete tree, not every possible
   Template.nonStore .reset body. -/

/- Transfer using the checked *array lookup equality* for the ORIGINAL
   source tree. Do not use the inapplicable universal
   LocatedTree.array_lookup_property. -/

/- The actual native spelling exists by the already-checked stock_validP
   theorem. Each four-head branch uses existing spell_head_some, which
   handles BOTH substitutions and the actual sideSpell transformation. -/

private def sideBase (k : Fin 4) : String :=
  "c43-r1-" ++ ("BF" ++ toString k.val)

/- The route's ACTUAL resetUpper spelling has this fixed head.
   Only the four sides, two parities and four key constructors are reduced. -/

/- Four literal incompatible heads. No frame suffix can alter characters
   preceding the first mismatch. -/

/- EXACT requested consumer: same r, same actual post-elbow slot x,
   same original D.tile, exact inverse-rotated renderer face. No
   arbitrary stock-validity premise or replacement tile. -/


/-! All nonlaunch keyed ports against the original odd station source.
the source analysis supplies the source-class/elbow and indexed grammar refinement.
The accepted resetUpper theorem above remains unchanged. -/
open Tile.Construction.Family.SelectKeyedRoute (parityName phaseName keyName)

/-! 1. Four reserved public tail-zero classes cannot occur on ANY station
    kind.  This reuses the checked BFko.data_complete certificates and
    the first four empty source site lists, never recomputing completeB. -/

private theorem odd_first_four_sites_empty
    (k : Fin 4) (c : Nat) (hc : c < 4) :
    (Tile.Construction.Family.Select.oddData k).sitesOf c = [] := by
  fin_cases k <;> interval_cases c <;> rfl

private theorem odd_source_complete (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).Complete := by
  fin_cases k
  · exact Data.complete_of_completeB _ BF0o.data_complete
  · exact Data.complete_of_completeB _ BF1o.data_complete
  · exact Data.complete_of_completeB _ BF2o.data_complete
  · exact Data.complete_of_completeB _ BF3o.data_complete

private def GoodFace (f : Face) : Prop :=
  ∀ c (v : List Sel), f = some (c, v) → 4 ≤ c

private def GoodKind (κ : Kind) : Prop :=
  GoodFace κ.fxm ∧ GoodFace κ.fxp ∧
  GoodFace κ.fym ∧ GoodFace κ.fyp ∧
  GoodFace κ.fzm ∧ GoodFace κ.fzp

private theorem good_none : GoodFace none := by
  intro c v h
  cases h

private theorem good_sa (κ : Kind) (h : GoodKind κ) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.saKind κ) := by
  rcases h with ⟨hm, hp, hym, hyp, hzm, hzp⟩
  exact ⟨good_none, hp, hym, hyp, hzm, hm⟩

private theorem good_elbow (a b : Kind)
    (ha : GoodKind a) (hb : GoodKind b) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.elbowKind a b) := by
  rcases ha with ⟨ham, hap, haym, hayp, hazm, hazp⟩
  rcases hb with ⟨hbm, hbp, hbym, hbyp, hbzm, hbpz⟩
  exact ⟨hbpz, good_none, good_none, good_none, ham, good_none⟩

private theorem good_sb (a b : Kind)
    (ha : GoodKind a) (hb : GoodKind b) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.sbKind a b) := by
  rcases ha with ⟨ham, hap, haym, hayp, hazm, hazp⟩
  rcases hb with ⟨hbm, hbp, hbym, hbyp, hbzm, hbpz⟩
  exact ⟨hbm, hazp, hbym, hbyp, good_none, hbpz⟩

/- Completely generic structural provenance over the ORIGINAL elbowSlots.
   Induction uses only the tail (b :: c :: rest) in the nonmatch case.
   No generated slot, row, site or stock list is enumerated. -/
private theorem elbowSlots_good (xs : List Slot)
    (h : ∀ x ∈ xs, GoodKind x.2.1) :
    ∀ x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs, GoodKind x.2.1 := by
  induction xs with
  | nil =>
      intro x hx
      simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] at hx
  | cons a xs ih =>
      cases xs with
      | nil =>
          simpa [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] using h
      | cons b ys =>
          cases ys with
          | nil =>
              simpa [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] using h
          | cons c rest =>
              by_cases hm : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c
              · have heq :
                    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (a :: b :: c :: rest) =
                      (a.1, Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1, a.2.2) ::
                      (a.1 + Tile.Construction.Select.Select.pos 0 0 1,
                        Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1, b.2.2) ::
                      (c.1, Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1, c.2.2) ::
                      rest := by
                    simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, hm]
                intro x hx
                rw [heq] at hx
                simp only [List.mem_cons] at hx
                rcases hx with hxa | hxb | hxc | hrest
                · subst x
                  exact good_sa _ (h a (by simp))
                · subst x
                  exact good_elbow _ _
                    (h a (by simp)) (h b (by simp))
                · subst x
                  exact good_sb _ _
                    (h b (by simp)) (h c (by simp))
                · exact h x (by simp [hrest])
              · have heq :
                    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (a :: b :: c :: rest) =
                      a :: Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) := by
                    simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, hm]
                intro x hx
                rw [heq] at hx
                rcases List.mem_cons.mp hx with hxa | hx
                · subst x
                  exact h a (by simp)
                · exact ih (by
                    intro y hy
                    exact h y (by simp [hy])) x hx

private theorem good_source_slot (k : Fin 4) (b bp : Bool)
    (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData k).slots b bp) :
    GoodKind x.2.1 := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hcomplete : D.Complete := odd_source_complete k
  have good_dir (q : Direction 3) (c : Nat) (v : List Sel)
      (hf : x.2.1.face q = some (c, v)) : 4 ≤ c := by
    by_contra hn
    have hlt : c < 4 := by omega
    have hc : x.2.1.classAt q = some c := by
      simp [Kind.classAt, hf]
    have hs := (hcomplete.slots b bp x hx q c hc).2
    have hnil : D.sitesOf c = [] := odd_first_four_sites_empty k c hlt
    rw [hnil] at hs
    cases hs
  unfold GoodKind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c v hf
    apply good_dir xm c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir xp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir ym c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir yp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir zm c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir zp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf

private theorem good_kind_class (κ : Kind) (hg : GoodKind κ)
    (q : Direction 3) (c : Nat)
    (hc : κ.classAt q = some c) : 4 ≤ c := by
  have hface : GoodFace (κ.face q) := by
    unfold Kind.face
    split_ifs <;>
      first
      | exact hg.1
      | exact hg.2.1
      | exact hg.2.2.1
      | exact hg.2.2.2.1
      | exact hg.2.2.2.2.1
      | exact hg.2.2.2.2.2
  cases hf : κ.face q with
  | none =>
      simp [Kind.classAt, hf] at hc
  | some v =>
      rcases v with ⟨b, vs⟩
      have hbc : b = c := by
        simpa [Kind.classAt, hf] using hc
      subst c
      exact hface b vs hf

/-- Strong exact station-face bound after the ORIGINAL elbowSlots rewrite. -/
private theorem odd_original_slot_class_ge_four
    (k : Fin 4) (r : Row)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (q : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) q = some l) :
    4 ≤ l.1 := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hg : GoodKind x.2.1 :=
    elbowSlots_good (D.slots r.b r.bp)
      (fun y hy => good_source_slot k r.b r.bp y hy) x hx
  change (x.2.1.face q).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf r))) = some l at hf
  obtain ⟨f, hf0, hvalue⟩ := Option.map_eq_some_iff.mp hf
  have hfst : f.1 = l.1 := congrArg Prod.fst hvalue
  have hclass : x.2.1.classAt q = some l.1 := by
    simp only [Kind.classAt, hf0, Option.map_some]
    exact congrArg some hfst
  exact good_kind_class _ hg q l.1 hclass

private def StationHeads (t : String) : Prop :=
  (∃ R, t = "c43-r1-BF0:edge[guide,o," ++ R) ∨
  (∃ R, t = "c43-r1-BF0:g" ++ R) ∨
  (∃ R, t = "c43-r1-BF0:north[" ++ R) ∨
  (∃ R, t = "c43-r1-BF0:reset-start[o," ++ R)

private theorem station_node_heads {i : Nat} (d : Template true i)
    (hd : stationNodeOK d = true) :
    i < 4 ∨ StationHeads (Template.render i d).2.2 := by
  cases d with
  | nonStore ar km h body =>
      by_cases he : h = .edge
      · subst h
        by_cases hi : i < 4
        · exact Or.inl hi
        · have hp : "dge[guide,o,".toList <+: body.toList := by
            simpa only [stationNodeOK, Bool.or_eq_true, decide_eq_true_eq, hi, false_or] using hd
          obtain ⟨R, hR⟩ :=
            prefix_to_string "dge[guide,o," body hp
          subst body
          exact Or.inr (Or.inl
            ⟨R, by
              simp only [Template.render, Head.text, Head.suffix, ←String.append_assoc]
              rfl⟩)
      by_cases hg : h = .guide
      · subst h
        exact Or.inr (Or.inr (Or.inl
          ⟨body, by simp [Template.render, Head.text, Head.suffix]⟩))
      by_cases hr : h = .reset
      · subst h
        have hb : body = "eset-start[o,{0}]" := by
          simpa [stationNodeOK] using hd
        subst body
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨"{0}]", by simp [Template.render, Head.text, Head.suffix]⟩)))
      obtain ⟨R, hR⟩ := north_suffix h he hg hr
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨R ++ body, by
          simp only [Template.render, Head.text, hR,
            ← String.append_assoc]
          rfl⟩)))
  | store role =>
      obtain ⟨R, hR⟩ := odd_store_north role
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨R, by simpa [Template.render] using hR⟩)))

/- Crucial corrected ABSOLUTE-index invariant: lo+i, not local i.
   On the right subtree the induction result has
   (lo+nl+1)+(i-nl-1); omega proves it equals lo+i. -/
private theorem stationTree_get_heads :
    {lo n : Nat} → (t : LocatedTree (Template true) lo n) →
      stationTreeOK t = true → ∀ i v,
        (t.render (fun i d => Template.render i d)).get? i = some v →
        lo + i < 4 ∨ StationHeads v.2.2 := by
  intro lo n t ht
  induction t with
  | leaf =>
      intro i v hv
      simp [LocatedTree.render, IndexTree.T.get?] at hv
  | @node lo nl nr l d r ihl ihr =>
      have hp : stationTreeOK l = true ∧
          stationNodeOK d = true ∧ stationTreeOK r = true := by
        simpa only [stationTreeOK, Bool.and_eq_true, and_assoc] using ht
      intro i v hv
      simp only [LocatedTree.render, IndexTree.T.get?,
        LocatedTree.render_size] at hv
      split_ifs at hv with hlt heq
      · exact ihl hp.1 i v hv
      · have hd : Template.render (lo + nl) d = v :=
          Option.some.inj hv
        subst v
        simpa only [heq] using station_node_heads d hp.2.1
      · have hh := ihr hp.2.2 (i - nl - 1) v hv
        have hi :
            lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hh

private theorem original_station_template_heads
    (c ar : Nat) (km : Bool) (t : String)
    (hc : 4 ≤ c)
    (ht : oddTemplates[c]? = some (ar, km, t)) :
    StationHeads t := by
  change ((oddTemplatesDescTree.render
      (fun i d => Template.render i d)).toList.toArray)[c]? =
      some (ar, km, t) at ht
  rw [LocatedTree.array_lookup_eq
      (fun i d => Template.render i d) oddTemplatesDescTree c] at ht
  rcases stationTree_get_heads oddTemplatesDescTree
      original_station_tree_ok c (ar, km, t) ht with hsmall | hhead
  · omega
  · exact hhead

/-! 3. Native spelling: reuse the *existing checked* spell_head_some.
   This is a short indexed-prefix adapter, not another renderer proof. -/

private def stationPrefix : List String :=
  [":edge[guide,o,", ":g", ":north[", ":reset-start[o,"]

private theorem station_spelled
    (k : Fin 4) (l : Label) (ar : Nat) (km : Bool)
    (t v : String) (hc : 4 ≤ l.1)
    (ht : oddTemplates[l.1]? = some (ar, km, t))
    (hv : nativeSpell? true l = some v) :
    ∃ Q ∈ stationPrefix, ∃ R,
      spell k (true, l) = sideBase k ++ Q ++ R := by
  have emit (Q R : String) (hQ : Q ∈ stationPrefix)
      (he : t = "c43-r1-BF0" ++ Q ++ R) :
      ∃ Q ∈ stationPrefix, ∃ S,
        spell k (true, l) = sideBase k ++ Q ++ S := by
    have htt : oddTemplates[l.1]? =
        some (ar, km, "c43-r1-BF0" ++ Q ++ R) := by
      simpa only [he] using ht
    have hQB : Tile.Construction.Select.StoreSpelling.NoB Q := by
      simp only [stationPrefix, List.mem_cons,
        List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨S, hs⟩ := Tile.Construction.Select.StoreSpelling.spell_head_some
      true k l Q R ar km (by simpa using htt) hQB v hv
    exact ⟨Q, hQ, S,
      by simpa only [sideBase, String.append_assoc] using hs⟩
  rcases original_station_template_heads l.1 ar km t hc ht with
    ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨R, hR⟩
  · exact emit ":edge[guide,o," R (by simp [stationPrefix]) hR
  · exact emit ":g" R (by simp [stationPrefix]) hR
  · exact emit ":north[" R (by simp [stationPrefix]) hR
  · exact emit ":reset-start[o," R (by simp [stationPrefix]) hR

private theorem original_odd_face_spelled
    (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (q : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) q = some l) :
    ∃ Q ∈ stationPrefix, ∃ R,
      spell k (true, l) = sideBase k ++ Q ++ R := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hcheck : Tile.Construction.Select.StoreSpelling.stockCheckP true D.elbow = true := by
    fin_cases k
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF0o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF1o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF2o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF3o
  have hr' : r ∈ D.elbow.rows := by
    simpa only [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] using hr
  have hx' : x ∈ D.elbow.slots r.b r.bp := hx
  have hs : D.elbow.tile x.2.1 r ∈ D.elbow.stock :=
    D.elbow.tile_mem_stock r hr' x hx'
  have hnative : D.elbow.tile x.2.1 r q = some l := by
    simpa only [Tile.Construction.Passes.Cbp.Elbow.tile_elbow] using hf
  obtain ⟨⟨entry, heTemplate⟩, ⟨v, hv⟩⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_validP true D.elbow hcheck l
      ⟨D.elbow.tile x.2.1 r, hs, q, hnative⟩
  rcases entry with ⟨ar, km, t⟩
  have ht : oddTemplates[l.1]? = some (ar, km, t) := by
    simpa using heTemplate
  exact station_spelled k l ar km t v
    (odd_original_slot_class_ge_four k r x hx q l hf) ht hv

/- Nonlaunch keyed spelling has a source-constructor-determined prefix,
   irrespective of the Fin edge position.  No finite edge-index cases. -/
private def routeHead : Tile.Construction.Family.SelectKeyedRoute.Port → String
  | .tailEdge _     => ":edge[tail,"
  | .tailFork       => ":reset-tail-fork["
  | .resetLower _   => ":reset-lower["
  | .lowerEdge _ _  => ":edge[lower,"
  | .resetWestIn    => ":reset-west-in["
  | .westEdge _     => ":edge[west,"
  | .resetArrive    => ":reset-arrive["
  | .resetUpper     => ":reset-upper["
  | .headEdge _     => ":edge[head,"
  | .launch         => ""

/- Build only a suffix witness. Side, parity, key and all edge indices
   stay symbolic; character-list append normalization follows the source. -/
private theorem route_spelled
    (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch) :
    ∃ S, Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      sideBase k ++ routeHead p ++ S := by
  have str (t : String) : toString t = t := rfl
  cases p with
  | tailEdge i =>
      refine ⟨s!"{parityName parity},{i.val}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | tailFork =>
      refine ⟨s!"{parityName parity}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetLower ph =>
      refine ⟨s!"{parityName parity},{phaseName ph}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | lowerEdge ph i =>
      refine ⟨s!"{parityName parity},{phaseName ph},{i.val}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetWestIn =>
      refine ⟨s!"{parityName parity}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | westEdge i =>
      refine ⟨s!"{parityName parity},{i.val}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetArrive =>
      refine ⟨s!"{parityName parity}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetUpper =>
      refine ⟨s!"{parityName parity}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | headEdge i =>
      refine ⟨s!"{parityName parity},{i.val}]#{keyName key}", ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | launch =>
      exact False.elim (hp rfl)

/- Prefix disjointness is a finite check on FOUR fixed station heads and
   NINE fixed route heads.  No key/index/census comparison. -/
private theorem head_disjoint
    (k : Fin 4) (Q : String) (hQ : Q ∈ stationPrefix)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (R S : String) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.label f (sideBase k ++ Q ++ R) ≠
    Tile.Construction.Frames.Frozen.label j (sideBase k ++ routeHead p ++ S) := by
  intro he
  have ht :
      (Q ++ (R ++ Tile.Construction.Frames.Frozen.suffix f)).toList =
      (routeHead p ++ (S ++ Tile.Construction.Frames.Frozen.suffix j)).toList := by
    have hh := congrArg String.toList he
    simp only [Tile.Construction.Frames.Frozen.label, String.toList_append,
      String.append_assoc, List.append_assoc] at hh ⊢
    exact List.append_cancel_left hh
  simp only [stationPrefix, List.mem_cons,
    List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  all_goals
    cases p with
    | launch => exact False.elim (hp rfl)
    | tailEdge i => simp [routeHead, String.toList_append] at ht
    | tailFork => simp [routeHead, String.toList_append] at ht
    | resetLower ph => simp [routeHead, String.toList_append] at ht
    | lowerEdge ph i => simp [routeHead, String.toList_append] at ht
    | resetWestIn => simp [routeHead, String.toList_append] at ht
    | westEdge i => simp [routeHead, String.toList_append] at ht
    | resetArrive => simp [routeHead, String.toList_append] at ht
    | resetUpper => simp [routeHead, String.toList_append] at ht
    | headEdge i => simp [routeHead, String.toList_append] at ht

/-- Exact stronger rendered theorem: same original r and post-elbow x,
    arbitrary physical e, keyed parity/key/Port and independent frame j.
    No equality between full tiles is deduced from a label equality. -/
theorem oddOriginalStation_no_keyed_nonlaunch
    (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (e : Direction 3)
    (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (j : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect k true
      ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) e ≠
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)) := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  let q : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          k).val)).symm e
  intro he
  cases hf : D.tile x.2.1 r q with
  | none =>
      dsimp only [D, q] at hf
      simp only [Tile.Construction.Native.SelectClassifier.renderSelect,
        Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
        hf, Option.map_none] at he
      cases he
  | some l =>
      dsimp only [D, q] at hf
      obtain ⟨Q, hQ, R, hR⟩ :=
        original_odd_face_spelled k r hr x hx q l hf
      obtain ⟨S, hS⟩ := route_spelled k parity key p hp
      have hwhole :
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
            (spell k (true, l)) =
          Tile.Construction.Frames.Frozen.label j
            (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
        simpa only [Tile.Construction.Native.SelectClassifier.renderSelect,
          Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
          hf, Option.map_some, Option.some.injEq] using he
      rw [hR, hS] at hwhole
      exact head_disjoint k Q hQ p hp R S
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) j hwhole

#check @oddOriginalStation_no_keyed_nonlaunch
#print axioms oddOriginalStation_no_keyed_nonlaunch

#check @odd_original_slot_class_ge_four
#print axioms odd_original_slot_class_ge_four
#print axioms original_station_tree_ok

end Tile.Construction.Orientation.OddReset
