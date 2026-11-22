/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.CdInstalledRepair
public import Tile.Construction.Seed.ForeignLabelCensus
public import Tile.Construction.Return.RetResidue
public import Tile.Construction.Return.LabelShape
import all Tile.Construction.Labels.StringReplaceCertificate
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
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Family.OriginEProbeData
import all Init.Data.Repr

@[expose] public section


/-!
# the source analysis (1/7): the RET label dictionary, structurally

The native RET spelling of side `s` in frozen frame `2` renames a source label
`g : Fin 290` to `spellL s g = Tile.Construction.Frames.Frozen.label 2 (sideName s (repairName g))`
(`Tile.Construction.Return.RetNativeJ.fN_face`).  Everything the G2 table facts need about this map
is collected here from the `.replace`-free closed form of `stripDriver`
(`Tile.Construction.Seed.RootedNative.stripDriver_structural`, one bounded check per index):

* `stripped k` is that closed form; `stripped_injective` follows from the
  grammar: a source label is determined by its spelling and its index by its body
  (`Tile.Construction.Return.LabelShape.stripDriver_labelName_injective`);
* `sideName_repairName`: the side rename rewrites exactly the trailing `#side0`
  (the stripped labels carry no `#`, `stripped_no_hash`), so
  `spellL s k = stripped k ++ tag s ++ "@F2"` (`spellL_eq`) and `spellL s` is
  injective (`spellL_injective`);
* `stripped_ret`: every stripped label other than the three specials (`0` the
  PRB climb, `1` the centre, `289` the seed link) is a wire label and lies in the
  RET namespace `c43-r1-ret[` (`RetNs`, `Tile.Construction.Return.LabelShape.stripDriver_wire`), so
  `spellL s k` does (`spellL_retNs`).

No fact here evaluates the 290 labels; the per-constructor proofs are in
`Tile.Construction.Return.LabelShape`.

The two `String.replace` certificates (`replace_exact`, `replace_side0`) are the
ones of `Tile.Construction.Return.CdInstalledRepair`, which keeps them private.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated (Label)
open Tile.Construction.Return.RoleData (labelName)
open Tile.Construction.Return.SourceDecomposition (stripDriver sourceName repairName)
open Tile.Construction.Return.RetNativeJ (sideName)

/-! ## 1. Injectivity of a finite map from a repeat-free image -/

/-- A map on `Fin n` whose image list has no repeat is injective. -/
theorem injective_of_nodup_map {n : ℕ} {α : Type} (f : Fin n → α)
    (h : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  intro i j hij
  have hlen : ((List.finRange n).map f).length = n := by simp
  have hi : i.val < ((List.finRange n).map f).length := by rw [hlen]; exact i.isLt
  have hj : j.val < ((List.finRange n).map f).length := by rw [hlen]; exact j.isLt
  have hfi : ((List.finRange n).map f)[i.val]'hi = f i := by simp
  have hfj : ((List.finRange n).map f)[j.val]'hj = f j := by simp
  have key : ((List.finRange n).map f)[i.val]'hi = ((List.finRange n).map f)[j.val]'hj := by
    rw [hfi, hfj, hij]
  exact Fin.ext ((List.getElem_inj h).mp key)

/-! ## 2. The stripped label dictionary -/

/-- `stripDriver (labelName k)` in closed, `.replace`-free form
(`Tile.Construction.Seed.RootedNative.stripDriver_structural`). -/
def stripped (k : Label) : String :=
  if k.val = 0 then "c43-r1-win-climb[in]"
  else "c43-r1-" ++ String.ofList ((labelName k).toList.drop 11)

theorem stripDriver_eq_stripped (k : Label) : stripDriver (sourceName k) = stripped k :=
  Tile.Construction.Seed.RootedNative.stripDriver_structural k

theorem stripped_injective : Function.Injective stripped := by
  intro a b hab
  rw [← stripDriver_eq_stripped, ← stripDriver_eq_stripped] at hab
  exact Tile.Construction.Return.LabelShape.stripDriver_labelName_injective hab

/-- No stripped label contains `'#'`. -/
theorem stripped_no_hash : ∀ k : Label, '#' ∉ (stripped k).toList := by
  intro k
  rw [← stripDriver_eq_stripped]
  exact Tile.Construction.Return.LabelShape.stripDriver_noHashChar k

theorem stripped_zero : stripped 0 = "c43-r1-win-climb[in]" := by
  simp [stripped]

/-- The RET namespace head: a label beginning with `c43-r1-ret[`. -/
def RetNs (ℓ : String) : Prop := ("c43-r1-ret[" : String).toList <+: ℓ.toList

instance (ℓ : String) : Decidable (RetNs ℓ) := by unfold RetNs; infer_instance

theorem RetNs.append {ℓ : String} (h : RetNs ℓ) (x : String) : RetNs (ℓ ++ x) := by
  unfold RetNs at *
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- Every stripped label other than the PRB climb (`0`), the centre (`1`) and the seed
link (`289`) begins with `c43-r1-ret[`. -/
theorem stripped_ret : ∀ k : Label, k.val ≠ 0 → k.val ≠ 1 → k.val ≠ 289 → RetNs (stripped k) := by
  intro k n0 n1 n289
  have hk := k.isLt
  rw [← stripDriver_eq_stripped]
  show RetNs (stripDriver (labelName k))
  rw [Tile.Construction.Return.LabelShape.stripDriver_wire k (by omega) (by omega)]
  exact RetNs.append (by decide +kernel) _

/-! ## 3. The side rename, exactly -/

/-- The side tag `#side<s>`. -/
def tag (s : Fin 4) : String := "#side" ++ toString s.val

theorem repairName_eq (k : Label) : repairName k = stripped k ++ "#side0" := by
  show stripDriver (sourceName k) ++ "#side0" = _
  rw [stripDriver_eq_stripped]

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Construction.Labels.StringReplaceCertificate

private theorem replace_exact (pat replacement : String) (hp : pat ≠ "") :
    pat.replace pat replacement = replacement := by
  have hv : IsValidSearchFrom pat pat.toSlice.startPos
      [.matched pat.toSlice.startPos pat.toSlice.endPos] := by
    apply IsValidSearchFrom.matched
    · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", "",
        by simpa using pat.toSlice.splits_startPos,
        by simpa using pat.toSlice.splits_endPos⟩
    · exact .endPos
  rw [replace_of_certificate pat pat replacement hp _ hv]
  simp [output, chunk]



/-- The exact terminal replacement needed by zeroName.
No byte-side condition is used: hx is the small syntactic condition
that the prefix contains no '#'. -/
private theorem replace_side0 (x replacement : String)
    (hx : '#' ∉ x.toList) :
    (x ++ "#side0").replace "#side0" replacement =
      x ++ replacement := by
  by_cases hx0 : x = ""
  · subst x
    simpa using replace_exact "#side0" replacement (by decide)
  · have heq : (x ++ "#side0").toSlice.copy =
        x ++ "#side0" := by
      simp
    let p : (x ++ "#side0").toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hpsplit : p.Splits x "#side0" := by
      dsimp [p]
      exact Slice.Pos.splits_ofEqAppend heq
    have hpre : (x ++ "#side0").toSlice.startPos < p := by
      have hstart := (x ++ "#side0").toSlice.splits_startPos
      apply (hstart.lt_iff_exists_eq_append hpsplit).2
      exact ⟨x, hx0, by simp, heq⟩
    have hmatch :
        IsLongestMatchAt "#side0" p
          (x ++ "#side0").toSlice.endPos := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨x, "",
        by simpa using hpsplit,
        by simpa [heq] using (x ++ "#side0").toSlice.splits_endPos⟩
    have hno :
        ∀ q : (x ++ "#side0").toSlice.Pos,
          (x ++ "#side0").toSlice.startPos ≤ q → q < p →
          ¬ MatchesAt "#side0" q := by
      intro q _ hqp hm
      obtain ⟨pre, post, hqsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, hmiddle, hxpre, hsuf⟩ :=
        (hqsplit.lt_iff_exists_eq_append hpsplit).mp hqp
      have hmiddleList : middle.toList ≠ [] := by
        intro hnil
        apply hmiddle
        apply String.toList_injective
        simpa using hnil
      cases hml : middle.toList with
      | nil =>
          exact (hmiddleList hml).elim
      | cons d ds =>
          have hh :=
            congrArg List.head? (congrArg String.toList hsuf)
          have hhead : ('#' : Char) = d := by
            simpa [String.toList_append, hml] using hh
          apply hx
          rw [hxpre, String.toList_append, List.mem_append]
          right
          rw [hml, ← hhead]
          simp
    have hv : IsValidSearchFrom "#side0"
        (x ++ "#side0").toSlice.startPos
        [.rejected (x ++ "#side0").toSlice.startPos p,
          .matched p (x ++ "#side0").toSlice.endPos] := by
      apply IsValidSearchFrom.mismatched hpre
      · intro q hlo hhi
        exact hno q hlo hhi
      · apply IsValidSearchFrom.matched
        · exact hmatch
        · exact .endPos
    have hprefix :
        ((x ++ "#side0").toSlice.slice!
          (x ++ "#side0").toSlice.startPos p).copy = x := by
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
        String.Slice.slice_startPos]
      exact hpsplit.copy_sliceTo_eq
    rw [replace_of_certificate
      (x ++ "#side0") "#side0" replacement (by decide) _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hprefix]



end TextCertificates

/-- **The side rename rewrites exactly the trailing `#side0`.** -/
theorem sideName_repairName (s : Fin 4) (k : Label) :
    sideName s (repairName k) = stripped k ++ tag s := by
  by_cases hs : s = 0
  · subst hs
    have ht : tag 0 = "#side0" := by decide
    rw [ht]
    simp only [sideName, if_true, repairName_eq]
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel, repairName_eq]
    exact replace_side0 (stripped k) _ (stripped_no_hash k)

/-! ## 4. The native spelling of a label -/

/-- The native RET label spelling of side `s`, frame `2`: the label map of
`Tile.Construction.Return.RetNativeJ.fN 2 s` (`fN_face`). -/
def spellL (s : Fin 4) (k : Label) : String :=
  Tile.Construction.Frames.Frozen.label 2 (sideName s (repairName k))

theorem suffix_two : Tile.Construction.Frames.Frozen.suffix 2 = "@F2" := by decide

theorem spellL_eq (s : Fin 4) (k : Label) :
    spellL s k = (stripped k ++ tag s) ++ "@F2" := by
  unfold spellL Tile.Construction.Frames.Frozen.label
  rw [sideName_repairName, suffix_two]

theorem spellL_injective (s : Fin 4) : Function.Injective (spellL s) := by
  intro a b h
  rw [spellL_eq, spellL_eq] at h
  exact stripped_injective ((String.append_left_inj _).mp ((String.append_left_inj _).mp h))

/-- `fN 2 s` renames faces by `spellL s` (restatement of
`Tile.Construction.Return.RetNativeJ.fN_face`). -/
theorem fN_face (s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile)
    (e : Direction 3) :
    Tile.Construction.Return.RetNativeJ.fN 2 s t (Tile.Construction.Return.RetNativeJ.rotD 2 s e) =
        (t e).map (spellL s) :=
  Tile.Construction.Return.RetNativeJ.fN_face 2 s t e

end Tile.Construction.Return.RetLabels

#print axioms Tile.Construction.Return.RetLabels.stripped_injective
#print axioms Tile.Construction.Return.RetLabels.spellL_eq
#print axioms Tile.Construction.Return.RetLabels.spellL_injective
