/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CdInstalledRepair
public import Tile.Section4.Round3.R5ForeignLabelCensus
public import Tile.Section4.Round3.R5RetResidue
public import Tile.Section4.U4.ReturnLabelShape
import all Tile.Section4.U4.StringReplaceCertificate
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Init.Data.Repr

@[expose] public section


/-!
# the source analysis (1/7): the RET label dictionary, structurally

The native RET spelling of side `s` in frozen frame `2` renames a source label
`g : Fin 290` to `spellL s g = FrozenFrames.label 2 (sideName s (repairName g))`
(`R5RetNativeJ.fN_face`).  Everything the G2 table facts need about this map is
collected here from the `.replace`-free closed form of `stripDriver`
(`R5SeedRootedNative.stripDriver_structural`, one bounded check per index):

* `stripped k` is that closed form; `stripped_injective` follows from the
  grammar: a source label is determined by its spelling and its index by its body
  (`ReturnLabelShape.stripDriver_labelName_injective`);
* `sideName_repairName`: the side rename rewrites exactly the trailing `#side0`
  (the stripped labels carry no `#`, `stripped_no_hash`), so
  `spellL s k = stripped k ++ tag s ++ "@F2"` (`spellL_eq`) and `spellL s` is
  injective (`spellL_injective`);
* `stripped_ret`: every stripped label other than the three specials (`0` the
  PRB climb, `1` the centre, `289` the seed link) is a wire label and lies in the
  RET namespace `c43-r1-ret[` (`RetNs`, `ReturnLabelShape.stripDriver_wire`), so
  `spellL s k` does (`spellL_retNs`).

No fact here evaluates the 290 labels; the per-constructor proofs are in
`Tile.Section4.U4.ReturnLabelShape`.

The two `String.replace` certificates (`replace_exact`, `replace_side0`) are the
ones of `R5CdInstalledRepair`, which keeps them private.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverReturnGenerated (Label)
open Tile.Section4.U4.ReturnRoleData (labelName)
open Tile.Section4.U4.ReturnStructural (stripDriver sourceName repairName)
open Tile.Section4.Round3.R5RetNativeJ (sideName)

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
(`R5SeedRootedNative.stripDriver_structural`). -/
def stripped (k : Label) : String :=
  if k.val = 0 then "c43-r1-win-climb[in]"
  else "c43-r1-" ++ String.ofList ((labelName k).toList.drop 11)

theorem stripDriver_eq_stripped (k : Label) : stripDriver (sourceName k) = stripped k :=
  R5SeedRootedNative.stripDriver_structural k

theorem stripped_injective : Function.Injective stripped := by
  intro a b hab
  rw [← stripDriver_eq_stripped, ← stripDriver_eq_stripped] at hab
  exact ReturnLabelShape.stripDriver_labelName_injective hab

/-- No stripped label contains `'#'`. -/
theorem stripped_no_hash : ∀ k : Label, '#' ∉ (stripped k).toList := by
  intro k
  rw [← stripDriver_eq_stripped]
  exact ReturnLabelShape.stripDriver_noHashChar k

theorem stripped_zero : stripped 0 = "c43-r1-win-climb[in]" := by
  simp [stripped]

theorem stripped_one : stripped 1 = "c43-r1-R5-centre-port[]" := by
  decide +kernel

theorem stripped_seed : stripped 289 = "c43-r1-seed-link" := by
  decide +kernel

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
  rw [ReturnLabelShape.stripDriver_wire k (by omega) (by omega)]
  exact RetNs.append (by decide +kernel) _

/-! ## 3. The side rename, exactly -/

/-- The side tag `#side<s>`. -/
def tag (s : Fin 4) : String := "#side" ++ toString s.val

theorem repairName_eq (k : Label) : repairName k = stripped k ++ "#side0" := by
  show stripDriver (sourceName k) ++ "#side0" = _
  rw [stripDriver_eq_stripped]

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Section4.U4.StringReplaceCertificate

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
  · simp only [sideName, if_neg hs, ReturnSideStructural.sideLabel, repairName_eq]
    exact replace_side0 (stripped k) _ (stripped_no_hash k)

/-! ## 4. The native spelling of a label -/

/-- The native RET label spelling of side `s`, frame `2`: the label map of
`R5RetNativeJ.fN 2 s` (`fN_face`). -/
def spellL (s : Fin 4) (k : Label) : String :=
  FrozenFrames.label 2 (sideName s (repairName k))

theorem suffix_two : FrozenFrames.suffix 2 = "@F2" := by decide

theorem spellL_eq (s : Fin 4) (k : Label) :
    spellL s k = (stripped k ++ tag s) ++ "@F2" := by
  unfold spellL FrozenFrames.label
  rw [sideName_repairName, suffix_two]

theorem spellL_injective (s : Fin 4) : Function.Injective (spellL s) := by
  intro a b h
  rw [spellL_eq, spellL_eq] at h
  exact stripped_injective ((String.append_left_inj _).mp ((String.append_left_inj _).mp h))

theorem spellL_retNs (s : Fin 4) (k : Label) (h0 : k.val ≠ 0) (h1 : k.val ≠ 1)
    (h289 : k.val ≠ 289) : RetNs (spellL s k) := by
  rw [spellL_eq]
  exact ((stripped_ret k h0 h1 h289).append _).append _

/-- `fN 2 s` renames faces by `spellL s` (restatement of `R5RetNativeJ.fN_face`). -/
theorem fN_face (s : Fin 4) (t : PassDriverReturnGenerated.PhysicalTile) (e : Direction 3) :
    R5RetNativeJ.fN 2 s t (R5RetNativeJ.rotD 2 s e) = (t e).map (spellL s) :=
  R5RetNativeJ.fN_face 2 s t e

/-- No face label of `fN 2 s t` carries `'#'` before its side tag: the tag parse. -/
theorem spellL_parse {s s' : Fin 4} {k : Label} {x : String} (hx : '#' ∉ x.toList)
    (j : Fin 4)
    (h : x ++ ("#side" ++ toString s'.val) ++ FrozenFrames.suffix j = spellL s k) :
    x = stripped k ∧ s' = s ∧ j = 2 := by
  rw [spellL_eq, ← suffix_two] at h
  have hl := congrArg String.toList h
  have hh : ("#side" : String).toList = '#' :: ("side" : String).toList := by decide
  simp only [String.toList_append, List.append_assoc, hh, List.cons_append, tag] at hl
  obtain ⟨e1, e2⟩ := R5GateFibre2.split_hash hx (stripped_no_hash k) hl
  refine ⟨String.toList_injective e1, ?_⟩
  have e3 := List.append_cancel_left e2
  exact R5GateFibre2.tag_digit s' j s 2
    (String.toList_injective (by simpa [String.toList_append] using e3))

end Tile.Section4.Round3.RetLabels

#print axioms Tile.Section4.Round3.RetLabels.stripped_injective
#print axioms Tile.Section4.Round3.RetLabels.spellL_eq
#print axioms Tile.Section4.Round3.RetLabels.spellL_injective
#print axioms Tile.Section4.Round3.RetLabels.spellL_retNs
#print axioms Tile.Section4.Round3.RetLabels.spellL_parse
