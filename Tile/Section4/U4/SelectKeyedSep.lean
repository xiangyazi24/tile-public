/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectLaunchHeadSep
public import Tile.Section4.U4.FamilySelectKeyedRouteStructural
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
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

@[expose] public section


/-!
# No keyed-return port spells the even launch or head label

`launchSep.noKeyed`, `headSep.noKeyed` of `R5SelectConfine.Facts` (field 8): a valid even launch
`(5, [t])` / head label `(37, [v])` spelling has the prefix `c43-r1-BF<k>` + `P5` / `P37`; one
`decide +kernel` pass over every side, parity, key and port shows that no keyed spelling has it
(`keyed5`, `keyed37`), except the odd keyed `ALIGN`/`PACE` launches, which are the even launches of
`H.al` / `H.pa` (`keyed_align`, `keyed_pace`), i.e. `t = 0` / `t = 2`. An invalid even spelling
begins with `~`, every keyed spelling with `c`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectStoreSpelling

open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect (Label)


open FamilySelectKeyedRouteStructural (Key Port)

/-- `c43-r1-BF<k>` + `P5`. -/
def P5full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P5).toList

/-- `c43-r1-BF<k>` + `P37`. -/
def P37full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P37).toList

/-- Every port, listed. -/
def allPorts : List Port :=
  (List.finRange 12).map .tailEdge ++ [.tailFork, .resetLower .first, .resetLower .middle] ++
    (List.finRange 46).map (.lowerEdge .first) ++ (List.finRange 46).map (.lowerEdge .middle) ++
    [.resetWestIn] ++ (List.finRange 29).map .westEdge ++ [.resetArrive, .resetUpper] ++
    (List.finRange 50).map .headEdge ++ [.launch]

theorem mem_allPorts (p : Port) : p ∈ allPorts := by
  cases p with
  | resetLower ph => cases ph <;> simp [allPorts]
  | lowerEdge ph i => cases ph <;> simp [allPorts, List.mem_finRange]
  | _ => simp [allPorts, List.mem_finRange]

/-- The digit character of a side. -/
def digitChar (k : Fin 4) : Char := Char.ofNat (48 + k.val)

/-- `c43-r1-BF<k>` + `P5`, as characters. -/
def P5c (k : Fin 4) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', digitChar k] ++
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e',
      ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k']

/-- `c43-r1-BF<k>` + `P37`, as characters. -/
def P37c (k : Fin 4) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', digitChar k] ++
    [':', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',']

theorem P5full_eq (k : Fin 4) : P5full k = P5c k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

theorem P37full_eq (k : Fin 4) : P37full k = P37c k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- The keyed check of one side, on UTF-8 bytes: every keyed spelling is ASCII, has no even
head-label prefix, begins with `c`, and has no even launch prefix but the odd `ALIGN`/`PACE`
launches. -/
def keyedCheck (k : Fin 4) : Bool :=
  [false, true].all fun parity => [Key.align, .pace, .fup, .bterm].all fun key =>
    allPorts.all fun p =>
      match Q6ECodebook.asciiDecode
          (FamilySelectKeyedRouteStructural.spell k parity key p).toByteArray.data.toList with
      | none => false
      | some cs =>
        (decide (p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ||
          !(P5c k).isPrefixOf cs) &&
        !(P37c k).isPrefixOf cs && ['c'].isPrefixOf cs

theorem keyedCheck_0 : keyedCheck 0 = true := by decide +kernel
theorem keyedCheck_1 : keyedCheck 1 = true := by decide +kernel
theorem keyedCheck_2 : keyedCheck 2 = true := by decide +kernel
theorem keyedCheck_3 : keyedCheck 3 = true := by decide +kernel

theorem keyedCheck_all (k : Fin 4) : keyedCheck k = true :=
  match k with
  | 0 => keyedCheck_0
  | 1 => keyedCheck_1
  | 2 => keyedCheck_2
  | 3 => keyedCheck_3

theorem keyed_spec (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ((p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
      ¬ P5full k <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList) ∧
    ¬ P37full k <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList ∧
    ['c'] <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList := by
  have h := keyedCheck_all k
  unfold keyedCheck at h
  simp only [List.all_eq_true] at h
  have h1 := h parity (by cases parity <;> simp) key (by cases key <;> simp) p (mem_allPorts p)
  rw [P5full_eq, P37full_eq]
  split at h1
  · cases h1
  · rename_i cs hcs
    rw [Q6ECodebook.asciiDecode_toList _ cs hcs]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isPrefixOf_iff_prefix] at h1
    obtain ⟨⟨h5, h37⟩, hc⟩ := h1
    refine ⟨?_, ?_, hc⟩
    · rcases h5 with h5 | h5
      · exact Or.inl h5
      · right
        intro hp
        rw [← List.isPrefixOf_iff_prefix, h5] at hp
        cases hp
    · intro hp
      rw [← List.isPrefixOf_iff_prefix, h37] at hp
      cases hp

/-- No keyed spelling has the even launch prefix, but the odd keyed `ALIGN`/`PACE` launches. -/
theorem keyed5 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    (p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
    ¬ P5full k <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList :=
  (keyed_spec k parity key p).1

/-- No keyed spelling has the even head-label prefix; every keyed spelling begins with `c`. -/
theorem keyed37 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ¬ P37full k <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList ∧
    ['c'] <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList :=
  (keyed_spec k parity key p).2

theorem keyed_align (k : Fin 4) : FamilySelectKeyedRouteStructural.spell k true .align .launch =
    "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.al" ++ ",3]]]"))) := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

theorem keyed_pace (k : Fin 4) : FamilySelectKeyedRouteStructural.spell k true .pace .launch =
    "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.pa" ++ ",3]]]"))) := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

theorem tilde_not_c (s R : String) (h : s = "~" ++ R) : ¬ ['c'] <+: s.toList := by
  rw [h]
  rintro ⟨u, hu⟩
  simp [String.toList_append] at hu

/-- **`launchSep.noKeyed`.** -/
theorem launch_noKeyed (k : Fin 4) (t : Nat) (h0 : t ≠ 0) (h2 : t ≠ 2) (parity : Bool) (key : Key)
    (p : Port) :
    FamilySelectKeyedRouteStructural.spell k parity key p ≠ spell k (false, (5, [t])) := by
  intro h
  by_cases ht : t < stationNames.size
  · rw [launch_exact k t ht] at h
    rcases keyed5 k parity key p with ⟨rfl, rfl, hkey⟩ | hno
    · rcases hkey with rfl | rfl
      · rw [keyed_align k] at h
        simp only [String.append_right_inj, String.append_left_inj] at h
        exact h0 (stationNames_al t (by rw [Array.getElem?_eq_getElem ht, ← h]))
      · rw [keyed_pace k] at h
        simp only [String.append_right_inj, String.append_left_inj] at h
        exact h2 (stationNames_pa t (by rw [Array.getElem?_eq_getElem ht, ← h]))
    · apply hno
      rw [h]
      exact ⟨(stationNames[t] ++ ",3]]]").toList, by simp [P5full, String.toList_append]⟩
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 5 t
      (nativeSpell_one_none false 5 t false _ (by simpa using evenTemplates_5) (by simpa using ht))
    exact tilde_not_c _ R' (h.trans hR') (keyed37 k parity key p).2

/-- **`headSep.noKeyed`.** -/
theorem head_noKeyed (k : Fin 4) (w : Nat) (parity : Bool) (key : Key) (p : Port) :
    FamilySelectKeyedRouteStructural.spell k parity key p ≠ spell k (false, (37, [w])) := by
  intro h
  by_cases hw : w < keyNames.size
  · obtain ⟨R', hR'⟩ := head_prefix k w hw
    apply (keyed37 k parity key p).1
    rw [h, hR']
    exact ⟨R'.toList, by simp [P37full, String.toList_append]⟩
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 37 w
      (nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37) (by simpa using hw))
    exact tilde_not_c _ R' (h.trans hR') (keyed37 k parity key p).2

end Tile.Section4.U4.SelectStoreSpelling

#print axioms Tile.Section4.U4.SelectStoreSpelling.launch_noKeyed
#print axioms Tile.Section4.U4.SelectStoreSpelling.head_noKeyed
