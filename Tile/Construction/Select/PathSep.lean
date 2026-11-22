/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PathSepData
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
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
# Internal even path labels are spelled by no odd tile and no keyed port (`pathSep`), part 2

Part 1 (`Tile.Construction.Select.PathSepData`) holds the data and the checks other than the
keyed-port ones; the four keyed-port kernel checks and the spelling proofs are here, so one module
does not retain the kernel memory of all of them.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-! ## 3. Keyed spellings have no `headsPE` head: from the form of `spell`

A non-launch keyed spelling is `c43-r1-BF<k>:<stem>#<key>` (`spell_toList`), and every stem
begins with one of five fixed heads (`stemHead_prefix`); a launch spelling begins with one of
three fixed heads (`launchHead_prefix`).  Each of these heads differs from every `headsPE` head
within both lengths (`clashB`, a check over the constant head lists only), so no keyed spelling
has a `headsPE` head.  No spelling is decoded or enumerated. -/

theorem toString_string (s : String) : toString s = s := rfl

theorem repr_digit (k : Fin 4) : (Nat.repr k.val).toList = [digitChar k] := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

theorem toDigits_digit (k : Fin 4) : Nat.toDigits 10 k.val = [digitChar k] := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- **The form of a non-launch keyed spelling**: `c43-r1-BF<k>:<stem>#<key>`. -/
theorem spell_toList (k : Fin 4) (parity : Bool) (key : Key) (p : Port) (hp : p ≠ .launch) :
    (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList =
      bfkChars k ++ ':' :: ((Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList ++
        '#' :: (Tile.Construction.Family.SelectKeyedRoute.keyName key).toList) := by
  cases p <;> first
    | exact absurd rfl hp
    | (simp only [Tile.Construction.Family.SelectKeyedRoute.spell, toString_string,
        String.toList_append,
         Nat.toString_eq_repr, repr_digit]
       simp [bfkChars])

/-- Two character lists differ at some position below both lengths. -/
def clashB : List Char → List Char → Bool
  | a :: as, b :: bs => a != b || clashB as bs
  | _, _ => false

theorem not_prefix_of_clash : ∀ (a q rest : List Char), clashB a q = true → ¬ a <+: q ++ rest
  | x :: as, y :: bs, rest, hc, hp => by
      simp only [clashB, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
      rw [List.cons_append, List.cons_prefix_cons] at hp
      rcases hc with hc | hc
      · exact hc hp.1
      · exact not_prefix_of_clash as bs rest hc hp.2
  | [], _, _, hc, _ => by simp [clashB] at hc
  | _ :: _, [], _, hc, _ => by simp [clashB] at hc

theorem not_prefix_of_clash_prefix {a q s : List Char} (hq : q <+: s) (hc : clashB a q = true) :
    ¬ a <+: s := by
  obtain ⟨r, rfl⟩ := hq
  exact not_prefix_of_clash a q r hc

theorem clashB_append_same : ∀ (x a b : List Char), clashB (x ++ a) (x ++ b) = clashB a b
  | [], _, _ => rfl
  | c :: x, a, b => by simp [clashB, clashB_append_same x a b]

/-- The fixed first characters of a stem. -/
def stemHead : Port → List Char
  | .tailEdge _ => ['e', 'd', 'g', 'e', '[', 't']
  | .lowerEdge _ _ => ['e', 'd', 'g', 'e', '[', 'l']
  | .westEdge _ => ['e', 'd', 'g', 'e', '[', 'w']
  | .headEdge _ => ['e', 'd', 'g', 'e', '[', 'h']
  | _ => ['r', 'e', 's', 'e', 't', '-']

/-- The five stem heads. -/
def stemHeads : List (List Char) :=
  [['e', 'd', 'g', 'e', '[', 't'], ['e', 'd', 'g', 'e', '[', 'l'], ['e', 'd', 'g', 'e', '[', 'w'],
    ['e', 'd', 'g', 'e', '[', 'h'], ['r', 'e', 's', 'e', 't', '-']]

theorem stemHead_mem (p : Port) : stemHead p ∈ stemHeads := by
  cases p <;> simp [stemHead, stemHeads]

theorem stemHead_prefix (parity : Bool) (p : Port) (hp : p ≠ .launch) :
    stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList := by
  cases p <;> first
    | exact absurd rfl hp
    | simp [Tile.Construction.Family.SelectKeyedRoute.stem, stemHead, toString_string,
        String.toList_append]

/-- No `headsPE` head begins like a stem, after the `:`. -/
theorem headsPE_clash_stem : ∀ h ∈ headsPE, ∀ s ∈ stemHeads, clashB h (':' :: s) = true := by
  decide +kernel

/-- The fixed first characters of a launch spelling. -/
def launchHead (k : Fin 4) : Key → List Char
  | .align | .pace => bfkChars k ++ (nbChars ++ ['l', 'o', '['])
  | .fup => ['c', '4', '3', '-', 'r', '1', '-', 'F']
  | .bterm => ['c', '4', '3', '-', 'r', '1', '-', 'n']

theorem launchHead_prefix (k : Fin 4) (parity : Bool) (key : Key) :
    launchHead k key <+: (Tile.Construction.Family.SelectKeyedRoute.launchSpell k parity
        key).toList := by
  cases key <;> cases parity <;>
    simp [Tile.Construction.Family.SelectKeyedRoute.launchSpell, launchHead, bfkChars, nbChars,
      toString_string, String.toList_append,
      Nat.toString_eq_repr, toDigits_digit]

/-- No `headsPE` head follows `c43-r1-BF<k>` in a launch spelling. -/
theorem headsPE_clash_launch : ∀ h ∈ headsPE, clashB h (nbChars ++ ['l', 'o', '[']) = true := by
  decide +kernel

theorem bfk_clash_fup (k : Fin 4) (h : List Char) :
    clashB (bfkChars k ++ h) ['c', '4', '3', '-', 'r', '1', '-', 'F'] = true := by
  simp [bfkChars, clashB]

theorem bfk_clash_bterm (k : Fin 4) (h : List Char) :
    clashB (bfkChars k ++ h) ['c', '4', '3', '-', 'r', '1', '-', 'n'] = true := by
  simp [bfkChars, clashB]

theorem keyedPath (k : Fin 4) (parity : Bool) (key : Key) (p : Port) (h : List Char)
    (hh : h ∈ headsPE) :
    ¬ (bfkChars k ++ h) <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key
        p).toList := by
  by_cases hp : p = .launch
  · subst hp
    have hl := launchHead_prefix k parity key
    change launchHead k key <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity
        key .launch).toList
      at hl
    cases key
    · exact not_prefix_of_clash_prefix hl (by
        show clashB (bfkChars k ++ h) (bfkChars k ++ (nbChars ++ ['l', 'o', '['])) = true
        rw [clashB_append_same]; exact headsPE_clash_launch h hh)
    · exact not_prefix_of_clash_prefix hl (by
        show clashB (bfkChars k ++ h) (bfkChars k ++ (nbChars ++ ['l', 'o', '['])) = true
        rw [clashB_append_same]; exact headsPE_clash_launch h hh)
    · exact not_prefix_of_clash_prefix hl (bfk_clash_fup k h)
    · exact not_prefix_of_clash_prefix hl (bfk_clash_bterm k h)
  · rw [spell_toList k parity key p hp]
    obtain ⟨r, hr⟩ := stemHead_prefix parity p hp
    have hq : bfkChars k ++ (':' :: stemHead p) <+:
        bfkChars k ++ ':' :: ((Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList ++
          '#' :: (Tile.Construction.Family.SelectKeyedRoute.keyName key).toList) := by
      rw [← hr, List.append_assoc]
      exact (List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append _ _⟩)
    exact not_prefix_of_clash_prefix hq
      (by rw [clashB_append_same]; exact headsPE_clash_stem h hh _ (stemHead_mem p))

/-! ## 4. Spellings of internal even labels -/

/-- **An internal even label (but `91, 92, 93`) spells with a `headsPE` head.** -/
theorem even_int_head (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (hn : l.1 ∉ [91, 92, 93])
    (v : String) (hv : nativeSpell? false l = some v) :
    ∃ h ∈ headsPE, ∃ R', spell k (false, l) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ String.ofList h ++ R' := by
  have h1 := List.all_eq_true.mp evenHeadCheck_ok l.1 hc
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · exact absurd (of_decide_eq_true h2) hn
  · split at h2
    · rename_i e he
      split at h2
      · rename_i cs hcs
        obtain ⟨hd, hm, R, hR⟩ :=
            headListOK_spec (Tile.Construction.Prefix.Q6ECodebook.asciiDecode_toList _ cs hcs) h2
        obtain ⟨ar, km, t⟩ := e
        simp only at hR
        subst hR
        exact ⟨hd, hm, spell_head_some false k l _ R ar km (by simpa using he)
          (headsPE_noB hd hm) v hv⟩
      · cases h2
    · cases h2

/-- The exact spelling of a `91, 92, 93` label. -/
theorem lo_spell (k : Fin 4) (l : Label) (v : String) (B : String) (hBn : NoB B)
    (hB0 : 0 < B.utf8ByteSize)
    (ht : evenTemplates[l.1]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ B)))
    (hv : nativeSpell? false l = some v) :
    ∃ (a : Nat) (ha : a < stationNames.size), spell k (false, l) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[a] ++ B))) := by
  obtain ⟨a, ha, -, rfl⟩ := nativeSpell_one_inv_station false l _ v (by simpa using ht) hv
  refine ⟨a, ha, ?_⟩
  unfold spell
  rw [hv, Option.getD_some]
  exact spell_one_exact k P5 B _ P5_noB hBn (stationName_noB a ha) (by decide) hB0

/-- The `91, 92, 93` spellings differ from a `…,3]]]` spelling in the last field. -/
theorem lo_ne (k : Fin 4) (a : Nat) (ha : a < stationNames.size) (D : Char) (hD : D ≠ '3')
    (nm : String) (hnm : ',' ∉ nm.toList) :
    "c43-r1-" ++ (("BF" ++ toString k.val) ++
        (P5 ++ (stationNames[a] ++ ("," ++ String.singleton D ++ "]]]")))) ≠
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (nm ++ ",3]]]"))) := by
  intro h
  simp only [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_singleton] at hl
  have hl' : (stationNames[a]).toList ++ ',' :: (D :: [']', ']', ']']) =
      nm.toList ++ ',' :: ['3', ']', ']', ']'] := by
    simpa using hl
  obtain ⟨-, h2⟩ := sep_inj ',' _ _ _ _ (stationName_comma a ha) hnm hl'
  exact hD (List.cons.inj h2).1

/-- The side spellings of the two `exc5` entries. -/
theorem exc5_spell (k : Fin 4) (w : String) (hw : w ∈ exc5) :
    ∃ nm : String, ',' ∉ nm.toList ∧
      sideSpell k w = "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (nm ++ ",3]]]"))) := by
  simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨"H.al", by decide, ?_⟩
    rw [show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]" : String) =
        "c43-r1-BF0" ++ (P5 ++ ("H.al" ++ ",3]]]")) by decide]
    exact side_exact k P5 _ P5_noB (by decide) (by decide)
  · refine ⟨"H.pa", by decide, ?_⟩
    rw [show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]" : String) =
        "c43-r1-BF0" ++ (P5 ++ ("H.pa" ++ ",3]]]")) by decide]
    exact side_exact k P5 _ P5_noB (by decide) (by decide)

/-- The three `lo` classes, with their last field. -/
theorem lo_cases (c : Nat) (hc : c ∈ [91, 92, 93]) :
    ∃ D : Char, D ≠ '3' ∧ NoB ("," ++ String.singleton D ++ "]]]") ∧
      0 < ("," ++ String.singleton D ++ "]]]").utf8ByteSize ∧
      evenTemplates[c]? =
        some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ("," ++ String.singleton D ++
            "]]]"))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨'0', by decide, by decide, by decide, evenTemplates_91⟩
  · exact ⟨'1', by decide, by decide, by decide, evenTemplates_92⟩
  · exact ⟨'2', by decide, by decide, by decide, evenTemplates_93⟩

/-! ## 5. `noOdd` and `noKeyed` -/

/-- **No valid odd label spells an internal even label.** -/
theorem path_noOdd (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (v : String)
    (hv : nativeSpell? false l = some v) (l' : Label) (v' : String)
    (hv' : nativeSpell? true l' = some v') : spell k (true, l') ≠ spell k (false, l) := by
  intro h
  by_cases hn : l.1 ∈ [91, 92, 93]
  · obtain ⟨D, hD, hBn, hB0, ht⟩ := lo_cases l.1 hn
    obtain ⟨a, ha, hs⟩ := lo_spell k l v _ hBn hB0 ht hv
    have h' : spell k (true, l') = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++
        (stationNames[a] ++ ("," ++ String.singleton D ++ "]]]")) := by
      rw [h, hs]; simp only [String.append_assoc]
    obtain ⟨hexc, hsp⟩ := sep_or_exc true heads5 exc5 tmplHeads5 privHeads5 heads5_noB P5 sep5
      k l' v' hv' _ h'
    obtain ⟨nm, hnm, hw⟩ := exc5_spell k v' hexc
    rw [hsp, hw, hs] at h
    exact lo_ne k a ha D hD nm hnm h.symm
  · obtain ⟨he, hhe, R', hR'⟩ := even_int_head k l hc hn v hv
    obtain ⟨hexc, hsp⟩ := sep_or_exc true headsPO exc5 tmplHeadsPO privHeadsPO headsPO_noB
      (String.ofList he) (fun ho hho => by
        rw [String.toList_ofList]; exact sepPEPO he hhe ho hho) k l' v' hv' R' (h.trans hR')
    obtain ⟨nm, -, hw⟩ := exc5_spell k v' hexc
    have hl := congrArg String.toList ((hw.symm.trans hsp.symm).trans (h.trans hR'))
    simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
    obtain ⟨s1, s2⟩ := sepPE5 he hhe
    exact prefix_contra (List.append_cancel_left (List.append_cancel_left
      (List.append_cancel_left hl))) s2 s1

/-- **No keyed port spells an internal even label.** -/
theorem path_noKeyed (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (v : String)
    (hv : nativeSpell? false l = some v) (parity : Bool) (key : Key) (p : Port) :
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l) := by
  intro h
  by_cases hn : l.1 ∈ [91, 92, 93]
  · obtain ⟨D, hD, hBn, hB0, ht⟩ := lo_cases l.1 hn
    obtain ⟨a, ha, hs⟩ := lo_spell k l v _ hBn hB0 ht hv
    rcases keyed5 k parity key p with ⟨rfl, rfl, hkey⟩ | hno
    · rcases hkey with rfl | rfl
      · rw [keyed_align k, hs] at h
        exact lo_ne k a ha D hD "H.al" (by decide) h.symm
      · rw [keyed_pace k, hs] at h
        exact lo_ne k a ha D hD "H.pa" (by decide) h.symm
    · apply hno
      rw [h, hs]
      exact ⟨(stationNames[a] ++ ("," ++ String.singleton D ++ "]]]")).toList,
        by simp [P5full, String.toList_append]⟩
  · obtain ⟨he, hhe, R', hR'⟩ := even_int_head k l hc hn v hv
    apply keyedPath k parity key p he hhe
    rw [h, hR']
    have hx : ("c43-r1-" ++ ("BF" ++ toString k.val) ++ String.ofList he ++ R').toList =
        bfkChars k ++ (he ++ R'.toList) := by
      simp only [String.toList_append, String.toList_ofList, toString_digit]
      simp [bfkChars]
    rw [hx]
    exact ⟨R'.toList, by simp⟩

end Tile.Construction.Select.StoreSpelling

#print axioms Tile.Construction.Select.StoreSpelling.path_noOdd
#print axioms Tile.Construction.Select.StoreSpelling.path_noKeyed
