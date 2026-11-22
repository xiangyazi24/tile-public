/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.LaunchHeadSep
public import Tile.Construction.Family.SelectKeyedRoute
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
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

`launchSep.noKeyed`, `headSep.noKeyed` of `Tile.Construction.Select.Confine.Facts` (field 8): a
valid even launch `(5, [t])` / head label `(37, [v])` spelling has the prefix `c43-r1-BF<k>` + `P5`
/ `P37`; the spelling rule shows that no keyed spelling has it (`keyed5`, `keyed37`: the first
characters of the stems decide it), except the odd keyed `ALIGN`/`PACE` launches, which are the even
launches of `H.al` / `H.pa` (`keyed_align`, `keyed_pace`), i.e. `t = 0` / `t = 2`. An invalid even
spelling begins with `~`, every keyed spelling with `c`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select (Label)


open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- `c43-r1-BF<k>` + `P5`. -/
def P5full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P5).toList

/-- `c43-r1-BF<k>` + `P37`. -/
def P37full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P37).toList

/-- The digit character of a side. -/
def digitChar (k : Fin 4) : Char := Char.ofNat (48 + k.val)

/-! ## The keyed spellings, read off the spelling rule

A keyed spelling of a port other than the launch is `c43-r1-BF<k>:` + its stem + `#` + key name
(`Tile.Construction.Family.SelectKeyedRoute.spell`), and every stem begins with `edge[` or with one
of five `reset-` heads (`stemHead_prefix`).  So it has the prefix `c43-r1-BF<k>:` + head, which
neither is a prefix of the even launch or head-label prefix nor has one as a prefix
(`heads_ok`: six heads per side).  The launch spellings are the 32 closed strings of
`launchSpell`. -/

private theorem htoString (s : String) : toString s = s := rfl

/-- The first characters of the stem of a port other than the launch. -/
private def stemHead : Port → List Char
  | .tailEdge _ => ['e', 'd', 'g', 'e', '[']
  | .lowerEdge _ _ => ['e', 'd', 'g', 'e', '[']
  | .westEdge _ => ['e', 'd', 'g', 'e', '[']
  | .headEdge _ => ['e', 'd', 'g', 'e', '[']
  | .tailFork => ['r', 'e', 's', 'e', 't', '-', 't']
  | .resetLower _ => ['r', 'e', 's', 'e', 't', '-', 'l']
  | .resetWestIn => ['r', 'e', 's', 'e', 't', '-', 'w']
  | .resetArrive => ['r', 'e', 's', 'e', 't', '-', 'a']
  | .resetUpper => ['r', 'e', 's', 'e', 't', '-', 'u']
  | .launch => []

private theorem stemHead_prefix (parity : Bool) (p : Port) :
    stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList := by
  cases p <;>
    simp [Tile.Construction.Family.SelectKeyedRoute.stem, stemHead, htoString, String.toList_append]

/-- The six stem heads. -/
private def heads : List (List Char) :=
  [['e', 'd', 'g', 'e', '['], ['r', 'e', 's', 'e', 't', '-', 't'],
    ['r', 'e', 's', 'e', 't', '-', 'l'], ['r', 'e', 's', 'e', 't', '-', 'w'],
    ['r', 'e', 's', 'e', 't', '-', 'a'],
    ['r', 'e', 's', 'e', 't', '-', 'u']]

private theorem stemHead_mem (p : Port) (hp : p ≠ .launch) : stemHead p ∈ heads := by
  cases p <;> first | exact absurd rfl hp | simp [stemHead, heads]

/-- `c43-r1-BF<k>:`, as characters. -/
private def preK (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ ":").toList

/-- Side `k`, prefix `c43-r1-BF<k>:` and any stem head: incomparable with `P5full k` and
`P37full k`, and beginning with `c`. -/
private theorem heads_ok (k : Fin 4) : ∀ h ∈ heads,
    ¬ P5full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P5full k ∧
      ¬ P37full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P37full k ∧ ['c'] <+: preK k := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

private theorem spell_prefix (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hp : p ≠ .launch) :
    preK k ++ stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key
        p).toList := by
  have hs : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      ("c43-r1-BF" ++ toString k.val ++ ":") ++
        (Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          ("#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key)) := by
    cases p with
    | launch => exact absurd rfl hp
    | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
            [String.append_assoc, htoString]
  rw [hs, String.toList_append, preK]
  refine (List.prefix_append_right_inj _).mpr ((stemHead_prefix parity p).trans ?_)
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem keyed_spec (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ((p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
      ¬ P5full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList) ∧
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList := by
  by_cases hp : p = .launch
  · subst hp
    match k with
    | 0 => cases parity <;> cases key <;> decide +kernel
    | 1 => cases parity <;> cases key <;> decide +kernel
    | 2 => cases parity <;> cases key <;> decide +kernel
    | 3 => cases parity <;> cases key <;> decide +kernel
  · have hA := spell_prefix k parity key p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := heads_ok k (stemHead p) (stemHead_mem p hp)
    refine ⟨Or.inr fun h => ?_, fun h => ?_, h5.trans ((List.prefix_append _ _).trans hA)⟩
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h1 h'
      · exact h2 h'
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h3 h'
      · exact h4 h'

/-- No keyed spelling has the even launch prefix, but the odd keyed `ALIGN`/`PACE` launches. -/
theorem keyed5 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    (p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
    ¬ P5full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList :=
  (keyed_spec k parity key p).1

/-- No keyed spelling has the even head-label prefix; every keyed spelling begins with `c`. -/
theorem keyed37 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList :=
  (keyed_spec k parity key p).2

theorem keyed_align (k : Fin 4) : Tile.Construction.Family.SelectKeyedRoute.spell k
    true .align .launch =
    "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.al" ++ ",3]]]"))) := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

theorem keyed_pace (k : Fin 4) : Tile.Construction.Family.SelectKeyedRoute.spell k
    true .pace .launch =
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
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, (5, [t])) := by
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
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠
        spell k (false, (37, [w])) := by
  intro h
  by_cases hw : w < keyNames.size
  · obtain ⟨R', hR'⟩ := head_prefix k w hw
    apply (keyed37 k parity key p).1
    rw [h, hR']
    exact ⟨R'.toList, by simp [P37full, String.toList_append]⟩
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 37 w
      (nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37) (by simpa using hw))
    exact tilde_not_c _ R' (h.trans hR') (keyed37 k parity key p).2

end Tile.Construction.Select.StoreSpelling

#print axioms Tile.Construction.Select.StoreSpelling.launch_noKeyed
#print axioms Tile.Construction.Select.StoreSpelling.head_noKeyed
