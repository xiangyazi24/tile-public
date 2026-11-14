/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectStoreSpellingClass
public import Tile.Section4.U4.FrozenFrames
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
# Heads of SELECT spellings, and the entry label is no foreign BF port

`spell_head`: if template `c` of a parity's table begins with `c43-r1-BF0` and a literal head
`Q` without `{`, `B`, `F` bytes, then every side-`d` spelling of a label of class `c` is the
invalid fallback `~…` or begins with `c43-r1-BF<d>` and `Q` (placeholder and side
substitutions keep the head: `SelectStoreSpelling.replace_keep`, `side_bf`, `side_keep`).

`entry_not_foreign`: the even entry label `101` (the commit's `+x` source face, template
`c43-r1-BF0:north[north17[base,sa[e,e:k{0},0]]]`) never spells, under any frame suffix, as a foreign
BF port `c43-r1-BF<d>` + a `bfTailsU` tail + a frame suffix: the head `:north[north17[base,sa` is
prefix-incomparable with every tail. This is `R5SelectConfine.Facts.entryNotPort` (field 8),
adapted in `R5SelectStaticProved`. `bfTailsU` is `R5SelExhaustion.bfTails` verbatim.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectStoreSpelling

open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect (Label)

/-! ## 1. Spellings of a template with a literal head -/

/-- `nativeSpell?` at a template class returns one of its three substitution forms. -/
theorem nativeSpell_of_template (odd : Bool) (l : Label) (e : Nat × Bool × String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e)
    (h : nativeSpell? odd l = some v) :
    v = e.2.2 ∨ (∃ x : String, v = e.2.2.replace "{0}" x) ∨
      ∃ x y : String, v = (e.2.2.replace "{0}" x).replace "{1}" y := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ht
  generalize (if odd then oddPrivate else evenPrivate) = P at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨ar, km, t⟩ := e
  dsimp only at h ⊢
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact Or.inr (Or.inl ⟨x, (Option.some.inj hx).symm⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, hv⟩ := h
    exact Or.inr (Or.inr ⟨x, y, (Option.some.inj hv).symm⟩)
  · cases h

/-- **Heads are kept.** -/
theorem spell_head (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat) (km : Bool)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) :
    (∃ X, spell d (odd, l) = "~" ++ X) ∨
      ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  cases hv : nativeSpell? odd l with
  | none =>
    left
    rw [Option.getD_none,
      show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
    exact side_keep d "~" _ (by decide +kernel) (by decide +kernel)
  | some v =>
    right
    rw [Option.getD_some]
    have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
    have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
    have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
    have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
      rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
      · exact ⟨R, rfl⟩
      · exact replace_keep _ R "{0}" x (by decide) n0
      · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
        rw [h1]
        exact replace_keep _ R1 "{1}" y (by decide) n1
    obtain ⟨R1, rfl⟩ := hkeep
    exact side_bf d Q R1 hQ.2.1 hQ.2.2

/-! ## 2. The entry label is no foreign BF port -/

/-- `R5SelExhaustion.bfTails`, verbatim. -/
def bfTailsU : List String :=
  [":north[north17[base,lo[e,e:kH.sel,3]]]", ":north[north17[base,lo[o,o:kH.sel,3]]]",
   ":north[north17[base,lo[e,e:kH.out,3]]]", ":north[north17[base,lo[o,o:kH.out,3]]]",
   ":north[north17[base,ln[e,e:kH.out,0]]]", ":north[north17[base,ln[o,o:kH.out,0]]]"]

/-- The head of the even entry template `101`. -/
def entryHead : String := ":north[north17[base,sa"

theorem evenTemplates_101 :
    evenTemplates[101]? = some (1, false, "c43-r1-BF0" ++ entryHead ++ "[e,e:k{0},0]]]") := by
  decide +kernel

theorem entryHead_noB : NoB entryHead := by decide

theorem entryHead_sep : ∀ T ∈ bfTailsU,
    ¬ entryHead.toList <+: T.toList ∧ ¬ T.toList <+: entryHead.toList := by
  decide

theorem toString_fin4 (d : Fin 4) : ∃ c : Char, (toString d.val).toList = [c] := by
  match d with
  | 0 => exact ⟨_, rfl⟩
  | 1 => exact ⟨_, rfl⟩
  | 2 => exact ⟨_, rfl⟩
  | 3 => exact ⟨_, rfl⟩

/-- **The even entry label `(101, [s])` is no foreign BF port**, in any frame. -/
theorem entry_not_foreign (i : Fin 4) (s : Nat) (j d k : Fin 4) (T : String)
    (hT : T ∈ bfTailsU) :
    FrozenFrames.label j (spell i (false, (101, [s]))) ≠
      "c43-r1-BF" ++ toString d.val ++ T ++ FrozenFrames.suffix k := by
  intro h
  unfold FrozenFrames.label at h
  have hl := congrArg String.toList h
  rcases spell_head false i (101, [s]) entryHead "[e,e:k{0},0]]]" 1 false
      (by simpa using evenTemplates_101) entryHead_noB with ⟨X, hX⟩ | ⟨R', hR'⟩
  · rw [hX] at hl
    simp only [String.toList_append, List.append_assoc] at hl
    exact prefix_contra hl (by decide) (by decide)
  · rw [hR'] at hl
    obtain ⟨c1, hc1⟩ := toString_fin4 i
    obtain ⟨c2, hc2⟩ := toString_fin4 d
    simp only [String.toList_append, List.append_assoc, hc1, hc2] at hl
    have hl' : (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c1]) ++
        (entryHead.toList ++ (R'.toList ++ (FrozenFrames.suffix j).toList)) =
        (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c2]) ++
        (T.toList ++ (FrozenFrames.suffix k).toList) := by
      simpa using hl
    obtain ⟨-, h2⟩ := List.append_inj hl' (by simp)
    obtain ⟨hs1, hs2⟩ := entryHead_sep T hT
    exact prefix_contra h2 hs1 hs2

end Tile.Section4.U4.SelectStoreSpelling

#print axioms Tile.Section4.U4.SelectStoreSpelling.spell_head
#print axioms Tile.Section4.U4.SelectStoreSpelling.entry_not_foreign
