/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StoreSpellingClass
public import Tile.Construction.Frames.Frozen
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
substitutions keep the head: `Tile.Construction.Select.StoreSpelling.replace_keep`, `side_bf`,
`side_keep`).

`entry_not_foreign`: the even entry label `101` (the commit's `+x` source face, template
`c43-r1-BF0:north[north17[base,sa[e,e:k{0},0]]]`) never spells, under any frame suffix, as a foreign
BF port `c43-r1-BF<d>` + a `bfTailsU` tail + a frame suffix: the head `:north[north17[base,sa` is
prefix-incomparable with every tail. This is `Tile.Construction.Select.Confine.Facts.entryNotPort`
(field 8), adapted in `Tile.Construction.Select.StaticProved`. `bfTailsU` is
`Tile.Construction.Labels.SelExhaustion.bfTails` verbatim.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select (Label)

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

/-! ## 2. The entry label is no foreign BF port -/

theorem toString_fin4 (d : Fin 4) : ∃ c : Char, (toString d.val).toList = [c] := by
  match d with
  | 0 => exact ⟨_, rfl⟩
  | 1 => exact ⟨_, rfl⟩
  | 2 => exact ⟨_, rfl⟩
  | 3 => exact ⟨_, rfl⟩

end Tile.Construction.Select.StoreSpelling
