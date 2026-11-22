/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedSpellInjFree
import Tile.Construction.Family.OwnedFrameZero

/-!
# No Q6SER station label spelling contains `@`

`labelSpell_no_at`: for every typed station label `l`, the frame delimiter `@` does not occur
in `labelSpell l`. Proof on the character grammar `labelChars`: the atomic fields are free of
`@` (`Tile.Construction.Family.OwnedSpellInjFree`), the punctuation literals are checked character
by character, and the grammar only appends these. `oddNoAt` restates it as
`Tile.Construction.Family.OwnedFrameZero.OddNoAt`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNoAt

open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Family.OwnedSpellInjChars
open Tile.Construction.Family.OwnedSpellInjFree

/-- The list has no `@`. -/
def NoAt (a : List Char) : Prop := '@' ∉ a

theorem noAt_free {a : List Char} (h : Free a) : NoAt a :=
  fun hm => absurd (h '@' hm) (by decide)

theorem noAt_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NoAt a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem noAt_append {a b : List Char} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

/-- Decompose an append tree into free fields and literals. -/
syntax "q6_noat" : tactic

macro_rules
  | `(tactic| q6_noat) => `(tactic|
      repeat (first
        | with_reducible exact noAt_free (free_parity _)
        | with_reducible exact noAt_free (free_bool _)
        | with_reducible exact noAt_free (free_nat _)
        | with_reducible exact noAt_free (free_name _)
        | with_reducible exact noAt_free (free_state _ _)
        | with_reducible exact noAt_free (free_storeEdge _)
        | with_reducible exact noAt_free (free_dir _)
        | with_reducible apply noAt_append
        | exact noAt_lit (by decide)))

theorem noAt_transition (tr : Transition) : NoAt (transitionChars tr) := by
  unfold transitionChars
  q6_noat

/-- `q6_noat` with the transition key as a unit. -/
syntax "q6_noat_tr" : tactic

macro_rules
  | `(tactic| q6_noat_tr) => `(tactic|
      repeat (first
        | with_reducible exact noAt_transition _
        | with_reducible exact noAt_free (free_parity _)
        | with_reducible exact noAt_free (free_bool _)
        | with_reducible exact noAt_free (free_nat _)
        | with_reducible exact noAt_free (free_state _ _)
        | with_reducible exact noAt_free (free_storeEdge _)
        | with_reducible exact noAt_free (free_dir _)
        | with_reducible apply noAt_append
        | exact noAt_lit (by decide)))

theorem noAt_north (g : NorthPort) : NoAt (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> q6_noat_tr

theorem noAt_guide (p : Parity) (s : State) (port : GuidePort) :
    NoAt (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> q6_noat

theorem noAt_resetKey (k : ResetKey) : NoAt (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> q6_noat

/-- The character form of every station label is free of `@`; recursion on the `downDown`
wrapper. -/
theorem noAt_label : ∀ l : Label, NoAt (labelChars l)
  | .north g => noAt_north g
  | .downDown g =>
      show NoAt (chars% "z9-down[z9-down[" ++ labelChars g ++ chars% "]]") from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_label g)) (noAt_lit (by decide))
  | .entryRoute => noAt_lit (by decide)
  | .guide p s port => noAt_guide p s port
  | .resetStart p key =>
      show NoAt (chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% "," ++
        resetKeyChars key ++ chars% "]") from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_free (free_parity p))) (noAt_lit (by decide))) (noAt_resetKey key))
          (noAt_lit (by decide))
  | .doubleIn p s b => by
      show NoAt (chars% "c43-r1-Q6SER-double-in[" ++ parityChars p ++ chars% "," ++
        nameChars s ++ chars% "," ++ boolChars b ++ chars% "]")
      q6_noat
  | .doubleOut p s b => by
      show NoAt (chars% "c43-r1-Q6SER-double-out[" ++ parityChars p ++ chars% "," ++
        nameChars s ++ chars% "," ++ boolChars b ++ chars% "]")
      q6_noat
  | .doubleEdge p s b i => by
      show NoAt (chars% "c43-r1-edge[Q6SER,double-store," ++ parityChars p ++
        chars% "," ++ nameChars s ++ chars% "," ++ boolChars b ++ chars% "," ++
        natChars i.val ++ chars% "]")
      q6_noat
  | .markIn p s =>
      show NoAt (chars% "c43-r1-Q6SEAL-mark[" ++ guidePortChars p s GuidePort.entrance ++
        chars% "]") from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_guide p s _))
          (noAt_lit (by decide))
  | .markEdge p s i =>
      show NoAt (chars% "c43-r1-edge[Q6SEAL,mark," ++
        guidePortChars p s GuidePort.entrance ++ chars% "," ++ natChars i ++ chars% "]") from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_guide p s _)) (noAt_lit (by decide))) (noAt_free (free_nat i)))
          (noAt_lit (by decide))
  | .backwriteIn => noAt_lit (by decide)
  | .backwriteEdge i => by
      show NoAt (chars% "c43-r1-edge[Q6SER,backwrite,o," ++ natChars i.val ++ chars% "]")
      q6_noat
  | .backwriteResume => noAt_lit (by decide)

/-- **No typed Q6SER station label spelling contains the frame delimiter `@`.** -/
theorem labelSpell_no_at (l : Label) : '@' ∉ (labelSpell l).toList := by
  rewrite [labelSpell_eq, String.toList_ofList]
  exact noAt_label l

/-- The named input `Tile.Construction.Family.OwnedFrameZero.OddNoAt`. -/
theorem oddNoAt : Tile.Construction.Family.OwnedFrameZero.OddNoAt := labelSpell_no_at

end Tile.Construction.Family.OwnedSpellInjNoAt

#print axioms Tile.Construction.Family.OwnedSpellInjNoAt.labelSpell_no_at
#print axioms Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt
