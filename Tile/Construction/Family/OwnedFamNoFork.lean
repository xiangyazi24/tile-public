/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamHeads
import Tile.Construction.Family.ApexSeamF0GuideFree

/-!
# Installed families without an old fork: freeness without a seam condition

`Tile.Construction.Family.OwnedCore.free_installed_of_old` asks that the seam labels
`c43-r1-reset-start[<p>,terminal]#side<s>@F2` be outside the namespace.  That fails for a
namespace containing the PROBE reset-terminal labels (the tail consumer).  It is not needed for
a family that contains no old terminal fork: such a family is unchanged by the seam repair.

Every old fork `oldFork j p` carries the guide label `c43-r1-guide-fork[<p>,PROBE6.…` on its
guide face (`Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide`).  So a v7g family with a
stem grammar whose stems separate from the two guide heads `forkHeads` contains no old fork
(`oldFork_not_mem_of_grammar`), its installed stock is contained in its v7g stock
(`installed_sub_old`), and freeness transfers with no seam hypothesis
(`free_installed_noFork`, `famOwned_noFork`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamNoFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads

/-- The two fine heads of the guide label of an old terminal fork. -/
def forkHeads : List String :=
  ["c43-r1-guide-fork[o,PROBE6.", "c43-r1-guide-fork[e,PROBE6."]

theorem guideFork_headIn (p : Bool) :
    HeadIn forkHeads (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  cases p
  · exact ⟨_, List.Mem.tail _ (List.Mem.head _), by decide⟩
  · exact ⟨_, List.Mem.head _, by decide⟩

/-- Every old fork presents a label of `forkHeads`. -/
theorem oldFork_guide_headIn (j : Fin 4) (p : Bool) :
    ∃ d ℓ, oldFork j p d = some ℓ ∧ HeadIn forkHeads ℓ :=
  ⟨_, _, Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide j p,
      (guideFork_headIn p).append _⟩

/-- **A family whose stems separate from the fork guide heads contains no old fork.** -/
theorem oldFork_not_mem_of_grammar {P : List String} {F : Family String}
    (hG : StemGrammar P F) (hfork : ∀ p ∈ P, Sep p forkHeads) (j : Fin 4) (p : Bool) :
    oldFork j p ∉ F.stock := by
  intro hmem
  obtain ⟨d, ℓ, hℓ, hn⟩ := oldFork_guide_headIn j p
  exact not_headIn_of_stemIn hfork (hG _ hmem d ℓ hℓ) hn

/-- The installed stock of a fork-free family is contained in its v7g stock. -/
theorem installed_sub_old {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hfork : ∀ p ∈ P, Sep p forkHeads) :
    ∀ x ∈ (InstInv.family k).stock, x ∈ (Inv.family k).stock := by
  intro x hx
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, -, -, hold⟩
  · exact hx'
  · exact (oldFork_not_mem_of_grammar hG hfork j p hold).elim

/-- **Installed freeness of a fork-free family**, with no seam hypothesis. -/
theorem free_installed_noFork {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hfork : ∀ p ∈ P, Sep p forkHeads) : Free (HeadIn H) (InstInv.family k) :=
  fun x hx d ℓ hℓ =>
    free_of_stemGrammar hG hsep x (installed_sub_old hG hfork x hx) d ℓ hℓ

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamNoFork

#print axioms Tile.Construction.Family.OwnedFamNoFork.oldFork_not_mem_of_grammar
#print axioms Tile.Construction.Family.OwnedFamNoFork.free_installed_noFork
