/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamHeads
import Tile.Section4.U4.P5SeamF0GuideFree

/-!
# Installed families without an old fork: freeness without a seam condition

`OwnedCore.free_installed_of_old` asks that the seam labels
`c43-r1-reset-start[<p>,terminal]#side<s>@F2` be outside the namespace.  That fails for a
namespace containing the PROBE reset-terminal labels (the tail consumer).  It is not needed for
a family that contains no old terminal fork: such a family is unchanged by the seam repair.

Every old fork `oldFork j p` carries the guide label `c43-r1-guide-fork[<p>,PROBE6.…` on its
guide face (`P5SeamF0GuideFree.oldFork_guide`).  So a v7g family with a stem grammar whose stems
separate from the two guide heads `forkHeads` contains no old fork
(`oldFork_not_mem_of_grammar`), its installed stock is contained in its v7g stock
(`installed_sub_old`), and freeness transfers with no seam hypothesis
(`free_installed_noFork`, `famOwned_noFork`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamNoFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.P5ForkReplacementDesign
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads

/-- The two fine heads of the guide label of an old terminal fork. -/
def forkHeads : List String :=
  ["c43-r1-guide-fork[o,PROBE6.", "c43-r1-guide-fork[e,PROBE6."]

theorem guideFork_headIn (p : Bool) :
    HeadIn forkHeads (Race55Source.baseSpell (.guideFork p)) := by
  cases p
  · exact ⟨_, List.Mem.tail _ (List.Mem.head _), by decide⟩
  · exact ⟨_, List.Mem.head _, by decide⟩

/-- Every old fork presents a label of `forkHeads`. -/
theorem oldFork_guide_headIn (j : Fin 4) (p : Bool) :
    ∃ d ℓ, oldFork j p d = some ℓ ∧ HeadIn forkHeads ℓ :=
  ⟨_, _, P5SeamF0GuideFree.oldFork_guide j p, (guideFork_headIn p).append _⟩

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
  rcases Tile.Section4.Round3.R5ExemptWorld.mem_installed_family_cases hx with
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

/-- **The per-family receiver law of a fork-free family from its v7g stem grammar**, for any
source presenting only labels of `HeadIn H` on the non-exempt faces of its domain. -/
theorem famOwned_noFork {H P : List String} {S : System 3 La}
    {f : PhysicalTile 3 La → PhysicalTile 3 String} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn H) f σ Dom X) {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hfork : ∀ p ∈ P, Sep p forkHeads) : FamOwned S f σ Dom X k :=
  famOwned_of_free hP (free_installed_noFork hG hsep hfork)

omit [DecidableEq La] in
/-- A source presenting a smaller namespace presents every larger one. -/
theorem presents_mono {H H' : List String} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop} (h : Presents (HeadIn H) f σ Dom X)
    (hs : ∀ p ∈ H, p ∈ H') : Presents (HeadIn H') f σ Dom X :=
  fun u hu e he ℓ hℓ => headIn_mono (h u hu e he ℓ hℓ) hs

end Tile.Section4.Round3.OwnedFamNoFork

#print axioms Tile.Section4.Round3.OwnedFamNoFork.oldFork_not_mem_of_grammar
#print axioms Tile.Section4.Round3.OwnedFamNoFork.free_installed_noFork
#print axioms Tile.Section4.Round3.OwnedFamNoFork.famOwned_noFork
