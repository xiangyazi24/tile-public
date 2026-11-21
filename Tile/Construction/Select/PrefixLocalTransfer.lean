/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PrefixLocal
public import Tile.Construction.Select.Transfer

@[expose] public section


/-!
# Moving the local prefix-effect check to a sibling table

`prefixLocalCheck` (`Tile.Construction.Select.PrefixLocal`) runs `checkPlans` from the SELECT start
and from every SELECT code; each run reads the table only through the options and
the activity of the states it reaches.  Two tables that agree outside a set `R`
of states (`Data.TablesAgree`, `Tile.Construction.Select.Transfer`) have the same options and
activity outside `R`, and the options of a state outside `R` lead outside `R`;
so every run from outside `R` is the same in both (`runCheck_congr`), and the
whole check is the same when the codes and the start lie outside `R`
(`prefixLocalCheck_transfer`).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.TraceTable (recTree optsT TreeOK optsT_eq keyT_eq)

/-- **A run from states outside `R` reads the table only outside `R`.** -/
theorem runCheck_congr {R : List ℕ} {opts opts' : ℕ → Bool → List (Bool × ℕ)}
    {active active' : ℕ → Bool}
    (hopts : ∀ s, R.contains s = false → ∀ b, opts s b = opts' s b)
    (hact : ∀ s, R.contains s = false → active s = active' s)
    (htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ opts s b, R.contains o.2 = false)
    (edge : ℕ → Bool → Bool → ℕ → Bool) :
    ∀ (input : List Bool) (ps : Plans) (nodes : List Node),
      (∀ n ∈ nodes, R.contains n.1 = false) →
      runCheck opts active edge ps input nodes = runCheck opts' active' edge ps input nodes
  | [], ps, nodes, _ => by simp only [runCheck]
  | b :: bs, ps, nodes, hn => by
      have hloc : nodes.all (localB opts active ps edge bs.isEmpty b) =
          nodes.all (localB opts' active' ps edge bs.isEmpty b) :=
        Data.all_congr_mem fun n hn' => by
          unfold localB
          rw [hact n.1 (hn n hn'), hopts n.1 (hn n hn') b]
      have hnext : nextLevel opts ps edge bs.isEmpty b nodes =
          nextLevel opts' ps edge bs.isEmpty b nodes := by
        unfold nextLevel
        congr 1
        apply List.flatMap_congr
        intro n hn'
        simp only [hopts n.1 (hn n hn') b]
      have hgood : ∀ n' ∈ nextLevel opts ps edge bs.isEmpty b nodes, R.contains n'.1 = false := by
        intro n' hn'
        rw [nextLevel, List.mem_eraseDups, List.mem_flatMap] at hn'
        obtain ⟨n, hn1, hn2⟩ := hn'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn2
        exact htgt n.1 (hn n hn1) b o ho
      simp only [runCheck]
      rw [hloc, ← hnext, runCheck_congr hopts hact htgt edge bs (tails ps) _ hgood]

/-- **The local check moves to a table that agrees outside `R`**, when the SELECT codes
and start lie outside `R`. -/
theorem prefixLocalCheck_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) (hD : TreeOK D) (hE : TreeOK E) {ct : SelCode} {start : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true) (hs : R.contains start = false) :
    prefixLocalCheck D ct start = prefixLocalCheck E ct start := by
  have hopts : ∀ s, R.contains s = false → ∀ b,
      optsT (recTree D) s b = optsT (recTree E) s b := by
    intro s hs' b
    rw [optsT_eq D hD, optsT_eq E hE]
    exact h.opts s hs' b
  have hact : ∀ s, R.contains s = false →
      activeT D (recTree D) s = activeT E (recTree E) s := by
    intro s _
    unfold activeT
    rw [keyT_eq D hD, keyT_eq E hE, hn, h.keyOf_eq]
  have htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ optsT (recTree D) s b,
      R.contains o.2 = false := by
    intro s hs' b o ho
    rw [optsT_eq D hD] at ho
    exact h.targets s hs' b o ho
  have hcp : ∀ s, R.contains s = false → ∀ (ps : Plans) (input : List Bool),
      checkPlans (optsT (recTree D)) (activeT D (recTree D)) namedTakeB ps s input =
        checkPlans (optsT (recTree E)) (activeT E (recTree E)) namedTakeB ps s input := by
    intro s hs' ps input
    exact runCheck_congr hopts hact htgt namedTakeB input ps [initial ps s] fun n hn' => by
      rw [List.mem_singleton] at hn'
      subst hn'
      exact hs'
  have hx : ∀ x ∈ ct, R.contains x.2 = false := fun x hx' => Data.out_of_all hc hx'
  unfold prefixLocalCheck
  dsimp only
  rw [hcp start hs]
  -- `congrArg₂` instead of `congr 1`: the conjuncts are closed by rewriting, not by a
  -- definitional-unfolding `rfl` attempt on the two different tables.
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
  · exact Data.all_congr_mem fun x hx' => Data.all_congr_mem fun s _ => by
      rw [hcp x.2 (hx x hx')]
  · exact Data.all_congr_mem fun x hx' => by rw [hcp x.2 (hx x hx')]

end Tile.Construction.Select.PrefixLocal

#print axioms Tile.Construction.Select.PrefixLocal.prefixLocalCheck_transfer
