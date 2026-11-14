/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.M2Core
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Ambient replay with equal-resident skips and the first unlike old resident

This is conditional *source mechanics*, not a construction of the central
MW17 blocker.  The entire existing legal ambient state beta is retained.

Given an actual full-typed positive route parent :: tail, a present parent,
inventory membership for all requested tail tiles, temperature one, and
NoDup of ALL positions of parent :: tail, consume the maximal accepted of tail:

* vacant requested position: one genuine temperature-one source birth;
* occupied by the requested complete type: an equal old-resident skip;
* occupied by a different complete type: stop, without overwriting.

The first unlike stopper is shown to have existed in the ORIGINAL beta,
not to have been introduced by an earlier replay step.  The exact result
is MW17.grow beta.1 accepted: its equal writes only express identical raw
values and do NOT claim that a skip was a legal placement step.

No source simulator, whole seed, target, R, N, m, Core, or Alive quantifier
is changed here.  In particular this result alone gives no P-blocker.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

variable {Label : Type v} [DecidableEq Label]

/-- A write of the very same complete tile type is a pointwise identity.
    This is a RAW configuration equation, not a one-cell source birth. -/
theorem ambient_place_equal
    (c : RawAssembly 2 (GluePort Label)) (node : PTile Label)
    (hvalue : c node.1 = some node.2) :
    c.place node.1 node.2 = c := by
  funext p
  by_cases hp : p = node.1
  · subst p
    rw [Configuration.place_same, hvalue]
  · exact Configuration.place_of_ne c node.2 hp

variable (S : System 2 Label)

/-- Replay a maximal route accepted into an arbitrary current legal state.

The tail is split at its first request with an unlike old resident.
Every accepted request is realized in the returned state.  If there is a
stopping request, its unlike tile was already present in the INITIAL beta.

No all-tail-vacancy hypothesis is assumed.  No new tile is placed at an
occupied cell.  All branch decisions inspect complete tile types.
-/
theorem ambient_replay_until_unlike
    (htemp : S.TemperatureOne)
    (beta : S.State)
    (parent : PTile Label) (tail : List (PTile Label))
    (hparent : beta.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hunique : ((parent :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet) :
    ∃ (accepted suffix : List (PTile Label)) (before : S.State),
      tail = accepted ++ suffix ∧
      S.FiniteProduces beta before ∧
      before.1 = grow beta.1 accepted ∧
      (∀ node ∈ accepted, before.1 node.1 = some node.2) ∧
      (suffix = [] ∨
        ∃ (bad : PTile Label) (rest : List (PTile Label))
          (old : TileType 2 (GluePort Label)),
          suffix = bad :: rest ∧
          before.1 bad.1 = some old ∧
          beta.1 bad.1 = some old ∧
          old ≠ bad.2) := by
  induction tail generalizing beta parent with
  | nil =>
      refine ⟨[], [], beta, by simp, Relation.ReflTransGen.refl,
        rfl, ?_, Or.inl rfl⟩
      simp
  | cons child rest ih =>
      cases hchain with
      | cons hroute hrest =>
          -- Position simplicity of the ENTIRE parent :: tail is preserved
          -- for the recursive child :: rest route.
          have hnodupTail : ((child :: rest).map Prod.fst).Nodup := by
            have hfull :
                (parent.1 :: (child :: rest).map Prod.fst).Nodup := by
              simpa only [List.map_cons] using hunique
            exact (List.nodup_cons.mp hfull).2
          have hchildNotRest : child.1 ∉ rest.map Prod.fst := by
            have hcons :
                (child.1 :: rest.map Prod.fst).Nodup := by
              simpa only [List.map_cons] using hnodupTail
            exact (List.nodup_cons.mp hcons).1
          have hchildInv : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hrestInv : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          cases hcell : beta.1 child.1 with
          | none =>
              -- A genuinely vacant request: the actual parent has
              -- its complete type, the actual oriented bond is positive,
              -- and the new tile belongs to the unchanged inventory.
              have hattach : S.CanAttach beta child.1 child.2 :=
                System.CanAttach.of_positiveRouteStep S htemp beta
                  hparent hchildInv hcell hroute
              let next : S.State :=
                S.attachState beta child.1 child.2 hattach
              have hstep : S.OneStep beta next :=
                S.canAttach_oneStep beta child.1 child.2 hattach
              have hnextAt :
                  next.1 child.1 = some child.2 := by
                rw [show next.1 = beta.1.place child.1 child.2 from
                  S.attachState_val beta child.1 child.2 hattach]
                exact Configuration.place_same beta.1 child.1 child.2
              obtain ⟨accepted, suffix, before, hsplit,
                  hproduce, hraw, hplaced, hstop⟩ :=
                ih next child hnextAt hrest hnodupTail hrestInv
              refine ⟨child :: accepted, suffix, before, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [hsplit]
              · exact (Relation.ReflTransGen.single hstep).trans hproduce
              · calc
                  before.1 = grow next.1 accepted := hraw
                  _ = grow (beta.1.place child.1 child.2) accepted := by
                    rw [show next.1 = beta.1.place child.1 child.2 from
                      S.attachState_val beta child.1 child.2 hattach]
                  _ = grow beta.1 (child :: accepted) := rfl
              · intro node hnode
                rcases List.mem_cons.mp hnode with heq | hmem
                · subst node
                  exact (hproduce.isSubconfiguration S)
                    child.1 child.2 hnextAt
                · exact hplaced node hmem
              · rcases hstop with hdone |
                    ⟨bad, more, old, hsuffix, hbeforeOld,
                      hnextOld, hne⟩
                · exact Or.inl hdone
                · -- If recursion stops, the bad request belongs to
                  -- rest and cannot be the tile born at child.
                  have hbadRest : bad ∈ rest := by
                    rw [hsplit, hsuffix]
                    simp
                  have hbadNe : bad.1 ≠ child.1 := by
                    intro heq
                    exact hchildNotRest
                      (List.mem_map.mpr ⟨bad, hbadRest, heq⟩)
                  have hnextOff :
                      next.1 bad.1 = beta.1 bad.1 := by
                    rw [show next.1 = beta.1.place child.1 child.2 from
                      S.attachState_val beta child.1 child.2 hattach]
                    exact Configuration.place_of_ne
                      beta.1 child.2 hbadNe
                  have hbetaOld : beta.1 bad.1 = some old :=
                    hnextOff.symm.trans hnextOld
                  exact Or.inr
                    ⟨bad, more, old, hsuffix,
                      hbeforeOld, hbetaOld, hne⟩
          | some old =>
              by_cases hequal : old = child.2
              · -- The already occupied cell holds the EXACT requested
                -- complete type.  It is a skip, not a birth.
                have hchildAt :
                    beta.1 child.1 = some child.2 := by
                  simpa [hequal] using hcell
                have hskip :
                    beta.1.place child.1 child.2 = beta.1 :=
                  ambient_place_equal beta.1 child hchildAt
                obtain ⟨accepted, suffix, before, hsplit,
                    hproduce, hraw, hplaced, hstop⟩ :=
                  ih beta child hchildAt hrest hnodupTail hrestInv
                refine ⟨child :: accepted, suffix, before,
                  ?_, hproduce, ?_, ?_, hstop⟩
                · simpa [hsplit]
                · calc
                    before.1 = grow beta.1 accepted := hraw
                    _ = grow (beta.1.place child.1 child.2)
                        accepted := by rw [hskip]
                    _ = grow beta.1 (child :: accepted) := rfl
                · intro node hnode
                  rcases List.mem_cons.mp hnode with heq | hmem
                  · subst node
                    exact (hproduce.isSubconfiguration S)
                      child.1 child.2 hchildAt
                  · exact hplaced node hmem
              · -- FIRST unlike resident.  Do not place/overwrite.
                -- It is an occupant of the current beta itself.
                refine ⟨[], child :: rest, beta, by simp,
                  Relation.ReflTransGen.refl, rfl, ?_, Or.inr ?_⟩
                · simp
                · exact ⟨child, rest, old, rfl,
                    hcell, hcell, hequal⟩

/-- If every requested tile is compatible with the initial whole ambient
    state, the stop branch is impossible.  Equal residents are skipped,
    all missing tiles attach, and every original ambient value is preserved. -/
theorem ambient_replay_if_compatible
    (htemp : S.TemperatureOne)
    (beta : S.State)
    (parent : PTile Label) (tail : List (PTile Label))
    (hparent : beta.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hunique : ((parent :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hcompatible : ∀ node ∈ tail, ∀ old,
      beta.1 node.1 = some old → old = node.2) :
    ∃ finish : S.State,
      S.FiniteProduces beta finish ∧
      finish.1 = grow beta.1 tail ∧
      (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
      Configuration.IsSubconfiguration beta.1 finish.1 ∧
      (∀ p, p ∉ tail.map Prod.fst →
        finish.1 p = beta.1 p) := by
  obtain ⟨accepted, suffix, before, hsplit, hproduce,
      hraw, hplaced, hstatus⟩ :=
    ambient_replay_until_unlike S htemp beta parent tail
      hparent hchain hunique hinventory
  have hdone : suffix = [] := by
    rcases hstatus with hnil |
        ⟨bad, more, old, hsuffix, _hbefore, hbetaOld, hne⟩
    · exact hnil
    · have hbadInTail : bad ∈ tail := by
        rw [hsplit, hsuffix]
        simp
      exact False.elim
        (hne (hcompatible bad hbadInTail old hbetaOld))
  have hfull : tail = accepted := by
    simpa [hdone] using hsplit
  refine ⟨before, hproduce, ?_, ?_,
    hproduce.isSubconfiguration S, ?_⟩
  · simpa [hfull] using hraw
  · intro node hnode
    exact hplaced node (by simpa [hfull] using hnode)
  · intro p hp
    rw [hraw]
    have hpPrefix : p ∉ accepted.map Prod.fst := by
      simpa [hfull] using hp
    exact grow_of_not_mem hpPrefix

end MW17

#print axioms MW17.ambient_place_equal
#print axioms MW17.ambient_replay_until_unlike
#print axioms MW17.ambient_replay_if_compatible
