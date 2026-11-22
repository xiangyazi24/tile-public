/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.SKey
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.TypedToList
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Replay over a low produced assembly

For the Section 6 argument of MW17 Theorem 6.1: `replay_ok` shows that replaying a grown path `E`
that is nowhere h-successful over a low producible state `α` of a temperature-one system gives a
producible state `β = replayAsm α E`, again low.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `Profile.replayed` and PATH3's `compatiblePrefix` perform the same scan.
The former writes agreement as `none ∨ some a.2`; the latter writes it as
`TypedWord.AgreesWith`. -/
private theorem replayed_eq_compatiblePrefix
    (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    replayed α E = compatiblePrefix α E := by
  classical
  unfold replayed compatiblePrefix
  apply congrArg (fun p : PTile Label → Bool => E.takeWhile p)
  funext a
  cases h : α a.1 with
  | none =>
      simp [TypedWord.AgreesWith, h]
  | some t =>
      by_cases ht : t = a.2
      · subst t
        simp [TypedWord.AgreesWith, h]
      · simp [TypedWord.AgreesWith, h, ht]

/-- REPLAY: replaying a low grown path over a low producible state produces
exactly `replayAsm`, and the resulting state remains low. -/
theorem replay_ok {S : System 2 Label} (htemp : S.TemperatureOne) {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {α : S.State} (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 < hHeight m)
    {E : List (PTile Label)} (hE : GrowsFrom S S.seedState E)
    (hElow : NowhereHSuccessful m E) :
    ∃ β : S.State, S.Producible β ∧ β.1 = replayAsm α.1 E ∧
      ∀ p ∈ β.1.support, p 1 < hHeight m := by
  classical
  have hα' : S.Produces S.seedState α := hα

  -- The seed anchor of `E` is still present in every produced extension `α`.
  obtain ⟨parent, hanch⟩ :=
    GrowsProduced.anchored_of_growsFrom hE
  have hseedα :
      Configuration.IsSubconfiguration S.seedState.1 α.1 :=
    System.Produces.isSubconfiguration S hα'
  have hparentα : α.1 parent.1 = some parent.2 :=
    hseedα parent.1 parent.2 hanch.parent_occupied

  -- PATH3 performs the scan, skipping agreeing occupied cells and attaching
  -- exactly the vacant cells, and identifies the final raw assembly as the
  -- compatible left-biased union.
  rcases compatiblePrefix_replay S htemp α parent
      (GrowsProduced.toTypedPath S E hE.1 hE.2.1)
      hparentα hanch.parent_step hanch.inventory with
    ⟨_, _, _, _, β, _, hfin, hjoin, _, _, _⟩
  rcases hjoin with ⟨hc, hβjoin⟩

  have hβprod : S.Producible β :=
    System.Produces.trans S hα' (hfin.toProduces S)

  have hrep : compatiblePrefix α.1 E = replayed α.1 E :=
    (replayed_eq_compatiblePrefix α.1 E).symm
  have hβraw : β.1 = replayAsm α.1 E := by
    calc
      β.1 =
          Configuration.join α.1
            (TypedWord.asm (compatiblePrefix α.1 E)) hc := hβjoin
      _ = replayAsm α.1 E := by
        funext p
        rcases hh : α.1 p with _ | x <;>
          simp only [Configuration.join, replayAsm, hh, hrep]

  have hEbelow : ∀ i, i < E.length → ps E i 1 < hHeight m :=
    SPrep.grows_low hbelow hE hElow

  refine ⟨β, hβprod, hβraw, ?_⟩
  intro p hp
  change β.1 p ≠ none at hp
  rw [hβraw] at hp
  cases hαp : α.1 p with
  | none =>
      -- A new occupied cell is supplied by the replayed prefix.  Read its
      -- node back from `asm`, move it through the prefix inclusion into `E`,
      -- and use the height bound on the grown path.
      have hasm : TypedWord.asm (replayed α.1 E) p ≠ none := by
        simpa [replayAsm, hαp] using hp
      cases hval : TypedWord.asm (replayed α.1 E) p with
      | none =>
          exact (hasm hval).elim
      | some t =>
          have hmemF : (p, t) ∈ replayed α.1 E :=
            TypedWord.mem_of_asm_eq_some hval
          have hmemE : (p, t) ∈ E :=
            (replayed_prefix α.1 E).subset hmemF
          rw [List.mem_iff_getElem] at hmemE
          rcases hmemE with ⟨i, hi, hit⟩
          have hpos : ps E i = p := by
            unfold ps
            rw [GrowsProduced.tl_eq_getElem E hi, hit]
          rw [← hpos]
          exact hEbelow i hi
  | some t =>
      -- An old occupied cell is unchanged by the left-biased replay union.
      apply hlow p
      change α.1 p ≠ none
      simp [hαp]

end MW17.LemmaTN
