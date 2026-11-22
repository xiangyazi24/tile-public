/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.Term
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# TERM1 / TERM2 in shape form

`term1` and `term2_no_low_terminal` are `Proofs.term1_terminal_extension_low` and
`Proofs.term2_no_low_terminal` of `lemmas/Term.lean`, with the hypothesis `EquivalentProductions R
..` replaced by `MW17.ShapeFacts S N m`:
* `term1` uses only `hEP.cage` (seed cells lie below `2m`; was `seed_low hcore`);
* `term2_no_low_terminal` uses only `hEP.terminalTop` (was `terminal_sound` + `terminal_full_all` +
  `empty_undefined`).
`shapeFacts_false_of_blocker` is `false_of_equivalentProductions_blocker` on `ShapeFacts`.
-/

namespace MW17.TermShape

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

universe v

set_option linter.unusedVariables false in
/-- **TERM2** (shape form): a producible terminal simulator assembly has a tile at height `≥
10m`. -/
theorem term2_no_low_terminal {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (N : ℕ) (m : ℕ+) (hEP : ShapeFacts S N m)
    (β : S.State) (hβ : S.Producible β) (hterm : S.Terminal β) :
    ∃ p ∈ β.1.support, hHeight m ≤ p 1 := by
  have hocc : OccupiedBlock m β.1 ![(N : ℤ) + 1, 10] := hEP.terminalTop β hβ hterm
  obtain ⟨c, hc, hcβ⟩ := (occupiedBlock_iff_exists_physical β.1 _).mp hocc
  have hcb := congrFun ((mem_cells_iff m _ c).mp hc) 1
  rw [vec2_one] at hcb
  have := le_of_blk_ge (k := 10) (le_of_eq hcb.symm)
  refine ⟨c, hcβ, ?_⟩
  show 10 * scaleInt m ≤ c 1
  linarith

set_option linter.unusedVariables false in
/-- **TERM1** (shape form). -/
theorem term1 {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (hEP : ShapeFacts S N m)
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Producible β ∧ S.Terminal β ∧
      Tile.Configuration.IsSubconfiguration α.1 β.1 ∧ ∀ p ∈ β.1.support, p 1 < hHeight m := by
  classical
  have hh : hHeight m = 10 * scaleInt m := rfl
  have hM := scaleInt_pos m
  obtain ⟨β, hαβ, hterm⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β := System.Produces.trans S hα hαβ
  have hsub : Configuration.IsSubconfiguration α.1 β.1 :=
    System.Produces.isSubconfiguration S hαβ
  refine ⟨β, hβ, hterm, hsub, fun p hp => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have hps : S.seed p = none := by
    by_contra hc
    have := (hEP.cage _ hc).2.2.2
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, hin, n0, hn0, hn0p⟩ :=
    seed_path_in S htemp hβ hp hps
  -- the first tile of the route at height `≥ h`
  have hex : ∃ i, i < H.length ∧ hHeight m ≤ ps H i 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn0
    refine ⟨i, hi, ?_⟩
    rw [ps, tl_eq hi, hn0p]
    exact hge
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ps H j 1 < hHeight m := by
    intro j hj
    have := Nat.find_min hex hj
    have hjl : j < H.length := by omega
    by_contra hc
    exact this ⟨hjl, not_lt.mp hc⟩
  generalize Nat.find hex = i at hspec hmin
  obtain ⟨hiH, hyi⟩ := hspec
  -- that tile has height exactly `h`
  have hroot_low : root.1 1 < 2 * scaleInt m := (hEP.cage _
      (show S.seed root.1 ≠ none by rw [hroot]; simp)).2.2.2
  have hyeq : ps H i 1 = hHeight m := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hstep : PositiveRouteStep S.glue.interactionLaw root (tl H 0) := by
        cases H with
        | nil => simp at hiH
        | cons a rest =>
            cases hch with
            | cons hs _ => exact hs
      have hy0 : hHeight m ≤ (tl H 0).1 1 := hyi
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H 0).1 1 = _
          omega
    · have hstep := plp_step hch (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hstep
      have hprev := hmin (i - 1) (by omega)
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H i).1 1 = _
          have : (tl H (i - 1)).1 1 < hHeight m := hprev
          have : hHeight m ≤ (tl H i).1 1 := hyi
          omega
  -- the cut route is h-successful
  set P := H.take (i + 1) with hP
  have hPlen : P.length = i + 1 := by rw [hP, List.length_take]; omega
  have hPsub : P.Sublist H := List.take_sublist _ _
  have hPnd : (P.map Prod.fst).Nodup := hnd.sublist (hPsub.map _)
  have hPch : PositiveLabeledPath S.glue.interactionLaw root P := plp_take hch _
  have hHS : HSuccessful S m P := by
    refine ⟨⟨⟨fun j hj => plp_step hPch j hj, fun a b ha hb hab => ps_inj hPnd ha hb hab⟩,
      ?_, fun a ha => hvac a (hPsub.subset ha), ?_, fun a ha => hinv a (hPsub.subset ha)⟩, ?_⟩
    · intro h
      rw [h] at hPlen
      simp at hPlen
    · rcases hPc : P with _ | ⟨a, rest⟩
      · rw [hPc] at hPlen
        simp at hPlen
      · rw [hPc] at hPch
        cases hPch with
        | cons hs _ => exact ⟨root.1, root.2, hroot, hs⟩
    · intro j hj
      rw [hPlen] at hj
      have hpj : ps P j = ps H j := by
        show (tl P j).1 = (tl H j).1
        rw [hP, tl_take (by omega) (by omega)]
      rw [hpj, hPlen]
      constructor
      · intro hjy
        by_contra hne
        have := hmin j (by omega)
        omega
      · intro hji
        obtain rfl : j = i := by omega
        exact hyeq
  -- its tiles are tiles of `β ⊇ α`, so it does not conflict with `α`
  obtain ⟨a, ha, t, hαa, hne⟩ := hblock P hHS
  have h1 := hsub a.1 t hαa
  rw [hin a (hPsub.subset ha)] at h1
  exact hne (Option.some.inj h1).symm


/-- Reduction of CAP-A to GB4 on `ShapeFacts`. -/
theorem shapeFacts_false_of_blocker {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (hEP : ShapeFacts S N m)
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    False := by
  obtain ⟨β, hβ, hterm, _hsub, hbelow⟩ := term1 S htemp N m hEP α hα hlow hblock
  obtain ⟨p, hp, hge⟩ := term2_no_low_terminal S N m hEP β hβ hterm
  exact (not_lt_of_ge hge) (hbelow p hp)

end MW17.TermShape
