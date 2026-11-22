/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamHeads
import Tile.Construction.Family.CodebookPremisesProved

/-!
# Stem grammar of CBP (owned law, group C)

Every installed CBP face is a framed station spelling
(`Tile.Construction.Family.SelectSpelling.spell`) or a keyed route spelling
(`Tile.Construction.Family.SelectKeyedRoute.spell`).

* Station branch: by the proved codebook certificate
  `Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced`, a side-zero entry is
  `c43-r1-BF0:`- or `c43-r1-FUP0:`-prefixed or one of the two LFT handoff literals
  `c43-r1-north[north17[base,lo[<p>,<p>:kLFT1.H,3]]]`; the side rename keeps the stems
  `c43-r1-B` / `c43-r1-F` and fixes the two literals.  The certificate suffices: no further
  codebook fact is used.
* Route branch: `c43-r1-BF<s>:…`, `c43-r1-FUP<s>:…`, or the `bterm` launch, which is again an
  LFT handoff literal.

This is the stem port of `Tile.Construction.Seed.RootedNative.cbp_foreign`.  The LFT handoff literal
has parity `o` and name `LFT1`, not `Q6SER`: it separates from the fine odd heads (and only from
fine ones).  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamCbp

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Seed.RootedNative
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads

/-- Stems of the CBP labels. -/
def cbpStems : List String :=
  ["c43-r1-B", "c43-r1-F", "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]", "~CBP-invalid:"]

abbrev SC (l : String) : Prop := StemIn cbpStems l

theorem stemIn_of_any {P : List String} {ℓ : String}
    (h : (P.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn P ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

/-- Two replacements whose patterns cannot start inside a stem literal keep it. -/
theorem lit_two_replace' {P : List String} (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "")
    (hp2 : p2 ≠ "") (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : L ∈ P) :
    StemIn P ((L.replace p1 r1).replace p2 r2) := by
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [String.append_empty] at e1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, hL, t2, rfl⟩

/-- The side rename keeps a CBP stem on every CBP-native codebook entry. -/
theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    SC (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact stemIn_head t2 rfl
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact stemIn_tail (stemIn_head _ rfl)
  all_goals
    exact lit_two_replace' _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid-code fallback keeps its `~` stem under the side rename. -/
theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    SC (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, by decide, t2, rfl⟩

/-- **Station branch.** -/
theorem cbp_spell_stem (d : Fin 4) (l : Bool × Tile.Construction.Select.Select.Label) :
    SC (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x =>
    exact cbp_sideSpell_stem d x
      (cbp_native_class Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced l.1
          l.2 x h)

/-- **Route branch** (`Tile.Construction.Family.SelectKeyedRoute.baseAllows`). -/
theorem cbp_route_stem (side : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e l) : SC l := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  have hMergeFUP : ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" := by decide
  have hB : ("c43-r1-BF" : String) = "c43-r1-B" ++ "F" := by decide
  have hF : ("c43-r1-FUP" : String) = "c43-r1-F" ++ "UP" := by decide
  obtain ⟨parity, key, p, _, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    unfold Tile.Construction.Family.SelectKeyedRoute.spell at hl
    cases key with
    | align =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hB, String.append_assoc] at hl'
      exact stemIn_head _ hl'
    | pace =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hB, String.append_assoc] at hl'
      exact stemIn_head _ hl'
    | fup =>
      have hl' : l = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeFUP]
        simp [String.append_assoc]
      rw [hF, String.append_assoc] at hl'
      exact stemIn_tail (stemIn_head _ hl')
    | bterm =>
      have hl' : l = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl']
      cases parity <;> exact stemIn_of_any (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hB, String.append_assoc] at hl'
    exact stemIn_head _ hl'

/-- **CBP**: every face label has a stem of `cbpStems`. -/
theorem cbp_grammar (side : Fin 4) : StemGrammar cbpStems (Inv.family (.cbp side)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  apply stemIn_frame
  rcases hs with ⟨_, g, _, rfl⟩ | hs
  · exact cbp_spell_stem side g
  · exact cbp_route_stem side _ s hs

theorem cbp_sep_odd : ∀ p ∈ cbpStems, Sep p HOdd := by decide

end Tile.Construction.Family.OwnedFamCbp

#print axioms Tile.Construction.Family.OwnedFamCbp.cbp_grammar
#print axioms Tile.Construction.Family.OwnedFamCbp.cbp_sep_odd
