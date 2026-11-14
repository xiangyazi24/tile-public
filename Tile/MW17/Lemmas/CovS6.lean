/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.GrowsProduced
import Tile.ATAM.Paths.Compatible
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

/-! ## Section 6: the blocking assemblies `α_n` are producible -/

/-- Union of two raw assemblies (first operand wins on overlap); for compatible assemblies this is
`Configuration.join`. -/
def unionCfg {Label : Type v} (a b : RawAssembly 2 (GluePort Label)) : RawAssembly 2 (GluePort Label) :=
  fun p => match a p with
    | some x => some x
    | none => b p

theorem takeWhile_longest {γ : Type*} (p : γ → Bool) :
    ∀ (E G : List γ), G <+: E → (∀ x ∈ G, p x = true) → G <+: E.takeWhile p := by
  intro E
  induction E with
  | nil => intro G h _; simpa using h
  | cons a E ih =>
    intro G hG hall
    cases G with
    | nil => exact List.nil_prefix
    | cons g G =>
      obtain ⟨rfl, hG'⟩ := List.cons_prefix_cons.mp hG
      have ha : p g = true := hall g (by simp)
      rw [List.takeWhile_cons_of_pos ha]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih G hG' (fun x hx => hall x (by simp [hx]))⟩


/-- `Paths.compatiblePrefix α E` is the **longest** prefix of `E` all of whose nodes agree with `α`. -/
theorem compatiblePrefix_longest {Label : Type*} {d : ℕ}
    (α : Configuration (Position d) (TileType d (GluePort Label)))
    (E G : Paths.TypedWord d (GluePort Label)) (hG : G <+: E)
    (hag : Paths.TypedWord.CompatibleWith α G) : G <+: Paths.compatiblePrefix α E :=
  takeWhile_longest _ E G hG (fun n hn => by simpa using hag n hn)


/-- **The path blocking assemblies of Section 6.** `α_0 = σ ∪ asm(F⁰)` and
`α_{n+1} = α_n ∪ asm(F^{n+1})`, i.e. `α_n = σ ∪ ⋃_{k ≤ n} asm(F^k)`. -/
noncomputable def blockAlpha {Label : Type v} [DecidableEq Label] (S : System 2 Label) (F : ℕ → List (PTile Label)) :
    ℕ → RawAssembly 2 (GluePort Label)
  | 0 => unionCfg S.seed (Paths.TypedWord.asm (F 0))
  | n + 1 => unionCfg (blockAlpha S F n) (Paths.TypedWord.asm (F (n + 1)))

/-- **MW17 Section 6, Claim: for all `n ≥ 0`, `α_n ∈ A[U]`.**  Here `E k` is the path
`P^k_{0..k_k} D^k_{0..|D^k|-2}` (a producible path of `U`, Lemma 5.10), `F⁰ = E⁰`, and for `k ≥ 1`,
`F^k = α_{k-1} E^k` is the longest prefix of `E^k` that can grow from `α_{k-1}` (a prefix all of whose
nodes agree with `α_{k-1}` -- vacant or already present with the same tile type; `Paths.compatiblePrefix`
scans `E^k` and stops before the first occupied disagreement).  Then every `α_n` is a producible
assembly of `U`. -/
theorem section6_alpha_producible {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (E F : ℕ → List (PTile Label))
    (hE : ∀ n, GrowsFrom S S.seedState (E n))
    (hF0 : F 0 = E 0)
    (hF : ∀ n, F (n + 1) = Paths.compatiblePrefix (blockAlpha S F n) (E (n + 1))) :
    ∀ n, S.RawProducible (blockAlpha S F n) := by
  intro n
  induction n with
  | zero =>
    have hseed : S.Producible S.seedState := S.seed_produces_self
    obtain ⟨β, hβ, hplaced, hoff⟩ := GrowsProduced.growsFrom_producible S htemp hseed (hE 0)
    refine ⟨β, hβ, ?_⟩
    funext p
    show β.1 p = unionCfg S.seed (Paths.TypedWord.asm (F 0)) p
    rw [hF0]
    have hnd := GrowsProduced.nodup_positions (hE 0).1
    by_cases hp : p ∈ Paths.TypedWord.positions (E 0)
    · obtain ⟨a, ha, rfl⟩ := Paths.TypedWord.mem_positions.mp hp
      have h1 : S.seed a.1 = none := (hE 0).2.2.1 a ha
      have h2 := Paths.TypedWord.asm_of_mem hnd ha
      show β.1 a.1 = unionCfg S.seed (Paths.TypedWord.asm (E 0)) a.1
      unfold unionCfg
      rw [h1]
      show β.1 a.1 = _
      rw [hplaced a ha]
      exact h2.symm
    · have h1 : Paths.TypedWord.asm (E 0) p = none := (Paths.TypedWord.asm_eq_none_iff _ _).mpr hp
      have h2 : β.1 p = S.seedState.1 p := hoff p (by simpa [Paths.TypedWord.positions] using hp)
      show β.1 p = unionCfg S.seed (Paths.TypedWord.asm (E 0)) p
      unfold unionCfg
      rw [h1]
      rw [h2]
      show S.seed p = _
      cases S.seed p <;> rfl
  | succ n ih =>
    obtain ⟨β, hβ, hβeq⟩ := ih
    obtain ⟨q, t, hqt, hint⟩ := (hE (n + 1)).2.2.2.1
    have hsub := System.Produces.isSubconfiguration S hβ
    have hpar : β.1 q = some t := hsub q t hqt
    have hstep : PositiveRouteStep S.glue.interactionLaw (q, t)
        (GrowsProduced.toTypedPath S (E (n + 1)) (hE (n + 1)).1 (hE (n + 1)).2.1).head := by
      rw [GrowsProduced.toTypedPath_head]; exact hint
    obtain ⟨-, -, -, -, β', hrun, hfin, ⟨hc, hjoin⟩, -, -, -⟩ :=
      Paths.compatiblePrefix_replay S htemp β (q, t)
        (GrowsProduced.toTypedPath S (E (n + 1)) (hE (n + 1)).1 (hE (n + 1)).2.1) hpar hstep
        (fun a ha => (hE (n + 1)).2.2.2.2 a ha)
    refine ⟨β', System.Produces.trans S hβ (System.FiniteProduces.toProduces S hfin), ?_⟩
    rw [hjoin, blockAlpha, hF n, ← hβeq]
    simp only [GrowsProduced.toTypedPath_nodes]
    funext p
    unfold Configuration.join unionCfg
    cases β.1 p <;> rfl

end MW17
