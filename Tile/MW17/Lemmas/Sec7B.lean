/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7A
import Tile.MW17.Definitions.Def_MW17_shape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part B: the retagged translated seed, the system `sys7`, inertness

* `bindingConnected_retag_translate`: the retagged translate of a binding-connected assembly is
  binding-connected for `section7Physics`;
* `sys7 S H v`: the Section 7 system (glue `section7Physics`, inventory `section7Inventory`,
  seed `(retagAssembly H seed).translate v`, temperature one);
* `inert_of_accepted`: from `BoundedSimulation` and an accepted input, `H`'s east glue is inert.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

variable {Label : Type v} [DecidableEq Label]

theorem retagAssembly_apply (H : TTy Label) (a : Raw Label) (p : Pos) :
    retagAssembly H a p = (a p).map (retagTile H) := rfl

theorem mem_retag_support (H : TTy Label) (a : Raw Label) (p : Pos) :
    p ∈ (retagAssembly H a).support ↔ p ∈ a.support := by
  simp only [Configuration.mem_support, retagAssembly_apply]
  cases a p <;> simp

theorem retag_support (H : TTy Label) (a : Raw Label) :
    (retagAssembly H a).support = a.support :=
  Set.ext (mem_retag_support H a)

theorem mem_translate_support {α : Type*} (c : Configuration Pos α) (w p : Pos) :
    p ∈ (c.translate w).support ↔ p - w ∈ c.support := Iff.rfl

theorem translate_apply_add {α : Type*} (c : Configuration Pos α) (w p : Pos) :
    c.translate w (w + p) = c p := by
  have := Configuration.translate_apply w c p
  simpa [Position.translate] using this

theorem translate_finite {α : Type*} {c : Configuration Pos α} (h : c.support.Finite) (w : Pos) :
    (c.translate w).support.Finite := by
  refine (h.image (fun p => w + p)).subset ?_
  intro p hp
  refine ⟨p - w, hp, ?_⟩
  simp

theorem isAssembly_translate {α : Type*} {c : Configuration Pos α} (h : IsAssembly c) (w : Pos) :
    IsAssembly (c.translate w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := h.1
    refine ⟨w + p, ?_⟩
    rw [Configuration.mem_support, translate_apply_add]
    exact hp
  · intro x hx y hy
    have hx0 : x - w ∈ c.support := hx
    have hy0 : y - w ∈ c.support := hy
    have hpath := h.2 hx0 hy0
    have hlift : Relation.ReflTransGen (RestrictedEdge Adjacent (c.translate w).support)
        (w + (x - w)) (w + (y - w)) :=
      Relation.ReflTransGen.lift (fun p => w + p) (fun a b hab => by
        obtain ⟨ha, hb, e, he⟩ := hab
        refine ⟨?_, ?_, e, ?_⟩
        · show w + a - w ∈ c.support
          simpa using ha
        · show w + b - w ∈ c.support
          simpa using hb
        · subst he
          simp only [Position.translate]
          exact add_left_comm w e.step a) _ _ hpath
    simpa using hlift

theorem isAssembly_retag {H : TTy Label} {a : Raw Label} (h : IsAssembly a) :
    IsAssembly (retagAssembly H a) := by
  unfold IsAssembly at *
  rw [retag_support]
  exact h

theorem faceStrength_retag {G : GluePhysics Label} {V : Finset (TTy Label)} {H : TTy Label}
    (hin : Inert G V H) {a : Raw Label} (ha : UsesOnly V a) (f : Face 2) :
    faceStrength (section7Physics G).interactionLaw (retagAssembly H a) f =
      faceStrength G.interactionLaw a f := by
  unfold faceStrength
  simp only [retagAssembly_apply]
  cases h1 : a f.cell with
  | none => simp
  | some σ =>
    cases h2 : a f.neighbor with
    | none => simp
    | some σ' =>
      simp only [Option.map_some]
      exact bondStrength_retag hin (ha _ _ h1) (ha _ _ h2) _

theorem bindingConnected_retag_translate {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} (hin : Inert G V H) {a : Raw Label} (ha : UsesOnly V a)
    (hbc : BindingConnected G.interactionLaw a) (w : Pos) :
    BindingConnected (section7Physics G).interactionLaw ((retagAssembly H a).translate w) := by
  intro x hx y hy
  have hx0 : x - w ∈ a.support := by
    have : x - w ∈ (retagAssembly H a).support := hx
    rwa [retag_support] at this
  have hy0 : y - w ∈ a.support := by
    have : y - w ∈ (retagAssembly H a).support := hy
    rwa [retag_support] at this
  have hpath := hbc hx0 hy0
  have hlift : Relation.ReflTransGen
      (RestrictedEdge (Bonded (section7Physics G).interactionLaw
        ((retagAssembly H a).translate w)) ((retagAssembly H a).translate w).support)
      (w + (x - w)) (w + (y - w)) :=
    Relation.ReflTransGen.lift (fun p => w + p) (fun p q hpq => by
    obtain ⟨hp, hq, f, hc, hn, hpos⟩ := hpq
    refine ⟨?_, ?_, f.translate w, ?_, ?_, ?_⟩
    · rw [mem_translate_support, retag_support]
      simpa using hp
    · rw [mem_translate_support, retag_support]
      simpa using hq
    · rw [Face.translate_cell, hc]
      rfl
    · rw [Face.translate_neighbor, hn]
      rfl
    · unfold PositiveBond at *
      rw [faceStrength_translate, faceStrength_retag hin ha]
      exact hpos) _ _ hpath
  simpa using hlift

/-! ### The Section 7 system -/

/-- The Section 7 system built from a temperature-one system `S` with `H`'s east glue inert. -/
noncomputable def sys7 (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    System 2 (Section7Label Label) where
  glue := section7Physics S.glue
  tileSet := section7Inventory S.tileSet H
  seed := (retagAssembly H S.seed).translate w
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    apply translate_finite
    rw [retag_support]
    exact S.seed_finite
  seed_isAssembly := isAssembly_translate (isAssembly_retag S.seed_isAssembly) w
  seed_usesOnly := by
    intro p tile hp
    have hp' : (S.seed (p - w)).map (retagTile H) = some tile := hp
    cases h : S.seed (p - w) with
    | none => rw [h] at hp'; simp at hp'
    | some σ =>
      rw [h] at hp'
      simp only [Option.map_some, Option.some.injEq] at hp'
      subst hp'
      exact retag_mem_inventory (S.seed_usesOnly _ _ h)
  seed_stable := by
    apply stable_one_of_bindingConnected
    apply bindingConnected_retag_translate hin S.seed_usesOnly
    apply bindingConnected_of_stable_one
    have := S.seed_stable
    rwa [hT] at this

@[simp] theorem sys7_glue (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).glue = section7Physics S.glue := rfl

@[simp] theorem sys7_tileSet (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).tileSet = section7Inventory S.tileSet H := rfl

@[simp] theorem sys7_seed (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).seed = (retagAssembly H S.seed).translate w := rfl

@[simp] theorem sys7_temperature (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).temperature = 1 := rfl

/-! ### Attachment at temperature one -/

theorem enabledAt_of_bond {Lb : Type*} (law : Model.InteractionLaw (GluePort Lb))
    (c : RawAssembly 2 (GluePort Lb)) (p : Pos) (τ : TTy Lb) (hvac : c p = none)
    (e : Direction 2) {nb : TTy Lb} (hnb : c (Position.translate e.step p) = some nb)
    (hb : 0 < bondStrength law τ nb e) : EnabledAt 1 law c p τ := by
  refine (enabledAt_one_iff _ _ _ _).mpr ⟨hvac, e, ?_⟩
  unfold SupportingSide contribution
  rw [hnb]
  exact hb

theorem west_translate_east (p : Pos) :
    Position.translate west.step (Position.translate east.step p) = p := by
  apply pos_ext
  · simp [Position.translate]
  · simp [Position.translate]

/-! ### Inertness from an accepted input -/

theorem inert_of_accepted {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    Inert F.glue F.tileSet H := by
  obtain ⟨x, hx⟩ := haccepts
  obtain ⟨fin, hprod, hterm⟩ := (F.system x).exists_terminalExtension (F.system x).seedState
  obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 fin hprod hterm
  obtain ⟨⟨p, hp⟩, hright⟩ := hiff.mpr hx
  have hright' := hright p hp
  intro σ hσ
  by_contra hne
  have hvac : fin.1 (Position.translate east.step p) = none := by
    by_contra hocc
    have := hright' _ hocc
    simp [Position.translate] at this
  have hb : 0 < bondStrength (F.system x).glue.interactionLaw σ H west := by
    unfold bondStrength
    show 0 < (F.system x).glue.bond (σ west) (H west.opposite)
    rw [F.same_glue, west_opposite, GluePhysics.bond_symmetric]
    exact Nat.pos_of_ne_zero hne
  have hatt : (F.system x).CanAttach fin (Position.translate east.step p) σ := by
    refine ⟨by rw [F.same_tileSet]; exact hσ, ?_⟩
    rw [(F.temperatureOne x)]
    refine enabledAt_of_bond _ _ _ _ hvac west (nb := H) ?_ hb
    rw [west_translate_east]
    exact hp
  exact ((F.system x).terminal_iff_no_canAttach fin).mp hterm _ _ hatt

end Sec7

end MW17
