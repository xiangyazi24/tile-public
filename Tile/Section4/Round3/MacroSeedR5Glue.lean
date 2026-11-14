/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedCertificate
public import Tile.ATAM.QuarterTurn

@[expose] public section


/-!
# P13: gluing finite seed pieces (sub-manifests, rigid motion, relabelling)

Generic tools for the R5 macroseed (`.tilecc/rebuild/P13-SEED-PLAN.md` §c.3): the whole
seed is a list of pieces (the `SEEDC`, the trunk, and per side a lane and a
`SeedColumns` residue branch), each built in the side-`S` frame over natural-number
labels and then moved into place by a quarter turn, a translation and a label map.
Nothing here is specific to R5.

* `raw_isSub_of_subset`: a piece whose cells are all listed in a position-injective
  manifest is a subconfiguration of it, so positive-bond paths of the piece are paths of
  the whole (`reach_mono`).
* `moveCell k v f`: rotate by the quarter turn `k`, translate by `v`, relabel glues by
  `f`.  `raw_move` computes the moved raw assembly; `reach_move` transports positive-bond
  paths, needing only that every relabelled glue has positive strength (no injectivity:
  extra bonds never hurt connectivity).
* `bindingConnected_of_reach_root`: an assembly in which every occupied cell reaches one
  root is binding-connected; with `stable_one_of_bindingConnected` this is the stability
  route of plan §A (no Boolean certificate over the whole seed).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Glue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

/-! ## Sub-manifests -/

section Sub

variable {α : Type} [DecidableEq α]

/-- Every occupied cell of a manifest's raw assembly comes from a listed cell. -/
theorem raw_eq_some_mem {M : Manifest 3 α} {p : Position 3} {t : PhysicalTile 3 α}
    (h : M.raw p = some t) : ∃ c ∈ M, c.position = p ∧ c.tile = t := by
  induction M with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hp : p = c.position
      · subst hp
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self .., rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Every listed position is occupied. -/
theorem raw_ne_none_of_mem {M : Manifest 3 α} {c : SeedCell 3 α} (hc : c ∈ M) :
    M.raw c.position ≠ none := by
  induction M with
  | nil => simp at hc
  | cons d rest ih =>
      rw [Manifest.raw]
      by_cases hp : c.position = d.position
      · rw [hp, Configuration.place_same]; simp
      · rw [Configuration.place_of_ne _ _ hp]
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd rfl hp
        · exact ih hc

/-- A piece listed inside a position-injective manifest is a subconfiguration of it. -/
theorem raw_isSub_of_subset {P M : Manifest 3 α} (hsub : ∀ c ∈ P, c ∈ M)
    (hM : (M.map SeedCell.position).Nodup) :
    Configuration.IsSubconfiguration P.raw M.raw := by
  intro p t h
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem h
  exact Manifest.raw_apply_of_mem_of_position_nodup (hsub c hc) hM

/-- The positive-bond path relation of an assembly, restricted to its support. -/
abbrev Reach {β : Type} (law : Model.InteractionLaw β) (A : RawAssembly 3 β) :
    Position 3 → Position 3 → Prop :=
  Relation.ReflTransGen (RestrictedEdge (Bonded law A) A.support)

omit [DecidableEq α] in
/-- Positive bonds survive extension. -/
theorem bonded_mono {β : Type} {law : Model.InteractionLaw β} {A B : RawAssembly 3 β}
    (hAB : Configuration.IsSubconfiguration A B) {p q : Position 3}
    (h : Bonded law A p q) : Bonded law B p q := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  refine ⟨f, rfl, rfl, ?_⟩
  unfold PositiveBond faceStrength at hf ⊢
  cases hc : A f.cell with
  | none => rw [hc] at hf; simp at hf
  | some t =>
      cases hn : A f.neighbor with
      | none => rw [hc, hn] at hf; simp at hf
      | some u =>
          rw [hc, hn] at hf
          rw [hAB _ _ hc, hAB _ _ hn]
          exact hf

omit [DecidableEq α] in
/-- Positive-bond paths survive extension. -/
theorem reach_mono {β : Type} {law : Model.InteractionLaw β} {A B : RawAssembly 3 β}
    (hAB : Configuration.IsSubconfiguration A B) {p q : Position 3}
    (h : Reach law A p q) : Reach law B p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨h1, h2, hb⟩ := hstep
      refine ih.tail ⟨?_, ?_, bonded_mono hAB hb⟩
      · intro hnone
        apply h1
        cases hx : A _ with
        | none => rfl
        | some t => rw [hAB _ _ hx] at hnone; exact absurd hnone (by simp)
      · intro hnone
        apply h2
        cases hx : A _ with
        | none => rfl
        | some t => rw [hAB _ _ hx] at hnone; exact absurd hnone (by simp)

omit [DecidableEq α] in
/-- An assembly in which every occupied cell reaches one root is binding-connected. -/
theorem bindingConnected_of_reach_root {β : Type} {law : Model.InteractionLaw β}
    {A : RawAssembly 3 β} (r : Position 3) (hr : ∀ p ∈ A.support, Reach law A p r) :
    BindingConnected law A := by
  intro p hp q hq
  have hsymm : ∀ ⦃x y⦄, RestrictedEdge (Bonded law A) A.support x y →
      RestrictedEdge (Bonded law A) A.support y x :=
    fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  exact (hr p hp).trans (reflTransGen_symm_of_symm hsymm (hr q hq))

end Sub

/-! ## Rigid motion and relabelling -/

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Relabel every glue of a tile. -/
def mapTile (f : α → β) (t : PhysicalTile 3 α) : PhysicalTile 3 β := fun d => (t d).map f

/-- The rigid motion: quarter turn `k`, then translation by `v`. -/
def move (k : QuarterTurn) (v : Position 3) (p : Position 3) : Position 3 :=
  Position.translate v (k.rotatePosition p)

theorem move_injective (k : QuarterTurn) (v : Position 3) : Function.Injective (move k v) := by
  intro p q h
  unfold move Position.translate at h
  exact k.rotatePosition_injective (add_left_cancel h)

/-- Move a seed cell: rotate and translate its position, rotate and relabel its tile. -/
def moveCell (k : QuarterTurn) (v : Position 3) (f : α → β) (c : SeedCell 3 α) : SeedCell 3 β :=
  ⟨move k v c.position, mapTile f (rotateTile k c.tile)⟩

/-- A moved manifest. -/
def movedM (k : QuarterTurn) (v : Position 3) (f : α → β) (M : Manifest 3 α) : Manifest 3 β :=
  M.map (moveCell k v f)

/-- The moved manifest at a moved cell holds the moved tile. -/
theorem raw_move (k : QuarterTurn) (v : Position 3) (f : α → β) (M : Manifest 3 α)
    (p : Position 3) :
    (movedM k v f M).raw (move k v p) = (M.raw p).map (mapTile f ∘ rotateTile k) := by
  induction M with
  | nil => simp [movedM, Manifest.raw, Configuration.empty]
  | cons c rest ih =>
      simp only [movedM, List.map_cons, Manifest.raw] at ih ⊢
      by_cases hp : p = c.position
      · subst hp
        simp [Configuration.place_same, moveCell]
      · have hne : move k v p ≠ move k v c.position := fun h => hp (move_injective k v h)
        rw [Configuration.place_of_ne _ _ (show move k v p ≠ (moveCell k v f c).position from hne),
          Configuration.place_of_ne _ _ hp]
        exact ih

/-- The moved manifest is vacant off the image of the motion's support. -/
theorem raw_move_support (k : QuarterTurn) (v : Position 3) (f : α → β) (M : Manifest 3 α)
    {q : Position 3} (hq : (movedM k v f M).raw q ≠ none) :
    ∃ p, q = move k v p ∧ M.raw p ≠ none := by
  cases h : (movedM k v f M).raw q with
  | none => exact absurd h hq
  | some t =>
      obtain ⟨c, hc, rfl, -⟩ := raw_eq_some_mem h
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (show c ∈ M.map (moveCell k v f) from hc)
      exact ⟨c0.position, rfl, raw_ne_none_of_mem hc0⟩

/-- A positive bond moves to a positive bond, when every relabelled glue is strong. -/
theorem bonded_move (G : GluePhysics α) (H : GluePhysics β) {f : α → β}
    (hf : ∀ a, 0 < H.strength (f a)) (k : QuarterTurn) (v : Position 3) (M : Manifest 3 α)
    {p q : Position 3} (h : Bonded G.interactionLaw M.raw p q) :
    Bonded H.interactionLaw (movedM k v f M).raw (move k v p) (move k v q) := by
  obtain ⟨face, rfl, rfl, hface⟩ := h
  refine ⟨⟨move k v face.cell, k.rotateDirection face.direction⟩, rfl, ?_, ?_⟩
  · simp only [Face.neighbor, move]
    rw [QuarterTurn.rotate_step]
    simp only [Position.translate]
    exact add_left_comm _ _ _
  · have hnb : Face.neighbor ⟨move k v face.cell, k.rotateDirection face.direction⟩ =
        move k v face.neighbor := by
      simp only [Face.neighbor, move]
      rw [QuarterTurn.rotate_step]
      simp only [Position.translate]
      exact add_left_comm _ _ _
    unfold PositiveBond faceStrength at hface ⊢
    rw [hnb]
    simp only
    rw [raw_move, raw_move]
    cases hc : M.raw face.cell with
    | none => rw [hc] at hface; simp at hface
    | some t =>
        cases hn : M.raw face.neighbor with
        | none => rw [hc, hn] at hface; simp at hface
        | some u =>
            rw [hc, hn] at hface
            simp only [Option.map_some, Function.comp]
            unfold bondStrength at hface ⊢
            simp only [GluePhysics.interactionLaw] at hface ⊢
            rw [← QuarterTurn.rotateDirection_opposite]
            simp only [mapTile, rotateTile_apply_rotate]
            cases ht : t face.direction with
            | none => rw [ht] at hface; simp [GluePhysics.bond] at hface
            | some a =>
                cases hu : u face.direction.opposite with
                | none => rw [ht, hu] at hface; simp [GluePhysics.bond] at hface
                | some b =>
                    rw [ht, hu] at hface
                    simp only [GluePhysics.bond] at hface
                    split_ifs at hface with hab
                    · subst hab
                      simp [GluePhysics.bond, hf a]
                    · simp at hface

/-- Positive-bond paths move to positive-bond paths. -/
theorem reach_move (G : GluePhysics α) (H : GluePhysics β) {f : α → β}
    (hf : ∀ a, 0 < H.strength (f a)) (k : QuarterTurn) (v : Position 3) (M : Manifest 3 α)
    {p q : Position 3} (h : Reach G.interactionLaw M.raw p q) :
    Reach H.interactionLaw (movedM k v f M).raw (move k v p) (move k v q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨h1, h2, hb⟩ := hstep
      refine ih.tail ⟨?_, ?_, bonded_move G H hf k v M hb⟩
      · change (movedM k v f M).raw _ ≠ none
        rw [raw_move]; simpa using h1
      · change (movedM k v f M).raw _ ≠ none
        rw [raw_move]; simpa using h2

end Move

#print axioms raw_isSub_of_subset
#print axioms reach_mono
#print axioms bindingConnected_of_reach_root
#print axioms raw_move
#print axioms raw_move_support
#print axioms bonded_move
#print axioms reach_move

end Tile.Section4.Round3.MacroSeedR5Glue
