/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SingletonRoot
import Tile.Simulation.Productions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# MW17-SEED: a valid simulation whose simulator seed leaves the origin block

Checked 2026-11-10 (controller, realplane stage): 31 theorems, standard axioms. one controller fix (explicit type ascription for the singleton seed lookup).

A scale-two equivalent-production witness for MW17-SEED. The target seed is
the singleton at the origin. The simulator seed occupies (0,0), (1,0), and
(2,0); its easternmost tile is permitted fuzz in the adjacent macroblock.

The seed is constructed with the existing finite-state reseeding API.
Terminality is proved from the local bond table, without enumerating
assemblies.
-/

namespace Tile.MW17.Errata.SeedFuzz

open Geometry ATAM Blocks Simulation

/-! ## The sealed three-tile simulator seed -/

def sourceSite (k : Fin 3) : Position 2 := ![(k.val : ℤ), 0]

def sourceTile (k : Fin 3) : TileType 2 (GluePort Bool) :=
  fun e =>
    if e = (⟨0, AxisSign.positive⟩ : Direction 2) then
      if k.val = 0 then some false else if k.val = 1 then some true else none
    else if e = (⟨0, AxisSign.negative⟩ : Direction 2) then
      if k.val = 1 then some false else if k.val = 2 then some true else none
    else none

theorem source_tile_injective : Function.Injective sourceTile := by
  unfold Function.Injective
  decide

noncomputable def sourceBase : System 2 Bool := by
  classical
  exact {
    glue := ⟨fun _ => 1⟩
    tileSet := Finset.univ.image sourceTile
    seed := System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)
    temperature := 1
    temperature_pos := Nat.one_pos
    seed_finite := by
      rw [System.SingletonRoot.raw_support]
      exact Set.finite_singleton _
    seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
    seed_usesOnly := by
      intro p t ht
      by_cases hp : p = sourceSite 0
      · subst p
        rw [System.SingletonRoot.raw_root] at ht
        cases ht
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · rw [System.SingletonRoot.raw_of_ne (sourceTile 0) hp] at ht
        cases ht
    seed_stable := stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _
        (sourceSite 0) (sourceTile 0)) }

theorem source_base_tile_mem (k : Fin 3) :
    sourceTile k ∈ sourceBase.tileSet := by
  classical
  change sourceTile k ∈ Finset.univ.image sourceTile
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

theorem source_attach_middle :
    sourceBase.CanAttach sourceBase.seedState (sourceSite 1) (sourceTile 1) := by
  apply System.CanAttach.of_positiveRouteStep sourceBase rfl sourceBase.seedState
    (parent := (sourceSite 0, sourceTile 0))
    (child := (sourceSite 1, sourceTile 1))
  · exact (System.SingletonRoot.raw_root (sourceSite 0) (sourceTile 0) :
      System.SingletonRoot.raw (sourceSite 0) (sourceTile 0) (sourceSite 0) = some (sourceTile 0))
  · exact source_base_tile_mem 1
  · exact System.SingletonRoot.raw_of_ne
      (root := sourceSite 0) (p := sourceSite 1) (sourceTile 0) (by decide)
  · exact ⟨⟨0, AxisSign.negative⟩, by decide, by decide⟩

noncomputable def sourceMiddle : sourceBase.State :=
  sourceBase.attachState sourceBase.seedState (sourceSite 1) (sourceTile 1)
    source_attach_middle

theorem source_middle_val :
    sourceMiddle.1 =
      (System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)).place
        (sourceSite 1) (sourceTile 1) :=
  System.attachState_val sourceBase sourceBase.seedState
    (sourceSite 1) (sourceTile 1) source_attach_middle

theorem source_attach_right :
    sourceBase.CanAttach sourceMiddle (sourceSite 2) (sourceTile 2) := by
  apply System.CanAttach.of_positiveRouteStep sourceBase rfl sourceMiddle
    (parent := (sourceSite 1, sourceTile 1))
    (child := (sourceSite 2, sourceTile 2))
  · rw [source_middle_val, Configuration.place_same]
  · exact source_base_tile_mem 2
  · change sourceMiddle.1 (sourceSite 2) = none
    calc
      sourceMiddle.1 (sourceSite 2) =
          ((System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)).place
            (sourceSite 1) (sourceTile 1)) (sourceSite 2) :=
        congrFun source_middle_val (sourceSite 2)
      _ = System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)
          (sourceSite 2) :=
        Configuration.place_of_ne _ (sourceTile 1)
          (by decide : sourceSite 2 ≠ sourceSite 1)
      _ = none :=
        System.SingletonRoot.raw_of_ne
          (root := sourceSite 0) (p := sourceSite 2) (sourceTile 0)
          (by decide)
  · exact ⟨⟨0, AxisSign.negative⟩, by decide, by decide⟩

noncomputable def sourceFull : sourceBase.State :=
  sourceBase.attachState sourceMiddle (sourceSite 2) (sourceTile 2)
    source_attach_right

theorem source_full_val :
    sourceFull.1 =
      ((System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)).place
        (sourceSite 1) (sourceTile 1)).place (sourceSite 2) (sourceTile 2) := by
  simp only [sourceFull, System.attachState_val, source_middle_val]

theorem source_full_finite : sourceFull.1.support.Finite := by
  rw [source_full_val, Configuration.support_place, Configuration.support_place,
    System.SingletonRoot.raw_support]
  exact ((Set.finite_singleton _).insert _).insert _

/-- Reuse the existing constructor for a finite legal seed. -/
noncomputable def sourceSystem : System 2 Bool :=
  sourceBase.reseed sourceFull source_full_finite

theorem source_temperature_one : sourceSystem.TemperatureOne := rfl

theorem source_seed_val :
    sourceSystem.seed =
      ((System.SingletonRoot.raw (sourceSite 0) (sourceTile 0)).place
        (sourceSite 1) (sourceTile 1)).place (sourceSite 2) (sourceTile 2) :=
  source_full_val

theorem source_seed_tile (k : Fin 3) :
    sourceSystem.seed (sourceSite k) = some (sourceTile k) := by
  rw [source_seed_val]
  fin_cases k <;> decide

theorem source_seed_some (p : Position 2) (t : TileType 2 (GluePort Bool)) :
    sourceSystem.seed p = some t ↔
      ∃ k : Fin 3, p = sourceSite k ∧ t = sourceTile k := by
  constructor
  · intro ht
    by_cases hp : p = sourceSite 0
    · subst p
      exact ⟨0, rfl, (Configuration.value_unique (source_seed_tile 0) ht).symm⟩
    · by_cases hq : p = sourceSite 1
      · subst p
        exact ⟨1, rfl, (Configuration.value_unique (source_seed_tile 1) ht).symm⟩
      · by_cases hr : p = sourceSite 2
        · subst p
          exact ⟨2, rfl, (Configuration.value_unique (source_seed_tile 2) ht).symm⟩
        · rw [source_seed_val, Configuration.place_of_ne _ _ hr,
            Configuration.place_of_ne _ _ hq,
            System.SingletonRoot.raw_of_ne (sourceTile 0) hp] at ht
          cases ht
  · rintro ⟨k, rfl, rfl⟩
    exact source_seed_tile k

theorem source_mem_tileSet (t : TileType 2 (GluePort Bool)) :
    t ∈ sourceSystem.tileSet ↔ ∃ k : Fin 3, t = sourceTile k := by
  classical
  constructor
  · intro ht
    change t ∈ Finset.univ.image sourceTile at ht
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp ht
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact source_base_tile_mem k

/-- Every positive bond determines the unique intended relative position.
Only the finite inventory and four directions are checked here. -/
theorem source_bond_site :
    ∀ (a b : Fin 3) (e : Direction 2),
      0 < bondStrength sourceSystem.glue.interactionLaw
        (sourceTile a) (sourceTile b) e →
      Position.translate e.step (sourceSite a) = sourceSite b := by
  decide

theorem source_seed_terminal : sourceSystem.Terminal sourceSystem.seedState := by
  apply (System.terminal_iff_no_canAttach sourceSystem _).2
  intro p t hattach
  obtain ⟨a, rfl⟩ := (source_mem_tileSet t).mp hattach.1
  have hpositive :
      0 < attachmentStrength sourceSystem.glue.interactionLaw
        sourceSystem.seedState.1 p (sourceTile a) :=
    sourceSystem.temperature_pos.trans_le hattach.2.2
  obtain ⟨e, he⟩ := (attachmentStrength_pos_iff
    sourceSystem.glue.interactionLaw sourceSystem.seedState.1 p (sourceTile a)).mp
      hpositive
  obtain ⟨u, hu⟩ := exists_neighbor_of_contribution_pos he
  obtain ⟨b, hbpos, hbtile⟩ := (source_seed_some _ _).mp hu
  have hb : 0 < bondStrength sourceSystem.glue.interactionLaw
      (sourceTile a) (sourceTile b) e := by
    simpa only [SupportingSide, contribution, hu, hbtile] using he
  have hp : p = sourceSite a := Position.translate_injective e.step
    (hbpos.trans (source_bond_site a b e hb).symm)
  have hfree : sourceSystem.seed p = none := hattach.2.1
  rw [hp, source_seed_tile] at hfree
  cases hfree

theorem source_producible_eq (α : sourceSystem.State)
    (hα : sourceSystem.Producible α) : α = sourceSystem.seedState :=
  source_seed_terminal.eq_of_produces sourceSystem hα

/-! ## The inert singleton target -/

def targetTile : TileType 2 (GluePort Unit) := fun _ => none

def targetSystem : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {targetTile}
  seed := System.SingletonRoot.raw Position.origin targetTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t hp
    by_cases hpo : p = Position.origin
    · subst p
      rw [System.SingletonRoot.raw_root] at hp
      cases hp
      exact Finset.mem_singleton_self _
    · rw [System.SingletonRoot.raw_of_ne _ hpo] at hp
      cases hp
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

theorem target_temperature_one : targetSystem.TemperatureOne := rfl

theorem target_seed_support :
    targetSystem.seed.support = {Position.origin} :=
  System.SingletonRoot.raw_support _ _

theorem target_seed_terminal : targetSystem.Terminal targetSystem.seedState := by
  apply (System.terminal_iff_no_canAttach targetSystem targetSystem.seedState).2
  intro p t hattach
  have ht : t = targetTile := Finset.mem_singleton.mp hattach.1
  subst t
  have hz : attachmentStrength targetSystem.glue.interactionLaw
      targetSystem.seedState.1 p targetTile = 0 := by
    unfold attachmentStrength
    apply Finset.sum_eq_zero
    intro e _
    unfold contribution
    cases hneighbor : targetSystem.seedState.1 (Position.translate e.step p) with
    | none => rfl
    | some u =>
        simp [bondStrength, targetTile, GluePhysics.interactionLaw]
  have hs := hattach.2.2
  rw [hz] at hs
  change (1 : ℕ) ≤ 0 at hs
  omega

/-! ## A persistent marker decoder and its clean seed image -/

theorem source_site_origin : sourceSite 0 = Position.origin := by
  funext i
  fin_cases i <;> rfl

theorem source_seed_marker (p : Position 2) :
    sourceSystem.seed p = some (sourceTile 0) ↔ p = Position.origin := by
  constructor
  · intro hp
    obtain ⟨k, hpk, htk⟩ := (source_seed_some p (sourceTile 0)).mp hp
    have hk : (0 : Fin 3) = k := source_tile_injective htk
    rw [← hk] at hpk
    exact hpk.trans source_site_origin
  · rintro rfl
    simpa only [source_site_origin] using source_seed_tile (0 : Fin 3)

def zeroOffset : Blocks.Offset 2 2 := fun _ => 0

/-- A marker at local (0,0) remains present under every content extension. -/
noncomputable def seedRepresentation :
    Blocks.Representation 2 2 2
      (TileType 2 (GluePort Bool)) (TileType 2 (GluePort Unit)) := by
  classical
  exact
    { decode := fun c =>
        if c zeroOffset = some (sourceTile 0) then some targetTile else none
      valid := by
        intro small large target hsub hdecode
        by_cases hm : small zeroOffset = some (sourceTile 0)
        · have hlarge := hsub zeroOffset (sourceTile 0) hm
          simpa only [if_pos hm, if_pos hlarge] using hdecode
        · rw [if_neg hm] at hdecode
          cases hdecode }

/-- The zero offset reaches the physical origin precisely in the origin block. -/
theorem zero_cell_origin_iff (q : Position 2) :
    Blocks.cellOf 2 q zeroOffset = Position.origin ↔ q = Position.origin := by
  constructor
  · intro h
    have hq := congrArg (Blocks.blockIndex 2) h
    rw [Blocks.blockIndex_cellOf] at hq
    have hz : Blocks.blockIndex 2 (Position.origin : Position 2) =
        Position.origin := by
      funext i
      rfl
    exact hq.trans hz
  · rintro rfl
    funext i
    rfl

theorem represented_source_seed :
    seedRepresentation.represented (Blocks.SliceEmbedding.sameDimension 2)
      sourceSystem.seed = targetSystem.seed := by
  classical
  funext q
  change (if sourceSystem.seed (Blocks.cellOf 2 q zeroOffset) =
      some (sourceTile 0) then some targetTile else none) =
    System.SingletonRoot.raw Position.origin targetTile q
  by_cases hq : q = Position.origin
  · have hm : sourceSystem.seed (Blocks.cellOf 2 q zeroOffset) =
        some (sourceTile 0) :=
      (source_seed_marker _).mpr ((zero_cell_origin_iff q).mpr hq)
    rw [if_pos hm, hq, System.SingletonRoot.raw_root]
  · have hm : sourceSystem.seed (Blocks.cellOf 2 q zeroOffset) ≠
        some (sourceTile 0) := by
      intro hm
      exact hq ((zero_cell_origin_iff q).mp ((source_seed_marker _).mp hm))
    rw [if_neg hm, System.SingletonRoot.raw_of_ne targetTile hq]

/-- Both occupied source blocks are supported by the represented origin. -/
theorem source_seed_clean :
    seedRepresentation.MapsCleanly (Blocks.SliceEmbedding.sameDimension 2)
      sourceSystem.seed := by
  refine Or.inr ?_
  intro b hb
  obtain ⟨p, hp, hoccupied⟩ :=
    (Blocks.occupiedBlock_iff_exists_physical sourceSystem.seed b).mp hb
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hoccupied
  obtain ⟨k, hpk, -⟩ := (source_seed_some p t).mp ht
  have hblock : Blocks.blockIndex 2 p = b :=
    (Blocks.mem_cells_iff 2 b p).mp hp
  have hnear : Blocks.WithinOneFace (Blocks.blockIndex 2 p) Position.origin := by
    rw [hpk]
    fin_cases k
    · exact Or.inl (by
        funext i
        fin_cases i <;> rfl)
    · exact Or.inl (by
        funext i
        fin_cases i <;> rfl)
    · refine Or.inr ⟨⟨0, AxisSign.negative⟩, ?_⟩
      funext i
      fin_cases i <;> rfl
  refine ⟨Position.origin, ?_, ?_⟩
  · rw [represented_source_seed]
    change System.SingletonRoot.raw Position.origin targetTile Position.origin ≠ none
    simpa only [System.SingletonRoot.raw_root] using
      (Option.some_ne_none targetTile)
  · simpa only [Blocks.SliceEmbedding.sameDimension_embed, hblock] using hnear

/-! ## All equivalent-production fields -/

theorem equivalentProductions_of_terminal_seeds
    (S : System 2 Bool) (T : System 2 Unit)
    (R : Blocks.Representation 2 2 2
      (TileType 2 (GluePort Bool)) (TileType 2 (GluePort Unit)))
    (hS : S.Terminal S.seedState) (hT : T.Terminal T.seedState)
    (himage :
      R.represented (Blocks.SliceEmbedding.sameDimension 2) S.seed = T.seed)
    (hclean :
      R.MapsCleanly (Blocks.SliceEmbedding.sameDimension 2) S.seed) :
    EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S T where
  producible_images := by
    ext a
    constructor
    · rintro ⟨α, hα, ha⟩
      have hαeq : α = S.seedState :=
        System.Terminal.eq_of_produces S hS hα
      subst α
      exact ⟨T.seedState, T.seed_producible, himage.symm.trans ha⟩
    · rintro ⟨β, hβ, hb⟩
      have hβeq : β = T.seedState :=
        System.Terminal.eq_of_produces T hT hβ
      subst β
      exact ⟨S.seedState, S.seed_producible, himage.trans hb⟩
  terminal_images := by
    ext a
    constructor
    · rintro ⟨α, hα, hterminal, ha⟩
      have hαeq : α = S.seedState :=
        System.Terminal.eq_of_produces S hS hα
      subst α
      exact ⟨T.seedState, T.seed_producible, hT, himage.symm.trans ha⟩
    · rintro ⟨β, hβ, hterminal, hb⟩
      have hβeq : β = T.seedState :=
        System.Terminal.eq_of_produces T hT hβ
      subst β
      exact ⟨S.seedState, S.seed_producible, hS, himage.trans hb⟩
  clean := by
    intro α hα
    have hαeq : α = S.seedState :=
      System.Terminal.eq_of_produces S hS hα
    subst α
    exact hclean

theorem source_equivalentProductions :
    EquivalentProductions seedRepresentation
      (Blocks.SliceEmbedding.sameDimension 2) sourceSystem targetSystem :=
  equivalentProductions_of_terminal_seeds sourceSystem targetSystem seedRepresentation
    source_seed_terminal target_seed_terminal represented_source_seed source_seed_clean

theorem simulator_seed_outside_origin_block :
    ∃ (S : Tile.ATAM.System 2 Bool) (T : Tile.ATAM.System 2 Unit)
      (R : Tile.Blocks.Representation 2 2 2 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Bool))
        (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Unit))),
      S.TemperatureOne ∧ T.TemperatureOne ∧
      Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2) S T ∧
      ∃ (p : Tile.Geometry.Position 2) (t : Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Bool)),
        S.seed p = some t ∧ ¬ (0 ≤ p 0 ∧ p 0 < 2 ∧ 0 ≤ p 1 ∧ p 1 < 2) := by
  refine ⟨sourceSystem, targetSystem, seedRepresentation,
    source_temperature_one, target_temperature_one, source_equivalentProductions,
    sourceSite 2, sourceTile 2, source_seed_tile 2, ?_⟩
  decide

end Tile.MW17.Errata.SeedFuzz
