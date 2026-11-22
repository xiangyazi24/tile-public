/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.DecodedCore
import Tile.Simulation.AnchorWalkback
import Tile.Simulation.AnchorErasureTrivial
import Tile.ATAM.SingletonRoot
import Mathlib.Tactic

/-! A concrete temperature-one counterexample, not an instance of Tile.Construction.Seed.CompilerC7.
The source is the singleton at 0. Two legal attachments produce 0--1--2.
With scale three and anchor offset one, erasure leaves the disconnected {0,2}.
-/
set_option autoImplicit false
namespace Tile.Simulation.AnchorErasureAudit
open Tile.ATAM Tile.Geometry Tile.Blocks

/-- Uniform unit-glue line tile. -/
def a55_tile : TileType 1 (GluePort Bool) := fun _ => some true

/-- Singleton seed at zero; its one tile can extend in either direction. -/
def a55_system : System 1 Bool where
  glue := ⟨fun _ => 1⟩
  tileSet := {a55_tile}
  seed := System.SingletonRoot.raw 0 a55_tile
  temperature := 1
  temperature_pos := by decide
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      simp [← Option.some.inj ht]
    · rw [System.SingletonRoot.raw_of_ne _ hp] at ht
      contradiction
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- The middle offset of each scale-three block. -/
def a55_anchor : Offset 1 3 := fun _ => 1

/-- The nowhere-defined monotone decoder, permitted by the residual signature.
No simulation or nonempty represented seed is claimed for this example. -/
def a55_decoder : Representation 1 1 3
    (TileType 1 (GluePort Bool)) (TileType 1 (GluePort Bool)) where
  decode := fun _ => none
  valid := by intro a b t _ h; contradiction

theorem a55_attach (st : a55_system.State) (k : Int)
    (hv : st.1 (fun _ => k + 1) = none)
    (hp : st.1 (fun _ => k) = some a55_tile) :
    a55_system.CanAttach st (fun _ => k + 1) a55_tile := by
  refine ⟨by simp [a55_system], hv, ?_⟩
  change 0 < attachmentStrength _ _ _ _
  apply (attachmentStrength_pos_iff _ _ _ _).mpr
  refine ⟨⟨0, .negative⟩, ?_⟩
  have he : Position.translate (Direction.step (⟨0, .negative⟩ : Direction 1))
      (fun _ => k + 1) = (fun _ => k) := by
    ext i
    fin_cases i
    simp [Position.translate, Direction.step, AxisSign.coefficient]
  unfold SupportingSide contribution
  rw [he, hp]
  decide

def a55_middle : a55_system.State :=
  a55_system.attachState a55_system.seedState (fun _ => 1) a55_tile
    (a55_attach _ 0 (by decide) (by rfl))

def a55_finish : a55_system.State :=
  a55_system.attachState a55_middle (fun _ => 2) a55_tile
    (a55_attach _ 1
      (by simp only [a55_middle, System.attachState_val]; decide)
      (by simp only [a55_middle, System.attachState_val]; rfl))

theorem a55_reachable : a55_system.Produces a55_system.seedState a55_finish := by
  apply System.FiniteProduces.toProduces
  exact (Relation.ReflTransGen.single (a55_system.canAttach_oneStep _ _ _ _)).trans
    (Relation.ReflTransGen.single (a55_system.canAttach_oneStep _ _ _ _))

theorem a55_source_normal : a55_decoder.AnchorDecoded
    (SliceEmbedding.sameDimension 1) a55_anchor a55_system.seedState.1 := by
  intro y h
  have hn : cellOf 3 ((SliceEmbedding.sameDimension 1).embed y) a55_anchor ≠ 0 := by
    intro he
    have hh := congrFun he 0
    change 3 * y 0 + 1 = 0 at hh
    omega
  exact False.elim (h (System.SingletonRoot.raw_of_ne a55_tile hn))

noncomputable def a55_erased := Representation.anchorRestrict a55_decoder
  (SliceEmbedding.sameDimension 1) a55_anchor a55_finish.1

theorem a55_erased_support (p : Position 1) :
    p ∈ a55_erased.support ↔ p = 0 ∨ p = (fun _ => 2) := by
  classical
  have hu : Representation.UndecodedAnchor a55_decoder
      (SliceEmbedding.sameDimension 1) a55_anchor a55_finish.1 (fun _ => 1) :=
    ⟨0, rfl, rfl⟩
  have hn (k : Int) (hk : k = 0 ∨ k = 2) :
      ¬ Representation.UndecodedAnchor a55_decoder
        (SliceEmbedding.sameDimension 1) a55_anchor a55_finish.1 (fun _ => k) := by
    rintro ⟨y, he, _⟩
    have hh := congrFun he 0
    change 3 * y 0 + 1 = k at hh
    rcases hk with rfl | rfl <;> omega
  by_cases h0 : p = 0
  · subst p
    change (if _ then none else a55_finish.1 0) ≠ none ↔ _
    have hn0 : ¬ Representation.UndecodedAnchor a55_decoder
        (SliceEmbedding.sameDimension 1) a55_anchor a55_finish.1 0 := hn 0 (Or.inl rfl)
    rw [if_neg hn0]
    simp [a55_finish, a55_middle, System.attachState_val,
      a55_system, System.seedState, System.SingletonRoot.raw, Configuration.place]
  by_cases h2 : p = (fun _ => 2)
  · subst p
    change (if _ then none else a55_finish.1 (fun _ => 2)) ≠ none ↔ _
    rw [if_neg (hn 2 (Or.inr rfl))]
    simp [a55_finish, System.attachState_val]
  by_cases h1 : p = (fun _ => 1)
  · subst p
    simp [a55_erased, Configuration.mem_support, Representation.anchorRestrict, hu, h0, h2]
  · have hf : a55_finish.1 p = none := by
      simp [a55_finish, a55_middle, System.attachState_val, a55_system,
        System.seedState, System.SingletonRoot.raw, Configuration.place, h0, h1, h2,
        Configuration.empty]
    simp [a55_erased, Configuration.mem_support, Representation.anchorRestrict,
      hf, h0, h2]

theorem a55_no_erased_edge (p q : Position 1)
    (hp : p ∈ a55_erased.support) (hq : q ∈ a55_erased.support) :
    ¬ Adjacent p q := by
  rcases (a55_erased_support p).mp hp with rfl | rfl <;>
    rcases (a55_erased_support q).mp hq with rfl | rfl
  all_goals
    rintro ⟨⟨i, sign⟩, he⟩
    have hh := congrFun he 0
    fin_cases i; cases sign <;> norm_num [Position.translate, Direction.step, AxisSign.coefficient]
                                    at hh

theorem a55_no_legal_core : ¬ ∃ core : a55_system.State, core.1 = a55_erased := by
  rintro ⟨core, he⟩
  have hc := core.2.2.1.connected
  rw [he] at hc
  have hp := hc ((a55_erased_support 0).mpr (Or.inl rfl))
    ((a55_erased_support (fun _ => 2)).mpr (Or.inr rfl))
  have path_eq {x y : Position 1}
      (hpath : Relation.ReflTransGen (RestrictedEdge Adjacent a55_erased.support) x y) :
      x = y := by
    induction hpath with
    | refl => rfl
    | tail _ h _ => exact False.elim (a55_no_erased_edge _ _ h.1 h.2.1 h.2.2)
  have eq : (0 : Position 1) = (fun _ => 2) := path_eq hp
  have hh := congrFun eq 0
  norm_num at hh

/-- All antecedents hold, but the prescribed core is disconnected. -/
theorem a55_erasure_false : ¬ AnchorErasureIsAProduction a55_decoder
    (SliceEmbedding.sameDimension 1) a55_anchor a55_system := by
  intro h
  obtain ⟨core, he, _, _⟩ := h _ _
    (System.FiniteProduces.toProduces _ (a55_system.seed_finitelyProduces_self))
    a55_source_normal a55_reachable
  exact a55_no_legal_core ⟨core, he⟩

/-- Whole-block erasure is even empty in this example, hence cannot be a State. -/
theorem a55_whole_erasure_empty :
    Representation.decodedRestrict a55_decoder (SliceEmbedding.sameDimension 1)
      a55_finish.1 = Configuration.empty := by
  funext p
  apply if_neg
  rintro ⟨y, _, hy⟩
  exact hy rfl

/-- Deleting entire undecoded blocks does not repair the universal residual. -/
theorem a55_whole_no_legal_core : ¬ ∃ core : a55_system.State,
    core.1 = Representation.decodedRestrict a55_decoder
      (SliceEmbedding.sameDimension 1) a55_finish.1 := by
  rintro ⟨core, he⟩
  have hn := core.2.2.1.nonempty
  rw [he, a55_whole_erasure_empty] at hn
  simp [Configuration.support, Configuration.empty] at hn

/-- The actual consumer's existential conclusion still holds for this pair:
retain the source, deleting both the new anchor and its dependent child. -/
theorem a55_pair_has_checkpoint : ∃ core : a55_system.State,
    a55_decoder.AnchorDecoded (SliceEmbedding.sameDimension 1) a55_anchor core.1 ∧
    a55_system.Produces a55_system.seedState core ∧
    a55_system.Produces core a55_finish ∧
    a55_decoder.represented (SliceEmbedding.sameDimension 1) core.1 =
      a55_decoder.represented (SliceEmbedding.sameDimension 1) a55_finish.1 := by
  exact ⟨a55_system.seedState, a55_source_normal,
    System.FiniteProduces.toProduces _ (a55_system.seed_finitelyProduces_self),
    a55_reachable, rfl⟩

/-- The existential residual holds for the entire toy system although literal
anchor erasure fails. This proves a strict separation between the contracts. -/
theorem a55_core_exists : AnchorCoreExists a55_decoder
    (SliceEmbedding.sameDimension 1) a55_anchor a55_system := by
  intro source realization _ hs hr
  exact ⟨source, hs,
    System.FiniteProduces.toProduces _ (a55_system.dynamics.produces_refl source),
    hr, rfl⟩


#check a55_core_exists
#print axioms a55_core_exists
#check a55_erasure_false
#check a55_no_legal_core
#print axioms a55_whole_no_legal_core
#print axioms a55_pair_has_checkpoint
#print axioms a55_reachable
#print axioms a55_source_normal
#print axioms a55_no_legal_core
#print axioms a55_erasure_false
end Tile.Simulation.AnchorErasureAudit
