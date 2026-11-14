/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Translation covariance of aTAM states

Translation changes only lattice coordinates.  This file proves that finite
support, connectivity, cut stability, legal assemblies, and system states are
all invariant under a common displacement.  It supplies the state equivalence
used later to transport complete production dynamics and simulation witnesses.
-/

set_option autoImplicit false

namespace Tile

namespace Configuration

/-! ## Configuration transport -/

/-- Translating a configuration and then translating by the inverse vector
returns the original configuration. -/
@[simp]
theorem translate_neg {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).translate (-v) = c := by
  funext p
  simp [translate]

/-- Inverse translation followed by the original translation is the identity. -/
@[simp]
theorem translate_neg_left {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate (-v)).translate v = c := by
  simpa using translate_neg (-v) c

/-- Translation is a self-equivalence of lattice configurations. -/
def translateEquiv {d : ℕ} {α : Type*}
    (v : Geometry.Position d) :
    Configuration (Geometry.Position d) α ≃
      Configuration (Geometry.Position d) α where
  toFun := translate v
  invFun := translate (-v)
  left_inv := translate_neg v
  right_inv := translate_neg_left v

/-- A pointwise subconfiguration relation is preserved by common translation. -/
theorem IsSubconfiguration.translate {d : ℕ} {α : Type*}
    {small large : Configuration (Geometry.Position d) α}
    (h : IsSubconfiguration small large)
    (v : Geometry.Position d) :
    IsSubconfiguration (small.translate v) (large.translate v) := by
  intro p value hp
  change small (p - v) = some value at hp
  change large (p - v) = some value
  exact h _ _ hp

/-- Common translation preserves and reflects the subconfiguration relation. -/
theorem isSubconfiguration_translate_iff {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (small large : Configuration (Geometry.Position d) α) :
    IsSubconfiguration (small.translate v) (large.translate v) ↔
      IsSubconfiguration small large := by
  constructor
  · intro h
    have hback := h.translate (-v)
    simpa using hback
  · intro h
    exact h.translate v

/-- A cell belongs to the translated support exactly when its source cell is
occupied. -/
theorem mem_support_translate_iff {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) :
    Geometry.Position.translate v p ∈ (c.translate v).support ↔
      p ∈ c.support := by
  change c.translate v (Geometry.Position.translate v p) ≠ none ↔
    c p ≠ none
  rw [translate_apply]

/-- The support of a translated configuration is the image of its support. -/
theorem support_translate {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).support =
      Geometry.Position.translate v '' c.support := by
  ext p
  constructor
  · intro hp
    refine ⟨Geometry.Position.translate (-v) p, ?_, ?_⟩
    · apply (mem_support_translate_iff v c
        (Geometry.Position.translate (-v) p)).mp
      simpa using hp
    · simp
  · rintro ⟨source, hsource, rfl⟩
    exact (mem_support_translate_iff v c source).mpr hsource

/-- Translation preserves and reflects finite support. -/
theorem finite_support_translate_iff {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).support.Finite ↔ c.support.Finite := by
  constructor
  · intro hfinite
    have himage :
        (Geometry.Position.translate (-v) ''
          (c.translate v).support).Finite :=
      hfinite.image (Geometry.Position.translate (-v))
    rw [← support_translate (-v) (c.translate v)] at himage
    simpa using himage
  · intro hfinite
    rw [support_translate]
    exact hfinite.image (Geometry.Position.translate v)

end Configuration

namespace ATAM
namespace TranslationDynamics

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Global assembly predicates -/

/-- Translation changes positions but not tile values, so inventory use is
unchanged. -/
theorem usesOnly_translate_iff
    (v : Position d)
    (inventory : Finset (TileType d (GluePort Label)))
    (assembly : RawAssembly d (GluePort Label)) :
    UsesOnly inventory (assembly.translate v) ↔
      UsesOnly inventory assembly := by
  constructor
  · intro h p tile hp
    have htranslated :
        assembly.translate v (Position.translate v p) = some tile := by
      rw [Configuration.translate_apply]
      exact hp
    exact h _ _ htranslated
  · intro h p tile hp
    change assembly (p - v) = some tile at hp
    exact h _ _ hp

/-- Translate every vertex and edge of a connected assembly. -/
theorem isAssembly_translate {α : Type*}
    (v : Position d)
    {assembly : Configuration (Position d) α}
    (hassembly : IsAssembly assembly) :
    IsAssembly (assembly.translate v) := by
  constructor
  · rcases hassembly.nonempty with ⟨p, hp⟩
    exact ⟨Position.translate v p,
      (Configuration.mem_support_translate_iff v assembly p).mpr hp⟩
  · intro x hx y hy
    let sourceX := Position.translate (-v) x
    let sourceY := Position.translate (-v) y
    have hxSource : sourceX ∈ assembly.support := by
      apply (Configuration.mem_support_translate_iff v assembly sourceX).mp
      simpa [sourceX] using hx
    have hySource : sourceY ∈ assembly.support := by
      apply (Configuration.mem_support_translate_iff v assembly sourceY).mp
      simpa [sourceY] using hy
    have hpath := hassembly.connected hxSource hySource
    have hlift : ∀ {a b : Position d},
        Relation.ReflTransGen
            (Geometry.RestrictedEdge Geometry.Adjacent assembly.support) a b →
          Relation.ReflTransGen
            (Geometry.RestrictedEdge Geometry.Adjacent
              (assembly.translate v).support)
            (Position.translate v a) (Position.translate v b) := by
      intro a b path
      apply path.lift (Position.translate v)
      intro first second edge
      exact ⟨
        (Configuration.mem_support_translate_iff v assembly first).mpr edge.1,
        (Configuration.mem_support_translate_iff v assembly second).mpr
          edge.2.1,
        Geometry.Adjacent.translate v edge.2.2⟩
    simpa [sourceX, sourceY] using hlift hpath

/-- Translation preserves and reflects nonempty grid connectivity. -/
theorem isAssembly_translate_iff {α : Type*}
    (v : Position d) (assembly : Configuration (Position d) α) :
    IsAssembly (assembly.translate v) ↔ IsAssembly assembly := by
  constructor
  · intro htranslated
    have hback := isAssembly_translate (-v) htranslated
    simpa using hback
  · exact isAssembly_translate v

/-- Every weighted cut certificate translates with the same total strength. -/
theorem stable_translate {PortState : Type*}
    (v : Position d) (law : Model.InteractionLaw PortState)
    {temperature : ℕ} {assembly : RawAssembly d PortState}
    (hstable : Stable temperature law assembly) :
    Stable temperature law (assembly.translate v) := by
  intro translatedSide translatedCut
  let sourceSide : Geometry.Window d :=
    fun p => translatedSide (Position.translate v p)
  have sourceCut : NontrivialCut assembly sourceSide := by
    rcases translatedCut with
      ⟨⟨falseCell, hfalseCell, hfalse⟩,
        ⟨trueCell, htrueCell, htrue⟩⟩
    refine ⟨
      ⟨Position.translate (-v) falseCell, ?_, ?_⟩,
      ⟨Position.translate (-v) trueCell, ?_, ?_⟩⟩
    · apply (Configuration.mem_support_translate_iff v assembly
        (Position.translate (-v) falseCell)).mp
      simpa using hfalseCell
    · simpa [sourceSide] using hfalse
    · apply (Configuration.mem_support_translate_iff v assembly
        (Position.translate (-v) trueCell)).mp
      simpa using htrueCell
    · simpa [sourceSide] using htrue
  rcases hstable sourceSide sourceCut with
    ⟨sourceFaces, hsourceFaces, hweight⟩
  refine ⟨sourceFaces.image (Geometry.Face.translate v), ?_, ?_⟩
  · intro translatedFace htranslatedFace
    rcases Finset.mem_image.mp htranslatedFace with
      ⟨sourceFace, hsourceFace, rfl⟩
    rcases hsourceFaces sourceFace hsourceFace with
      ⟨hfalse, htrue, hpositive⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceSide] using hfalse
    · simpa [sourceSide, Geometry.Face.translate_neighbor] using htrue
    · unfold PositiveBond at hpositive ⊢
      simpa only [faceStrength_translate] using hpositive
  · calc
      temperature ≤
          ∑ face ∈ sourceFaces, faceStrength law assembly face := hweight
      _ = ∑ face ∈ sourceFaces.image (Geometry.Face.translate v),
          faceStrength law (assembly.translate v) face := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro face hface
          exact (faceStrength_translate law assembly v face).symm
        · exact (Geometry.Face.translate_injective v).injOn

/-- Weighted-cut stability is exactly invariant under translation. -/
theorem stable_translate_iff {PortState : Type*}
    (v : Position d) (temperature : ℕ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) :
    Stable temperature law (assembly.translate v) ↔
      Stable temperature law assembly := by
  constructor
  · intro htranslated
    have hback := stable_translate (-v) law htranslated
    simpa using hback
  · exact stable_translate v law

/-! ## Systems and legal states -/

/-- Translate the seed of a system while retaining its glues, inventory, and
temperature. -/
def translateSystem
    (v : Position d) (S : System d Label) : System d Label where
  glue := S.glue
  tileSet := S.tileSet
  seed := S.seed.translate v
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite :=
    (Configuration.finite_support_translate_iff v S.seed).mpr S.seed_finite
  seed_isAssembly := isAssembly_translate v S.seed_isAssembly
  seed_usesOnly :=
    (usesOnly_translate_iff v S.tileSet S.seed).mpr S.seed_usesOnly
  seed_stable := stable_translate v S.glue.interactionLaw S.seed_stable

/-- Translation leaves the glue physics unchanged. -/
@[simp]
theorem translateSystem_glue (v : Position d) (S : System d Label) :
    (translateSystem v S).glue = S.glue := rfl

/-- Translation leaves the tile inventory unchanged. -/
@[simp]
theorem translateSystem_tileSet (v : Position d) (S : System d Label) :
    (translateSystem v S).tileSet = S.tileSet := rfl

/-- The translated system has the translated seed. -/
@[simp]
theorem translateSystem_seed (v : Position d) (S : System d Label) :
    (translateSystem v S).seed = S.seed.translate v := rfl

/-- Translation leaves the temperature unchanged. -/
@[simp]
theorem translateSystem_temperature (v : Position d) (S : System d Label) :
    (translateSystem v S).temperature = S.temperature := rfl

/-- Common translation preserves and reflects legality for the translated
system. -/
theorem isLegalAssembly_translate_iff
    (v : Position d) (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) :
    (translateSystem v S).IsLegalAssembly (assembly.translate v) ↔
      S.IsLegalAssembly assembly := by
  simp only [System.IsLegalAssembly, translateSystem_tileSet,
    translateSystem_temperature, translateSystem_glue]
  rw [usesOnly_translate_iff, isAssembly_translate_iff,
    stable_translate_iff]

/-- Translate a legal state into the correspondingly translated system. -/
def translateState
    (v : Position d) (S : System d Label) (state : S.State) :
    (translateSystem v S).State :=
  ⟨state.1.translate v,
    (isLegalAssembly_translate_iff v S state.1).mpr state.2⟩

/-- Pull a translated-system state back to the source system. -/
def untranslateState
    (v : Position d) (S : System d Label)
    (state : (translateSystem v S).State) : S.State :=
  ⟨state.1.translate (-v), by
    apply (isLegalAssembly_translate_iff v S
      (state.1.translate (-v))).mp
    simpa using state.2⟩

/-- Pulling back a translated source state returns that state. -/
@[simp]
theorem untranslateState_translateState
    (v : Position d) (S : System d Label) (state : S.State) :
    untranslateState v S (translateState v S state) = state := by
  apply Subtype.ext
  simp [untranslateState, translateState]

/-- Translating a pulled-back target state returns that state. -/
@[simp]
theorem translateState_untranslateState
    (v : Position d) (S : System d Label)
    (state : (translateSystem v S).State) :
    translateState v S (untranslateState v S state) = state := by
  apply Subtype.ext
  simp [untranslateState, translateState]

/-- Translation induces an equivalence between the two legal state spaces. -/
def stateEquiv
    (v : Position d) (S : System d Label) :
    S.State ≃ (translateSystem v S).State where
  toFun := translateState v S
  invFun := untranslateState v S
  left_inv := untranslateState_translateState v S
  right_inv := translateState_untranslateState v S

/-- The state equivalence sends the source seed state to the translated seed
state. -/
@[simp]
theorem translateState_seedState
    (v : Position d) (S : System d Label) :
    translateState v S S.seedState = (translateSystem v S).seedState := by
  apply Subtype.ext
  rfl

/-! ## Complete production dynamics -/

/-- Vacancy at a translated point is exactly vacancy at its source point. -/
theorem vacant_translate_iff {α : Type*}
    (v : Position d) (assembly : Configuration (Position d) α)
    (p : Position d) :
    Configuration.Vacant (assembly.translate v) (Position.translate v p) ↔
      Configuration.Vacant assembly p := by
  change assembly.translate v (Position.translate v p) = none ↔
    assembly p = none
  rw [Configuration.translate_apply]

/-- Raw one-cell growth is exactly invariant under common translation. -/
theorem addsOne_translate_iff
    (v : Position d) (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) :
    (translateSystem v S).AddsOne (before.translate v) (after.translate v) ↔
      S.AddsOne before after := by
  constructor
  · rintro ⟨p, tile, htile, hfree, hafter⟩
    let sourceP := Position.translate (-v) p
    have htileSource : tile ∈ S.tileSet := by
      simpa using htile
    have hfreeSource : Configuration.Vacant before sourceP := by
      apply (vacant_translate_iff v before sourceP).mp
      simpa [sourceP] using hfree
    refine ⟨sourceP, tile, htileSource, hfreeSource, ?_⟩
    have hinverse := congrArg (Configuration.translate (-v)) hafter
    simpa [sourceP, Configuration.translate_place] using hinverse
  · rintro ⟨p, tile, htile, hfree, hafter⟩
    refine ⟨Position.translate v p, tile, ?_, ?_, ?_⟩
    · simpa using htile
    · exact (vacant_translate_iff v before p).mpr hfree
    · subst after
      exact Configuration.translate_place v before p tile

/-- Legal one-step growth is exactly invariant on translated source states. -/
theorem oneStep_translate_iff
    (v : Position d) (S : System d Label)
    (before after : S.State) :
    (translateSystem v S).OneStep
        (translateState v S before) (translateState v S after) ↔
      S.OneStep before after := by
  exact addsOne_translate_iff v S before.1 after.1

/-- Reflect one translated-system step through the inverse state equivalence.
The endpoints are arbitrary legal states of the translated system. -/
theorem oneStep_untranslate_iff
    (v : Position d) (S : System d Label)
    (before after : (translateSystem v S).State) :
    S.OneStep (untranslateState v S before) (untranslateState v S after) ↔
      (translateSystem v S).OneStep before after := by
  have h := (oneStep_translate_iff v S
    (untranslateState v S before) (untranslateState v S after)).symm
  simpa using h

/-- Finite reflexive-transitive production is exactly translation invariant. -/
theorem finiteProduces_translate_iff
    (v : Position d) (S : System d Label)
    (before after : S.State) :
    (translateSystem v S).FiniteProduces
        (translateState v S before) (translateState v S after) ↔
      S.FiniteProduces before after := by
  constructor
  · intro htranslated
    change Relation.ReflTransGen (translateSystem v S).OneStep
      (translateState v S before) (translateState v S after) at htranslated
    have hsource :
        Relation.ReflTransGen S.OneStep
          (untranslateState v S (translateState v S before))
          (untranslateState v S (translateState v S after)) := by
      apply htranslated.lift (untranslateState v S)
      intro first second hstep
      exact (oneStep_untranslate_iff v S first second).mpr hstep
    change Relation.ReflTransGen S.OneStep before after
    simpa using hsource
  · intro hsource
    change Relation.ReflTransGen S.OneStep before after at hsource
    change Relation.ReflTransGen (translateSystem v S).OneStep
      (translateState v S before) (translateState v S after)
    apply hsource.lift (translateState v S)
    intro first second hstep
    exact (oneStep_translate_iff v S first second).mpr hstep

/-- Finite production reflected from arbitrary translated-system endpoints. -/
theorem finiteProduces_untranslate_iff
    (v : Position d) (S : System d Label)
    (before after : (translateSystem v S).State) :
    S.FiniteProduces (untranslateState v S before) (untranslateState v S after) ↔
      (translateSystem v S).FiniteProduces before after := by
  have h := (finiteProduces_translate_iff v S
    (untranslateState v S before) (untranslateState v S after)).symm
  simpa using h

/-- Translate every stage of a genuine `Nat`-indexed omega sequence. -/
def translateOmegaSequence
    (v : Position d) (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (translateSystem v S).OmegaSequence (translateState v S initial) where
  state n := translateState v S (run.state n)
  start := by
    simpa using congrArg (translateState v S) run.start
  step n :=
    (oneStep_translate_iff v S (run.state n) (run.state (n + 1))).mpr
      (run.step n)

/-- Reflect a translated omega sequence back to its source sequence. -/
def untranslateOmegaSequence
    (v : Position d) (S : System d Label)
    {initial : S.State}
    (run : (translateSystem v S).OmegaSequence (translateState v S initial)) :
    S.OmegaSequence initial where
  state n := untranslateState v S (run.state n)
  start := by
    simpa using congrArg (untranslateState v S) run.start
  step n :=
    (oneStep_untranslate_iff v S (run.state n) (run.state (n + 1))).mpr
      (run.step n)

@[simp]
theorem translateOmegaSequence_state
    (v : Position d) (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    (translateOmegaSequence v S run).state n =
      translateState v S (run.state n) := rfl

@[simp]
theorem untranslateOmegaSequence_state
    (v : Position d) (S : System d Label)
    {initial : S.State}
    (run : (translateSystem v S).OmegaSequence (translateState v S initial))
    (n : ℕ) :
    (untranslateOmegaSequence v S run).state n =
      untranslateState v S (run.state n) := rfl

/-- At a translated point, the translated omega union has exactly the source
omega-union value. -/
theorem translateOmegaSequence_limitRaw_apply
    (v : Position d) (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Position d) :
    (translateOmegaSequence v S run).limitRaw (translateSystem v S)
        (Position.translate v p) =
      run.limitRaw S p := by
  cases hsource : run.limitRaw S p with
  | none =>
      cases htarget :
        (translateOmegaSequence v S run).limitRaw (translateSystem v S)
          (Position.translate v p) with
      | none => rfl
      | some tile =>
          exfalso
          rcases ((translateOmegaSequence v S run).limitRaw_eq_some_iff
            (translateSystem v S) (Position.translate v p) tile).mp htarget with
            ⟨n, hstage⟩
          change (run.state n).1.translate v (Position.translate v p) =
            some tile at hstage
          rw [Configuration.translate_apply] at hstage
          have hlimit : run.limitRaw S p = some tile :=
            run.stage_le_limitRaw S n p tile hstage
          rw [hsource] at hlimit
          contradiction
  | some tile =>
      rcases (run.limitRaw_eq_some_iff S p tile).mp hsource with ⟨n, hn⟩
      apply ((translateOmegaSequence v S run).limitRaw_eq_some_iff
        (translateSystem v S) (Position.translate v p) tile).mpr
      refine ⟨n, ?_⟩
      change (run.state n).1.translate v (Position.translate v p) = some tile
      rw [Configuration.translate_apply]
      exact hn

/-- The raw pointwise union commutes exactly with translation. -/
theorem translateOmegaSequence_limitRaw
    (v : Position d) (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (translateOmegaSequence v S run).limitRaw (translateSystem v S) =
      (run.limitRaw S).translate v := by
  funext x
  let p := Position.translate (-v) x
  have h := translateOmegaSequence_limitRaw_apply v S run p
  calc
    (translateOmegaSequence v S run).limitRaw (translateSystem v S) x =
        (translateOmegaSequence v S run).limitRaw (translateSystem v S)
          (Position.translate v p) := by simp [p]
    _ = run.limitRaw S p := h
    _ = (run.limitRaw S).translate v (Position.translate v p) := by
      symm
      exact Configuration.translate_apply v (run.limitRaw S) p
    _ = (run.limitRaw S).translate v x := by simp [p]

/-- The packaged legal omega-limit state commutes exactly with translation. -/
theorem translateOmegaSequence_limitState
    (v : Position d) (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (translateOmegaSequence v S run).limitState (translateSystem v S) =
      translateState v S (run.limitState S) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, translateState]
  exact translateOmegaSequence_limitRaw v S run

/-- At an inverse-translated point, the reflected omega union has exactly the
translated-system omega-union value. -/
theorem untranslateOmegaSequence_limitRaw_apply
    (v : Position d) (S : System d Label)
    {initial : S.State}
    (run : (translateSystem v S).OmegaSequence (translateState v S initial))
    (p : Position d) :
    (untranslateOmegaSequence v S run).limitRaw S
        (Position.translate (-v) p) =
      run.limitRaw (translateSystem v S) p := by
  cases htarget : run.limitRaw (translateSystem v S) p with
  | none =>
      cases hsource :
        (untranslateOmegaSequence v S run).limitRaw S
          (Position.translate (-v) p) with
      | none => rfl
      | some tile =>
          exfalso
          rcases ((untranslateOmegaSequence v S run).limitRaw_eq_some_iff
            S (Position.translate (-v) p) tile).mp hsource with ⟨n, hstage⟩
          change (run.state n).1.translate (-v) (Position.translate (-v) p) =
            some tile at hstage
          rw [Configuration.translate_apply] at hstage
          have hlimit : run.limitRaw (translateSystem v S) p = some tile :=
            run.stage_le_limitRaw (translateSystem v S) n p tile hstage
          rw [htarget] at hlimit
          contradiction
  | some tile =>
      rcases (run.limitRaw_eq_some_iff (translateSystem v S) p tile).mp htarget with
        ⟨n, hn⟩
      apply ((untranslateOmegaSequence v S run).limitRaw_eq_some_iff
        S (Position.translate (-v) p) tile).mpr
      refine ⟨n, ?_⟩
      change (run.state n).1.translate (-v) (Position.translate (-v) p) =
        some tile
      rw [Configuration.translate_apply]
      exact hn

/-- The reflected raw union is the inverse translation of the target union. -/
theorem untranslateOmegaSequence_limitRaw
    (v : Position d) (S : System d Label)
    {initial : S.State}
    (run : (translateSystem v S).OmegaSequence (translateState v S initial)) :
    (untranslateOmegaSequence v S run).limitRaw S =
      (run.limitRaw (translateSystem v S)).translate (-v) := by
  funext x
  let p := Position.translate v x
  have h := untranslateOmegaSequence_limitRaw_apply v S run p
  calc
    (untranslateOmegaSequence v S run).limitRaw S x =
        (untranslateOmegaSequence v S run).limitRaw S
          (Position.translate (-v) p) := by simp [p]
    _ = run.limitRaw (translateSystem v S) p := h
    _ = (run.limitRaw (translateSystem v S)).translate (-v)
          (Position.translate (-v) p) := by
      symm
      exact Configuration.translate_apply (-v)
        (run.limitRaw (translateSystem v S)) p
    _ = (run.limitRaw (translateSystem v S)).translate (-v) x := by simp [p]

/-- The reflected legal omega limit is exactly the inverse-translated target
limit state. -/
theorem untranslateOmegaSequence_limitState
    (v : Position d) (S : System d Label)
    {initial : S.State}
    (run : (translateSystem v S).OmegaSequence (translateState v S initial)) :
    (untranslateOmegaSequence v S run).limitState S =
      untranslateState v S (run.limitState (translateSystem v S)) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, untranslateState]
  exact untranslateOmegaSequence_limitRaw v S run

/-- Genuine omega production and its pointwise-union result are exactly
translation invariant. -/
theorem omegaProduces_translate_iff
    (v : Position d) (S : System d Label)
    (before after : S.State) :
    (translateSystem v S).OmegaProduces
        (translateState v S before) (translateState v S after) ↔
      S.OmegaProduces before after := by
  constructor
  · rintro ⟨run, hresult⟩
    refine ⟨untranslateOmegaSequence v S run, ?_⟩
    rw [untranslateOmegaSequence_limitState]
    simpa using congrArg (untranslateState v S) hresult
  · rintro ⟨run, hresult⟩
    refine ⟨translateOmegaSequence v S run, ?_⟩
    rw [translateOmegaSequence_limitState]
    exact congrArg (translateState v S) hresult

/-- Omega production reflected from arbitrary translated-system endpoints. -/
theorem omegaProduces_untranslate_iff
    (v : Position d) (S : System d Label)
    (before after : (translateSystem v S).State) :
    S.OmegaProduces (untranslateState v S before) (untranslateState v S after) ↔
      (translateSystem v S).OmegaProduces before after := by
  have h := (omegaProduces_translate_iff v S
    (untranslateState v S before) (untranslateState v S after)).symm
  simpa using h

/-- The finite-or-omega production relation is exactly translation invariant. -/
theorem produces_translate_iff
    (v : Position d) (S : System d Label)
    (before after : S.State) :
    (translateSystem v S).Produces
        (translateState v S before) (translateState v S after) ↔
      S.Produces before after := by
  unfold System.Produces
  rw [finiteProduces_translate_iff, omegaProduces_translate_iff]

/-- Broad production reflected from arbitrary translated-system endpoints. -/
theorem produces_untranslate_iff
    (v : Position d) (S : System d Label)
    (before after : (translateSystem v S).State) :
    S.Produces (untranslateState v S before) (untranslateState v S after) ↔
      (translateSystem v S).Produces before after := by
  have h := (produces_translate_iff v S
    (untranslateState v S before) (untranslateState v S after)).symm
  simpa using h

/-- Seed-based producibility is exactly translation invariant. -/
theorem producible_translate_iff
    (v : Position d) (S : System d Label) (assembly : S.State) :
    (translateSystem v S).Producible (translateState v S assembly) ↔
      S.Producible assembly := by
  change (translateSystem v S).Produces (translateSystem v S).seedState
      (translateState v S assembly) ↔ S.Produces S.seedState assembly
  simpa using produces_translate_iff v S S.seedState assembly

/-- Producibility reflected from an arbitrary translated-system state. -/
theorem producible_untranslate_iff
    (v : Position d) (S : System d Label)
    (assembly : (translateSystem v S).State) :
    S.Producible (untranslateState v S assembly) ↔
      (translateSystem v S).Producible assembly := by
  have h := (producible_translate_iff v S
    (untranslateState v S assembly)).symm
  simpa using h

/-- Terminality is exactly translation invariant. -/
theorem terminal_translate_iff
    (v : Position d) (S : System d Label) (assembly : S.State) :
    (translateSystem v S).Terminal (translateState v S assembly) ↔
      S.Terminal assembly := by
  constructor
  · intro htranslated
    change ∀ after, ¬(translateSystem v S).OneStep
      (translateState v S assembly) after at htranslated
    change ∀ after, ¬S.OneStep assembly after
    intro after hstep
    exact htranslated (translateState v S after)
      ((oneStep_translate_iff v S assembly after).mpr hstep)
  · intro hsource
    change ∀ after, ¬S.OneStep assembly after at hsource
    change ∀ after, ¬(translateSystem v S).OneStep
      (translateState v S assembly) after
    intro after hstep
    have hback := (oneStep_untranslate_iff v S
      (translateState v S assembly) after).mpr hstep
    apply hsource (untranslateState v S after)
    simpa using hback

/-- Terminality reflected from an arbitrary translated-system legal state. -/
theorem terminal_untranslate_iff
    (v : Position d) (S : System d Label)
    (assembly : (translateSystem v S).State) :
    S.Terminal (untranslateState v S assembly) ↔
      (translateSystem v S).Terminal assembly := by
  have h := (terminal_translate_iff v S
    (untranslateState v S assembly)).symm
  simpa using h

end TranslationDynamics
end ATAM
end Tile
