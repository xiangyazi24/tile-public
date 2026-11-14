/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Corollary12

/-!
# MRW20 Corollary 1.2: the separate omega conclusions

compiled unchanged.

One singleton-seeded run supplies exact finite ray prefixes in a fixed
coordinate frame. Their concrete monotone union is legal at temperature
one and witnesses the separate OmegaLimit semantics.
-/

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A value-exact description of a finite ray prefix identifies its raw
assembly with the compiled typed-word assembly. -/
theorem ray_prefix_eq_asm
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay d law) (n : ℕ)
    (α : RawAssembly d (GluePort Label))
    (hexact : ∀ x t,
      α x = some t ↔ ∃ k, k ≤ n ∧ R.node k = (x, t)) :
    α = (R.prefixPath n).nodes.asm := by
  funext x
  cases hraw : α x with
  | none =>
      cases hasm : (R.prefixPath n).nodes.asm x with
      | none => rfl
      | some t =>
          have hmem : (x, t) ∈ (R.prefixPath n).nodes :=
            TypedWord.mem_of_asm_eq_some hasm
          rw [TypedRay.prefixPath_nodes] at hmem
          rcases List.mem_map.mp hmem with ⟨k, hk, hnode⟩
          have hkn : k ≤ n := by
            have hkrange := List.mem_range.mp hk
            omega
          have hvalue : α x = some t :=
            (hexact x t).mpr ⟨k, hkn, hnode⟩
          rw [hraw] at hvalue
          contradiction
  | some t =>
      rcases (hexact x t).mp hraw with ⟨k, hk, hnode⟩
      have hmem : (x, t) ∈ (R.prefixPath n).nodes := by
        rw [TypedRay.prefixPath_nodes]
        exact List.mem_map.mpr
          ⟨k, List.mem_range.mpr (by omega), hnode⟩
      have hvalue : (R.prefixPath n).nodes.asm x = some t :=
        TypedWord.asm_of_mem (R.prefixPath n).nodup hmem
      exact hvalue.symm

/-- Exact finite prefixes in one fixed frame.

The first ray node is the singleton seed. The tail ray adds one node
at each step. Stage n is precisely the original prefix through index n.
Each finite 2HAM history is obtained from that same aTAM run. -/
theorem exists_exact_ray_prefixes
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R) :
    ∃ f : ℕ → H.Assembly,
      (∀ n, H.Producible (H.classOf (f n))) ∧
      (∀ n, SubRaw (f n).1 (f (n + 1)).1) ∧
      (∀ n x t,
        (f n).1 x = some t ↔
          ∃ k, k ≤ n ∧ R.node k = (x, t)) ∧
      (∀ n, (f n).1 = (R.prefixPath n).nodes.asm) := by
  classical
  have hinventory : ∀ n, (R.node n).2 ∈ H.tileSet := by
    intro n
    exact H.tile_mem_of_pathProducible
      (R.prefixPath n) (hR n) (R.node n)
      (MRW20.mem_prefixPath_nodes R n)
  let S := H.singletonSeedATAM (R.node 0) (hinventory 0)
  let T : TypedRay d H.glue.interactionLaw :=
    { node := fun n => R.node (n + 1)
      injective := by
        intro i j hij
        have hsucc : i + 1 = j + 1 := R.injective hij
        omega
      step := fun n => R.step (n + 1) }
  have hanch : RayAnchored S S.seedState (R.node 0) T := by
    refine
      { parent_occupied := ?_
        parent_step := ?_
        inventory := ?_
        vacant := ?_ }
    · change ATAM.System.SingletonRoot.raw
        (R.node 0).1 (R.node 0).2 (R.node 0).1 =
          some (R.node 0).2
      exact ATAM.System.SingletonRoot.raw_root
        (R.node 0).1 (R.node 0).2
    · exact R.step 0
    · intro n
      exact hinventory (n + 1)
    · intro n
      change ATAM.System.SingletonRoot.raw
        (R.node 0).1 (R.node 0).2 (R.node (n + 1)).1 = none
      apply ATAM.System.SingletonRoot.raw_of_ne
      intro heq
      have hindex : n + 1 = 0 := R.injective heq
      omega
  let run : S.OmegaSequence S.seedState :=
    hanch.omegaSequence rfl
  have hstage :
      ∀ n, RayAnchored.Stage S S.seedState T n (run.state n) :=
    fun n => (hanch.stages rfl n).2
  have hfinite :
      ∀ n, S.FiniteProduces S.seedState (run.state n) := by
    intro n
    exact Model.Dynamics.OmegaRun.finiteProduces_state run n
  have hroot :
      ∀ n, (run.state n).1 (R.node 0).1 =
        some (R.node 0).2 := by
    intro n
    exact (ATAM.System.FiniteProduces.isSubconfiguration S (hfinite n))
      (R.node 0).1 (R.node 0).2
      (ATAM.System.SingletonRoot.raw_root
        (R.node 0).1 (R.node 0).2)
  let f : ℕ → H.Assembly := fun n =>
    H.asAssembly (R.node 0) (hinventory 0) (run.state n)
  have hexact :
      ∀ n x t, (f n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t) := by
    intro n x t
    change
      (run.state n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t)
    constructor
    · intro hx
      by_cases htail :
          ∃ k, k < n ∧ (R.node (k + 1)).1 = x
      · rcases htail with ⟨k, hk, hkx⟩
        have hplaced :
            (run.state n).1 (R.node (k + 1)).1 =
              some (R.node (k + 1)).2 :=
          (hstage n).placed k hk
        rw [hkx] at hplaced
        have htile : (R.node (k + 1)).2 = t :=
          Option.some.inj (hplaced.symm.trans hx)
        exact ⟨k + 1, by omega, Prod.ext hkx htile⟩
      · have hoff :
            (run.state n).1 x = S.seedState.1 x :=
          (hstage n).off x (by
            intro k hk heq
            exact htail ⟨k, hk, heq⟩)
        have hseed :
            ATAM.System.SingletonRoot.raw
              (R.node 0).1 (R.node 0).2 x = some t :=
          hoff.symm.trans hx
        have hpos : x = (R.node 0).1 := by
          by_contra hne
          rw [ATAM.System.SingletonRoot.raw_of_ne
            (R.node 0).2 hne] at hseed
          contradiction
        have htile : (R.node 0).2 = t := by
          rw [hpos, ATAM.System.SingletonRoot.raw_root] at hseed
          exact Option.some.inj hseed
        exact ⟨0, Nat.zero_le n, Prod.ext hpos.symm htile⟩
    · rintro ⟨k, hk, hnode⟩
      have hvalue :
          (run.state n).1 (R.node k).1 = some (R.node k).2 := by
        cases k with
        | zero => exact hroot n
        | succ k =>
            exact (hstage n).placed k (by omega)
      rw [hnode] at hvalue
      exact hvalue
  refine ⟨f, ?_, ?_, hexact, ?_⟩
  · intro n
    exact H.producible_of_finiteProduces
      (R.node 0) (hinventory 0) (hfinite n)
  · intro n x t hx
    exact (ATAM.System.OneStep.isSubconfiguration S (run.step n))
      x t hx
  · intro n
    exact ray_prefix_eq_asm R n (f n).1 (hexact n)

/-- A nested sequence of legal, finitely produced concrete assemblies has
a legal temperature-one pointwise union in the separate omega semantics.
The stability proof passes through positive-bond connectivity. -/
theorem omegaLimit_of_nested
    (H : TwoHAM.System d Label)
    (f : ℕ → H.Assembly)
    (hprod : ∀ n, H.Producible (H.classOf (f n)))
    (hmono : ∀ n, SubRaw (f n).1 (f (n + 1)).1) :
    ∃ α : H.Assembly,
      H.OmegaLimit α ∧
        ∀ x t, α.1 x = some t ↔ ∃ n, (f n).1 x = some t := by
  let chain :
      Configuration.OmegaChain (Position d)
        (TileType d (GluePort Label)) :=
    { state := fun n => (f n).1
      mono_succ := hmono }
  have huses : UsesOnly H.tileSet chain.limit := by
    intro x t hx
    rcases (chain.limit_eq_some_iff x t).mp hx with ⟨n, hn⟩
    exact (f n).2.1 x t hn
  have hassembly : IsAssembly chain.limit := by
    constructor
    · exact chain.limit_support_nonempty (n := 0)
        (f 0).2.2.1.nonempty
    · exact chain.connectedWithin_limit
        (fun n => (f n).2.2.1.connected)
  have hbinding :
      BindingConnected H.glue.interactionLaw chain.limit := by
    intro x hx y hy
    rw [chain.support_limit, Set.mem_iUnion] at hx hy
    rcases hx with ⟨m, hm⟩
    rcases hy with ⟨n, hn⟩
    let k := max m n
    have hmk : m ≤ k := Nat.le_max_left m n
    have hnk : n ≤ k := Nat.le_max_right m n
    have hxk : x ∈ (chain.state k).support :=
      (chain.mono hmk).support_mono hm
    have hyk : y ∈ (chain.state k).support :=
      (chain.mono hnk).support_mono hn
    have hconnected :
        BindingConnected H.glue.interactionLaw (chain.state k) :=
      bindingConnected_of_stable_one (f k).2.2.2
    have hpath := hconnected hxk hyk
    exact Relation.ReflTransGen.mono
      (restrictedBonded_mono
        (law := H.glue.interactionLaw)
        (chain.stage_le_limit k))
      x y hpath
  have hstable : Stable 1 H.glue.interactionLaw chain.limit :=
    stable_one_of_bindingConnected hbinding
  let α : H.Assembly :=
    ⟨chain.limit, huses, hassembly, hstable⟩
  have hunion :
      ∀ x t, α.1 x = some t ↔ ∃ n, (f n).1 x = some t := by
    intro x t
    exact chain.limit_eq_some_iff x t
  exact ⟨α, ⟨f, hprod, hmono, hunion⟩, hunion⟩

/-- The legal pointwise union of exact prefixes is exactly the original
ray. All representatives use the original frame; the translation is zero. -/
theorem omegaRayProducible_of_exact_prefixes
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (f : ℕ → H.Assembly)
    (hprod : ∀ n, H.Producible (H.classOf (f n)))
    (hmono : ∀ n, SubRaw (f n).1 (f (n + 1)).1)
    (hexact :
      ∀ n x t, (f n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t)) :
    H.OmegaRayProducible R := by
  obtain ⟨α, halimit, hunion⟩ :=
    H.omegaLimit_of_nested f hprod hmono
  refine ⟨α, halimit, 0, ?_⟩
  intro x t
  constructor
  · intro hx
    rcases (hunion x t).mp hx with ⟨n, hn⟩
    rcases (hexact n x t).mp hn with ⟨k, hkn, hk⟩
    exact ⟨k, by simpa only [sub_zero] using hk⟩
  · rintro ⟨k, hk⟩
    apply (hunion x t).mpr
    refine ⟨k, (hexact k x t).mpr ⟨k, le_rfl, ?_⟩⟩
    simpa only [sub_zero] using hk

/-- Occurrence-based prefix production supplies inventory membership.
An exact sequence is then constructed in one fixed frame and its legal
union witnesses the separately defined omega production predicate. -/
theorem prefixRayProducible_to_omega
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R) :
    H.OmegaRayProducible R := by
  obtain ⟨f, hprod, hmono, hexact, _hasm⟩ :=
    H.exists_exact_ray_prefixes R hR
  exact H.omegaRayProducible_of_exact_prefixes
    R f hprod hmono hexact

/-- The same pumped word acquires a coherent exact-ray omega witness. -/
theorem omegaPumpable_of_prefixPumpable
    (H : TwoHAM.System d Label)
    {P : TypedPath d H.glue.interactionLaw}
    (hP : H.PrefixPumpable P) :
    H.OmegaPumpable P := by
  rcases hP with ⟨i, j, hij, hj, R, hword, hprefix⟩
  exact ⟨i, j, hij, hj, R, hword,
    H.prefixRayProducible_to_omega R hprefix⟩

/-- Preserve the chosen source prefix and upgrade its pumping witness. -/
theorem rayOmegaPumpable_of_rayPrefixPumpable
    (H : TwoHAM.System d Label)
    {R : TypedRay d H.glue.interactionLaw}
    (hR : H.RayPrefixPumpable R) :
    H.RayOmegaPumpable R := by
  rcases hR with ⟨j, hj⟩
  exact ⟨j, H.omegaPumpable_of_prefixPumpable hj⟩

end System
end TwoHAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- The optional omega conclusion of Corollary 1.2, with the original
finite source assumptions and the explicit Shield lemma premise. -/
theorem corollary_1_2_omega_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (P : TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      ExtentAtLeast P.nodes 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.OmegaPumpable P ∨ H.Fragile2HAM P := by
  rcases corollary_1_2_of_shieldLemma
      shieldLemma H P hP hlarge with hpump | hfragile
  · exact Or.inl (H.omegaPumpable_of_prefixPumpable hpump)
  · exact Or.inr hfragile

/-- The optional omega conclusion for a prefix-producible ray source. -/
theorem corollary_1_2_ray_omega_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayOmegaPumpable R ∨ H.RayFragile2HAM R := by
  rcases corollary_1_2_ray_of_shieldLemma
      shieldLemma H R hR hlarge with hpump | hfragile
  · exact Or.inl (H.rayOmegaPumpable_of_rayPrefixPumpable hpump)
  · exact Or.inr hfragile

end MRW20
end Tile
