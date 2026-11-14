/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.TwoHAM.Basic
import Tile.MRW20.Theorem11

/-!
# MRW20 Corollary 1.2: conditional finite-prefix 2HAM forms

Base proof compiled in the accepted build (standard axioms).
The inclusive-width update spends the same box-exit slack and one-edge tail bound.

The Shield lemma is an explicit premise of both theorems in this module. The unconditional forms
`corollary_1_2`, `corollary_1_2_ray` (and their omega versions) apply them to the proved `lemma_3_1`
in `Tile/MRW20/Corollary12Headline.lean`.
-/

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

@[simp]
theorem singletonAssembly_val
    (H : TwoHAM.System d Label)
    (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) :
    (H.singletonAssembly p t ht).1 =
      ATAM.System.SingletonRoot.raw p t := rfl

/-- Inventory singletons are leaves of finite 2HAM production. -/
theorem singleton_producible
    (H : TwoHAM.System d Label)
    (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) :
    H.Producible (H.classOf (H.singletonAssembly p t ht)) :=
  .initial ⟨p, t, ht, rfl⟩

/-- Every tile in an occurring path belongs to the inventory. -/
theorem tile_mem_of_pathProducible
    (H : TwoHAM.System d Label)
    (P : TypedPath d H.glue.interactionLaw)
    (hP : H.PathProducible P) :
    ∀ z ∈ P.nodes, z.2 ∈ H.tileSet := by
  intro z hz
  rcases hP with ⟨A, _hA, α, _hclass, v, hcontains⟩
  exact α.2.1 _ _ (hcontains z hz)

/-- This raw-configuration lemma has no system parameter. -/
theorem nonoverlap_singleton_of_vacant
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    Nonoverlap α (ATAM.System.SingletonRoot.raw p t) := by
  intro q
  by_cases hqp : q = p
  · subst q
    exact Or.inl hfree
  · exact Or.inr (ATAM.System.SingletonRoot.raw_of_ne t hqp)

/-- Singleton overlay is the supplied fresh one-cell placement. -/
theorem overlay_singleton_eq_place
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    overlay α (ATAM.System.SingletonRoot.raw p t) =
      α.place p t := by
  have hfreeVal : α p = none := hfree
  funext q
  by_cases hqp : q = p
  · subst q
    simp only [overlay, hfreeVal,
      ATAM.System.SingletonRoot.raw_root,
      Configuration.place_same]
  · change
      (match α q with
        | some candidate => some candidate
        | none => ATAM.System.SingletonRoot.raw p t q) =
      (α.place p t) q
    rw [ATAM.System.SingletonRoot.raw_of_ne t hqp,
      Configuration.place_of_ne α t hqp]
    cases α q <;> rfl

/-- Temperature-one aTAM, with the same inventory and singleton seed. -/
def singletonSeedATAM
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    ATAM.System d Label where
  glue := H.glue
  tileSet := H.tileSet
  seed := ATAM.System.SingletonRoot.raw parent.1 parent.2
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [ATAM.System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.2.1
  seed_usesOnly :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.1
  seed_stable :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.2.2

theorem singletonSeedATAM_temperatureOne
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    (H.singletonSeedATAM parent hparent).TemperatureOne := rfl

theorem singletonSeedATAM_seed_ncard
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    (H.singletonSeedATAM parent hparent).seed.support.ncard = 1 := by
  change
    (ATAM.System.SingletonRoot.raw parent.1 parent.2).support.ncard = 1
  rw [ATAM.System.SingletonRoot.raw_support, Set.ncard_singleton]

/-- Forget the distinguished seed while preserving the raw assembly. -/
def asAssembly
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    (α : (H.singletonSeedATAM parent hparent).State) :
    H.Assembly :=
  ⟨α.1, α.2.1, α.2.2.1, α.2.2.2⟩

@[simp]
theorem asAssembly_val
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    (α : (H.singletonSeedATAM parent hparent).State) :
    (H.asAssembly parent hparent α).1 = α.1 := rfl

/-- One actual aTAM step transfers from an already finitely producible
predecessor. The output subtype supplies stable-union legality. -/
theorem producible_step
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {α β : (H.singletonSeedATAM parent hparent).State}
    (hα : H.Producible
      (H.classOf (H.asAssembly parent hparent α)))
    (hstep : (H.singletonSeedATAM parent hparent).OneStep α β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  rcases hstep with ⟨p, t, ht, hfree, hβ⟩
  have htH : t ∈ H.tileSet := ht
  have hsingle :
      H.Producible (H.classOf (H.singletonAssembly p t htH)) :=
    H.singleton_producible p t htH
  have hcombine : H.Combines
      (H.classOf (H.asAssembly parent hparent α))
      (H.classOf (H.singletonAssembly p t htH))
      (H.classOf (H.asAssembly parent hparent β)) := by
    refine ⟨H.asAssembly parent hparent α,
      H.singletonAssembly p t htH,
      H.asAssembly parent hparent β,
      rfl, rfl, rfl, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · change Nonoverlap α.1
        ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero]
      exact nonoverlap_singleton_of_vacant α.1 p t hfree
    · change β.1 =
        overlay α.1
          ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero,
        overlay_singleton_eq_place α.1 p t hfree]
      exact hβ
  exact FinitelyProducible.combine hα hsingle hcombine

/-- Transfer precisely the displayed finite history from the singleton seed. -/
theorem producible_of_finiteProduces
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {β : (H.singletonSeedATAM parent hparent).State}
    (hβ : (H.singletonSeedATAM parent hparent).FiniteProduces
      (H.singletonSeedATAM parent hparent).seedState β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  let S := H.singletonSeedATAM parent hparent
  change Relation.ReflTransGen S.OneStep S.seedState β at hβ
  induction hβ with
  | refl =>
      have heq :
          H.asAssembly parent hparent S.seedState =
            H.singletonAssembly parent.1 parent.2 hparent := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact H.singleton_producible parent.1 parent.2 hparent
  | @tail middle finish hprefix hstep ih =>
      exact H.producible_step parent hparent ih hstep

end System
end TwoHAM

namespace ATAM
namespace Paths
namespace TypedPath

variable {d : ℕ} {PortState : Type*}
  {law : Model.InteractionLaw PortState}

/-- Delete the first node, retaining a nonempty typed path. -/
def tailPath (P : TypedPath d law) (hlen : 2 ≤ P.nodes.length) :
    TypedPath d law where
  nodes := P.nodes.drop 1
  ne_nil := by
    intro hnil
    have hlenZero := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at hlenZero
    omega
  simple := P.simple.drop 1

@[simp]
theorem tailPath_nodes (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    (P.tailPath hlen).nodes = P.nodes.drop 1 := rfl

theorem nodes_eq_head_cons_tailPath (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    P.nodes = P.head :: (P.tailPath hlen).nodes := by
  cases hnodes : P.nodes with
  | nil => exact (P.ne_nil hnodes).elim
  | cons z zs =>
      simp [TypedPath.head, tailPath, hnodes]

theorem head_step_tailPath (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    PositiveRouteStep law P.head (P.tailPath hlen).head := by
  have hstep := P.chain.getElem 0 (by omega)
  rw [P.head_eq_getElem, (P.tailPath hlen).head_eq_getElem]
  simpa only [tailPath_nodes, List.getElem_drop, Nat.add_zero] using hstep

end TypedPath
end Paths
end ATAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- The printed Corollary 1.2 bound. -/
def corollary12Bound (t : ℕ) : ℕ :=
  (88 * t) ^ (4 * t + 1)

/-- Positive coordinate diameter requires two distinct occurrences. -/
theorem two_le_length_of_extent
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) {axis : Fin 2} {B : ℤ}
    (hB : 0 < B) (hlarge : ExtentAtLeast P.nodes axis B) :
    2 ≤ P.nodes.length := by
  cases hnodes : P.nodes with
  | nil => exact (P.ne_nil hnodes).elim
  | cons z zs =>
      cases zs with
      | nil =>
          rcases hlarge with ⟨x, hx, y, hy, hxy⟩
          simp only [hnodes, List.mem_singleton] at hx hy
          subst x
          subst y
          have hzero : B ≤ 0 := by simpa using hxy
          omega
      | cons z' zs' =>
          simp [hnodes]

/-- Removing the first unit-grid edge loses at most one unit of diameter. -/
theorem extentAtLeast_tail
    {law : Model.InteractionLaw (GluePort Label)}
    {P Q : TypedPath 2 law}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hstep : PositiveRouteStep law P.head Q.head)
    {axis : Fin 2} {A B : ℤ}
    (hlarge : ExtentAtLeast P.nodes axis B)
    (hB : 0 < B) (hbound : A + 1 ≤ B) :
    ExtentAtLeast Q.nodes axis A := by
  have hd : |Q.head.1 axis - P.head.1 axis| ≤ 1 := by
    have hforward := PositiveRouteStep.coord_le hstep axis
    have hbackward := PositiveRouteStep.le_coord hstep axis
    rw [abs_le]
    constructor <;> omega
  have replaceHead : ∀ z ∈ Q.nodes,
      B ≤ |z.1 axis - P.head.1 axis| →
      A ≤ |z.1 axis - Q.head.1 axis| := by
    intro z hz hfar
    have htriangle :
        |z.1 axis - P.head.1 axis| ≤
          |z.1 axis - Q.head.1 axis| +
            |Q.head.1 axis - P.head.1 axis| := by
      calc
        |z.1 axis - P.head.1 axis| =
            |(z.1 axis - Q.head.1 axis) +
              (Q.head.1 axis - P.head.1 axis)| := by
                congr 1
                ring
        _ ≤ |z.1 axis - Q.head.1 axis| +
              |Q.head.1 axis - P.head.1 axis| := abs_add_le _ _
    omega
  rcases hlarge with ⟨x, hx, y, hy, hxy⟩
  rw [hcons] at hx hy
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases List.mem_cons.mp hy with rfl | hy
    · have hzero : B ≤ 0 := by simpa using hxy
      omega
    · exact ⟨Q.head, Q.head_mem, y, hy, replaceHead y hy hxy⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · have hfar : B ≤ |x.1 axis - P.head.1 axis| := by
        simpa only [abs_sub_comm] using hxy
      have hnew := replaceHead x hx hfar
      exact ⟨x, hx, Q.head, Q.head_mem, by
        simpa only [abs_sub_comm] using hnew⟩
    · exact ⟨x, hx, y, hy, by omega⟩

/-- The larger bound pays for the singleton seed and deletion of the head. -/
theorem theorem11Bound_one_succ_le_corollary12Bound
    (t : ℕ) (ht : 1 ≤ t) :
    theorem11Bound t 1 + 1 ≤ corollary12Bound t := by
  have hpower : 1 ≤ (8 * t) ^ (4 * t + 1) :=
    Nat.one_le_pow _ _ (by omega)
  have hfactor : 12 ≤ 11 ^ (4 * t + 1) := by
    calc
      12 ≤ 11 ^ 2 := by norm_num
      _ ≤ 11 ^ (4 * t + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfactorization :
      (88 * t) ^ (4 * t + 1) =
        11 ^ (4 * t + 1) * (8 * t) ^ (4 * t + 1) := by
    rw [show 88 * t = 11 * (8 * t) by ring, mul_pow]
  change
    (8 * t) ^ (4 * t + 1) * 11 + 1 ≤
      (88 * t) ^ (4 * t + 1)
  rw [hfactorization]
  calc
    (8 * t) ^ (4 * t + 1) * 11 + 1
        ≤ (8 * t) ^ (4 * t + 1) * 11 +
            (8 * t) ^ (4 * t + 1) :=
          Nat.add_le_add_left hpower _
    _ = 12 * (8 * t) ^ (4 * t + 1) := by ring
    _ ≤ 11 ^ (4 * t + 1) * (8 * t) ^ (4 * t + 1) :=
      Nat.mul_le_mul_right _ hfactor

theorem corollary12Bound_pos (t : ℕ) (ht : 1 ≤ t) :
    0 < corollary12Bound t := by
  unfold corollary12Bound
  exact pow_pos (by omega) _

/-- The original head becomes the seed; simplicity makes the tail
seed-disjoint, and the first original bond supplies its anchor. -/
theorem produciblePath_singletonSeed
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hP : H.PathProducible P)
    (hcons : P.nodes = P.head :: Q.nodes)
    (hstep : PositiveRouteStep H.glue.interactionLaw P.head Q.head)
    (hhead : P.head.2 ∈ H.tileSet) :
    ProduciblePath (H.singletonSeedATAM P.head hhead) Q := by
  refine ⟨P.head, ?_⟩
  refine
    { parent_occupied := ?_
      parent_step := hstep
      inventory := ?_
      vacant := ?_ }
  · change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 P.head.1 =
      some P.head.2
    exact ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2
  · intro z hz
    exact H.tile_mem_of_pathProducible P hP z
      (by rw [hcons]; exact List.mem_cons_of_mem _ hz)
  · intro z hz
    change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 z.1 = none
    have hnodup := P.nodup
    rw [hcons] at hnodup
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hzpos : z.1 ∈ Q.nodes.map Prod.fst :=
      List.mem_map.mpr ⟨z, hz, rfl⟩
    have hne : z.1 ≠ P.head.1 := by
      intro heq
      exact hnodup.1 (heq ▸ hzpos)
    exact ATAM.System.SingletonRoot.raw_of_ne P.head.2 hne

/-- A ray anchor in the singleton-seed reduction is exactly the original head. -/
theorem rayAnchor_eq_head
    (H : TwoHAM.System 2 Label)
    {P : TypedPath 2 H.glue.interactionLaw}
    (hhead : P.head.2 ∈ H.tileSet)
    {parent : Node 2 (GluePort Label)}
    {R : TypedRay 2 H.glue.interactionLaw}
    (h : RayAnchored (H.singletonSeedATAM P.head hhead)
      (H.singletonSeedATAM P.head hhead).seedState parent R) :
    parent = P.head := by
  have hp := h.parent_occupied
  change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 parent.1 =
    some parent.2 at hp
  have hpos : parent.1 = P.head.1 := by
    by_contra hne
    rw [ATAM.System.SingletonRoot.raw_of_ne P.head.2 hne] at hp
    contradiction
  have htile : parent.2 = P.head.2 := by
    rw [hpos, ATAM.System.SingletonRoot.raw_root] at hp
    exact (Option.some.inj hp).symm
  exact Prod.ext hpos htile

/-- Prepend a fresh parent along a positive bond. -/
def prependRay
    {law : Model.InteractionLaw (GluePort Label)}
    (parent : Node 2 (GluePort Label))
    (R : TypedRay 2 law)
    (havoid : ∀ n, (R.node n).1 ≠ parent.1)
    (hstep : PositiveRouteStep law parent (R.node 0)) :
    TypedRay 2 law where
  node
    | 0 => parent
    | n + 1 => R.node n
  injective := by
    intro x y hxy
    cases x with
    | zero =>
        cases y with
        | zero => rfl
        | succ y =>
            exact False.elim (havoid y hxy.symm)
    | succ x =>
        cases y with
        | zero =>
            exact False.elim (havoid x hxy)
        | succ y =>
            exact congrArg Nat.succ (R.injective hxy)
  step := by
    intro n
    cases n with
    | zero => exact hstep
    | succ n => exact R.step n

/-- Shift both pump indices after restoring the original first node.
This is equality of typed words, including the entire original prefix. -/
theorem pumpWord_cons_shift
    {law : Model.InteractionLaw (GluePort Label)}
    {P Q : TypedPath 2 law}
    (hcons : P.nodes = P.head :: Q.nodes)
    (i j : ℕ) (hij : i < j) (hj : j < Q.nodes.length) :
    ∃ hij' : i + 1 < j + 1,
      ∃ hj' : j + 1 < P.nodes.length,
        P.pumpWord (i + 1) (j + 1) hij' hj' =
          fun n =>
            match n with
            | 0 => P.head
            | r + 1 => Q.pumpWord i j hij hj r := by
  have hij' : i + 1 < j + 1 := by omega
  have hj' : j + 1 < P.nodes.length := by
    rw [hcons]
    simp only [List.length_cons]
    omega
  refine ⟨hij', hj', ?_⟩
  have hv :
      P.pumpVector (i + 1) (j + 1) (by omega) hj' =
        Q.pumpVector i j (by omega) hj := by
    simp only [TypedPath.pumpVector, hcons, List.getElem_cons_succ]
  funext n
  cases n with
  | zero =>
      change P.pumpWord (i + 1) (j + 1) hij' hj' 0 = P.head
      rw [P.pumpWord_of_le (i + 1) (j + 1) hij' hj' (by omega),
        P.head_eq_getElem]
  | succ n =>
      change P.pumpWord (i + 1) (j + 1) hij' hj' (n + 1) =
        Q.pumpWord i j hij hj n
      by_cases hn : n ≤ i
      · rw [P.pumpWord_of_le (i + 1) (j + 1) hij' hj'
            (show n + 1 ≤ i + 1 by omega),
          Q.pumpWord_of_le i j hij hj hn]
        simp only [hcons, List.getElem_cons_succ]
      · rcases pump_decomp hij (show i < n by omega) with
          ⟨s, r, hr, rfl⟩
        have hd : (j + 1) - (i + 1) = j - i := by omega
        have harg :
            i + 1 + ((j - i) * s + r) + 1 =
              (i + 1) + 1 +
                (((j + 1) - (i + 1)) * s + r) := by
          rw [hd]
          omega
        rw [harg,
          P.pumpWord_eq (i + 1) (j + 1) hij' hj' s r
            (by simpa only [hd] using hr),
          Q.pumpWord_eq i j hij hj s r hr,
          hv]
        have hidx :
            (i + 1) + 1 + r = (i + 1 + r) + 1 := by omega
        simp only [hidx, hcons, List.getElem_cons_succ]

/-- Prepend the persistent singleton seed to the aTAM pumping ray.
Each finite prefix receives a finite 2HAM occurrence witness. -/
theorem prefixPumpable_of_aTAM
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hhead : P.head.2 ∈ H.tileSet)
    (hpump : Pumpable (H.singletonSeedATAM P.head hhead) Q) :
    H.PrefixPumpable P := by
  rcases hpump with ⟨i, j, hij, hj, parent, R, hR, hanch⟩
  have hparent : parent = P.head :=
    rayAnchor_eq_head H (P := P) hhead hanch
  subst parent
  have havoid : ∀ n, (R.node n).1 ≠ P.head.1 := by
    intro n heq
    have hvac := hanch.vacant n
    change ATAM.System.SingletonRoot.raw P.head.1 P.head.2
      (R.node n).1 = none at hvac
    rw [heq, ATAM.System.SingletonRoot.raw_root] at hvac
    contradiction
  let R' : TypedRay 2 H.glue.interactionLaw :=
    prependRay P.head R havoid hanch.parent_step
  obtain ⟨hij', hj', hshift⟩ :=
    pumpWord_cons_shift (P := P) (Q := Q) hcons i j hij hj
  have hR' :
      R'.node = P.pumpWord (i + 1) (j + 1) hij' hj' := by
    calc
      R'.node =
          (fun n =>
            match n with
            | 0 => P.head
            | r + 1 => Q.pumpWord i j hij hj r) := by
              funext n
              cases n with
              | zero => rfl
              | succ n =>
                  change R.node n = Q.pumpWord i j hij hj n
                  exact congrFun hR n
      _ = P.pumpWord (i + 1) (j + 1) hij' hj' := hshift.symm
  refine ⟨i + 1, j + 1, hij', hj', R', hR', ?_⟩
  intro n
  let S := H.singletonSeedATAM P.head hhead
  have hprefix :
      Anchored S S.seedState P.head (R.prefixPath n) :=
    rayAnchored_prefixPath hanch n
  obtain ⟨β, hrun, hfin, hplaced, hoff⟩ :=
    anchored_placementRun S (by rfl) hprefix
  have hprod :
      H.Producible
        (H.classOf (H.asAssembly P.head hhead β)) :=
    H.producible_of_finiteProduces P.head hhead hfin
  refine ⟨H.classOf (H.asAssembly P.head hhead β), hprod,
    H.asAssembly P.head hhead β, rfl, 0, ?_⟩
  intro z hz
  change z ∈ (List.range (n + 1)).map R'.node at hz
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hrbound : r < n + 1 := List.mem_range.mp hr
  cases r with
  | zero =>
      have hseedLe :=
        ATAM.System.FiniteProduces.isSubconfiguration S hfin
      have hroot : β.1 P.head.1 = some P.head.2 :=
        hseedLe P.head.1 P.head.2
          (ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2)
      change β.1 (Position.translate 0 P.head.1) = some P.head.2
      simpa [Position.translate] using hroot
  | succ r =>
      have hrmem : R.node r ∈ (R.prefixPath n).nodes := by
        rw [TypedRay.prefixPath_nodes]
        exact List.mem_map.mpr
          ⟨r, List.mem_range.mpr (by omega), rfl⟩
      change β.1 (Position.translate 0 (R.node r).1) =
        some (R.node r).2
      simpa [Position.translate] using hplaced (R.node r) hrmem

/-- Lift a finite aTAM tail conflict using the same assembly and frame.
Seed persistence supplies agreement exactly at the original head. -/
theorem fragile2HAM_of_aTAM
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hhead : P.head.2 ∈ H.tileSet)
    (hfragile : FragilePath (H.singletonSeedATAM P.head hhead) Q) :
    H.Fragile2HAM P := by
  rcases hfragile with ⟨β, hfin, hc⟩
  let S := H.singletonSeedATAM P.head hhead
  have hproduced :
      H.Producible (H.classOf (H.asAssembly P.head hhead β)) :=
    H.producible_of_finiteProduces P.head hhead hfin
  have hsub : ∀ z ∈ Q.nodes, z ∈ P.nodes := by
    intro z hz
    rw [hcons]
    exact List.mem_cons_of_mem _ hz
  have hcP : Conflict β.1 P.nodes :=
    conflict_of_subword hsub hc
  have hheadβ : β.1 P.head.1 = some P.head.2 :=
    (ATAM.System.FiniteProduces.isSubconfiguration S hfin)
      P.head.1 P.head.2
      (ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2)
  refine ⟨H.classOf (H.asAssembly P.head hhead β), hproduced,
    H.asAssembly P.head hhead β, rfl, 0, ?_, ?_⟩
  · simpa [Position.translate] using hheadβ
  · change Conflict β.1 (P.nodes.translate 0)
    have hmap : P.nodes.translate 0 = P.nodes := by
      unfold TypedWord.translate
      conv_rhs => rw [← List.map_id P.nodes]
      exact List.map_congr_left (fun n _ => Node.translate_zero n)
    rw [hmap]
    exact hcP

/-- MRW20 Corollary 1.2, standard finite-prefix 2HAM semantics,
conditional on the compiled Shield lemma interface. -/
theorem corollary_1_2_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (P : TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      ExtentAtLeast P.nodes 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.PrefixPumpable P ∨ H.Fragile2HAM P := by
  have hhead : P.head.2 ∈ H.tileSet :=
    H.tile_mem_of_pathProducible P hP P.head P.head_mem
  have ht : 1 ≤ H.tileSet.card :=
    Finset.card_pos.mpr ⟨P.head.2, hhead⟩
  have hconstNat :
      theorem11Bound H.tileSet.card 1 + 1 ≤ corollary12Bound H.tileSet.card :=
    theorem11Bound_one_succ_le_corollary12Bound H.tileSet.card ht
  have hmainPos : 0 < theorem11Bound H.tileSet.card 1 := by
    have hkey := two_mul_radius_le_theorem11Bound H.tileSet.card 1 ht
    omega
  have hBnat : 1 < corollary12Bound H.tileSet.card := by omega
  have hB : (0 : ℤ) < (corollary12Bound H.tileSet.card : ℤ) - 1 := by
    have hcast : (1 : ℤ) < corollary12Bound H.tileSet.card := by exact_mod_cast hBnat
    omega
  have hlen : 2 ≤ P.nodes.length := by
    rcases hlarge with hx | hy
    · exact two_le_length_of_extent P hB hx
    · exact two_le_length_of_extent P hB hy
  let Q : TypedPath 2 H.glue.interactionLaw := P.tailPath hlen
  have hcons : P.nodes = P.head :: Q.nodes :=
    P.nodes_eq_head_cons_tailPath hlen
  have hstep : PositiveRouteStep H.glue.interactionLaw P.head Q.head :=
    P.head_step_tailPath hlen
  have hconst :
      ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) + 1 ≤
        (corollary12Bound H.tileSet.card : ℤ) - 1 := by
    have hcast : (theorem11Bound H.tileSet.card 1 : ℤ) + 1 ≤
        corollary12Bound H.tileSet.card := by exact_mod_cast hconstNat
    omega
  have hlargeQ :
      ExtentAtLeast Q.nodes 0 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) := by
    rcases hlarge with hx | hy
    · exact Or.inl
        (extentAtLeast_tail (P := P) (Q := Q) hcons hstep hx hB hconst)
    · exact Or.inr
        (extentAtLeast_tail (P := P) (Q := Q) hcons hstep hy hB hconst)
  let S := H.singletonSeedATAM P.head hhead
  have htemp : S.TemperatureOne := rfl
  have hQ : ProduciblePath S Q :=
    produciblePath_singletonSeed H (P := P) (Q := Q)
      hP hcons hstep hhead
  have hseedCard : S.seed.support.ncard = 1 :=
    H.singletonSeedATAM_seed_ncard P.head hhead
  have hlargeS :
      ExtentAtLeast Q.nodes 0
          ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1
          ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) := by
    rw [hseedCard]
    change
      ExtentAtLeast Q.nodes 0 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1)
    exact hlargeQ
  rcases theorem_1_1_finite_of_shieldLemma
      shieldLemma S htemp Q hQ hlargeS with hpump | hfragile
  · exact Or.inl
      (prefixPumpable_of_aTAM H (P := P) (Q := Q) hcons hhead hpump)
  · exact Or.inr
      (fragile2HAM_of_aTAM H (P := P) (Q := Q) hcons hhead hfragile)

/-- A prefix conflict is a ray conflict with unchanged representative,
translation vector, and root at ray node zero. -/
theorem rayFragile2HAM_of_prefix
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (k : ℕ)
    (hfragile : H.Fragile2HAM (R.prefixPath k)) :
    H.RayFragile2HAM R := by
  rcases hfragile with ⟨A, hA, α, hclass, v, hroot, hc⟩
  have hhead : (R.prefixPath k).head = R.node 0 := by
    rw [TypedPath.head_eq_getElem]
    simp [TypedRay.prefixPath_nodes]
  refine ⟨A, hA, α, hclass, v, ?_, ?_⟩
  · simpa only [hhead] using hroot
  · rcases hc with ⟨z, hz, t, ht, hne⟩
    change z ∈ (R.prefixPath k).nodes.map (Node.translate v) at hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [TypedRay.prefixPath_nodes] at hw
    rcases List.mem_map.mp hw with ⟨n, hn, rfl⟩
    exact ⟨n, t, ht, hne⟩

/-- The ray-source corollary follows from one prefix containing both
extent witnesses; the production meaning remains finite-prefix production. -/
theorem corollary_1_2_ray_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R := by
  obtain ⟨k, hk⟩ :
      ∃ k,
        ExtentAtLeast (R.prefixPath k).nodes 0
            ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        ExtentAtLeast (R.prefixPath k).nodes 1
            ((corollary12Bound H.tileSet.card : ℤ) - 1) := by
    rcases hlarge with hx | hy
    · obtain ⟨k, hk⟩ := hx.prefixPath
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := hy.prefixPath
      exact ⟨k, Or.inr hk⟩
  rcases corollary_1_2_of_shieldLemma
      shieldLemma H (R.prefixPath k) (hR k) hk with hpump | hfragile
  · exact Or.inl ⟨k, hpump⟩
  · exact Or.inr (rayFragile2HAM_of_prefix H R k hfragile)

end MRW20
end Tile
