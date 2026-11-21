/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.InertSeedExtension

/-!
# Inert seed extensions: all producible states under a support bound

If every seed-rooted finite production of the base system stays inside one
finite set, every producible state of the extended system is a finite
production (its omega limit has finite support inside that set plus the extra
cells), so the projection theorem of `Tile.ATAM.InertSeedExtension` applies to
every producible state of the extended system.
-/

namespace Tile
namespace ATAM
namespace System
namespace InertSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label} (I : InertSeed S)

omit [DecidableEq Label] in
/-- The support of an overlay. -/
theorem support_overlay (X Y : RawAssembly d (GluePort Label)) :
    (overlay X Y).support = X.support ∪ Y.support := by
  ext p
  simp only [Configuration.mem_support, Set.mem_union]
  cases hx : X p with
  | none => rw [overlay_of_none hx]; simp
  | some u => rw [overlay_of_some hx]; simp

/-- Every seed-rooted finite production of the extended system stays inside the
base bound plus the extra cells. -/
theorem support_of_finite {F : Set (Geometry.Position d)}
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.FiniteProduces I.system.seedState B) :
    B.1.support ⊆ I.extra.support ∪ F := by
  obtain ⟨A, hA, -, hBA⟩ := I.projection hB
  rw [hBA, support_overlay]
  exact Set.union_subset_union_right _ (hbound A hA)

/-- **Omega collapse.**  Under a finite base bound every producible state of the
extended system is a seed-rooted finite production. -/
theorem finiteProduces_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B) :
    I.system.FiniteProduces I.system.seedState B := by
  apply Produces.toFiniteProduces_of_finite_result _ hB
  apply (I.extra_finite.union hF).subset
  rcases hB with hfin | ⟨run, rfl⟩
  · exact I.support_of_finite hbound hfin
  · intro p hp
    rw [run.limitState_val _, Configuration.mem_support] at hp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ p t).mp ht
    apply I.support_of_finite hbound (run.finiteProduces_state n)
    rw [Configuration.mem_support, hn]
    exact Option.some_ne_none _

/-- **Projection of every producible state** under a finite base bound. -/
theorem projection_of_producible {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧ I.Apart A.1 ∧
      B.1 = overlay I.extra A.1 :=
  I.projection (I.finiteProduces_of_bounded hF hbound hB)

end InertSeed
end System
end ATAM
end Tile

namespace Tile.ATAM.System.InertSeed
#print axioms support_overlay
#print axioms support_of_finite
#print axioms finiteProduces_of_bounded
#print axioms projection_of_producible
end Tile.ATAM.System.InertSeed
