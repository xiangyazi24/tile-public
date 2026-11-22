/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.InductionExamples
import Tile.MRW20.ResetClaimR

/-!
# Non-vacuity for row 36j, Claim R continued, on D5-3 W

On the fixture of `InductionExamples` (`stateG`: `(u, m, v) = (1, 2, 4)`, extremal contact
`extG = (1, 1, 4)`, `w = (2, 1)`) the Claim-R pattern holds with condition L and `¬Ẽ1`
(`P₃ + 2·w = P₉`), so every premise of `ClaimRContinue` is met.  The second extremal contact
over `[1, 4]` is `(a₂, t₂, b₂) = (3, 2, 9)` (the source analysis §4.2), and the second partial state
is built at `b₂ = 9 > v = 4` (the source analysis §4.2, `f₂` with level `3` and cutoff `−8`).
-/

namespace Tile
namespace MRW20
namespace ShieldExample

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- Condition L on D5-3 W: `P₃ + w = (4, 2)` is not a tile of `P_{1..10}`. -/
theorem hLG : NoIntermediateContact pathG 0 3 10 2 4 := by
  intro b h1 h2 d hd1 hd2 e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
  interval_cases b
  interval_cases d <;>
    simp [pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at e0 e1 <;> omega

/-- `¬Ẽ1` on D5-3 W: `P₃ + 2·w = P₉`. -/
theorem hEG : ¬NoHigherContact pathG 0 3 10 2 4 := fun hE =>
  hE 3 (by decide) (by decide) 2 le_rfl 9 (by decide) (by decide) (by decide)

/-- The second extremal contact over `[1, 4]` is `(3, 2, 9)` (the source analysis §4.2). -/
theorem ext2G : ExtremalContact pathG 0 3 10 1 4 3 2 9 where
  cand := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  max := by
    rintro a t q ⟨h1, h2, h3, h4, h5, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    interval_cases a <;> interval_cases q <;>
      simp [pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at e0 e1 <;> omega

/-- `claimR2_data` on D5-3 W: `2 < 3 < 4`, `t₂ = 2`, no contact from `(3, 4]`, `4 < 9`. -/
example : 2 < 3 ∧ 3 < 4 ∧ 2 ≤ 2 ∧ BlockNoContact pathG 0 3 10 3 4 ∧ 4 < 9 :=
  shieldG.claimR2_data domG stateG extG hLG (b' := 3) (q' := 2) (d := 9) (by decide) (by decide)
    le_rfl (by decide) (by decide) (by decide) ext2G

/-- The second partial state on D5-3 W at `b₂ = 9` (the source analysis §4.2). -/
example : PartialState shieldG 2 9 (0 + 1 + 2) (caseBCutoff 3 4 (caseBCutoff 1 2 0))
    (caseBCurve pathG 0 3 3 4 2 (caseBCurve pathG 0 3 1 2 1 (initialCurve pathG 2))) := by
  obtain ⟨hma, hav, ht2, hJ, -⟩ := shieldG.claimR2_data domG stateG extG hLG (b' := 3) (q' := 2)
    (d := 9) (by decide) (by decide) le_rfl (by decide) (by decide) (by decide) ext2G
  exact shieldG.claimR2_partialState domG stateG extG (by decide) hLG ext2G hma hav ht2 hJ

/-- `ClaimRContinue` applied on D5-3 W: all premises of the pattern are discharged; only row 33
and the typed common route remain as inputs. -/
example (h33 : Route.TranslatedRouteInD shieldG) (hR : CommonRoute shieldG) :
    PumpsWithVector sysE pathG 0 3 ∨
      (∃ u₂ m₂ v₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point,
        4 < m₂ ∧ OrdinaryState shieldG 2 u₂ m₂ v₂ s₂ a₂ f₂) ∨
      ∃ u₂ m₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point, SpecialState shieldG 2 u₂ m₂ s₂ a₂ f₂ :=
  shieldG.claimRContinue_of_route pathG_anchored (by decide) domG h33 hR 1 2 4 0 0 _ stateG extG
    (by decide) hLG hEG

end ShieldExample
end MRW20
end Tile
