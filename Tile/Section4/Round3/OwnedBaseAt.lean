/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedBaseAtWalk
import Tile.Section4.Round3.OwnedSource
import Tile.Section4.Round3.OwnedG2Present

/-!
# The weak base fact `BaseOddNoAt` and its two consumers

`BaseOddNoAt`: a face label of a Z10B source tile that begins with a head of
`OwnedZ10B.oddHeads` contains no frame delimiter `@`. It is the part of
`OwnedZ10B.BaseNoAt` (no `@` in any source label) that the consumers use; the full
`BaseNoAt` is not available structurally, because the DROP7 relabel and the working-reset
namespace wrap arbitrary strings.

* `baseOddNoAt`: from `OddNoAt`, by the structural walk `OwnedBaseAtWalk.base_stock_ok`
  (its literal head list is `oddHeads`, by `rfl`).
* `z10b_fam'`: `OwnedZ10B.z10b_fam` with `BaseOddNoAt` in place of `BaseNoAt`. The base
  fact is applied to the source label `ℓy = label (opp s) ℓ`, where `ℓ` is a domain label,
  hence under `oddHeads` (`OddPresents`, `HeadIn.append`).
* `g2Inst_of'`: `OwnedSource.g2Inst_of` with `BaseOddNoAt`; there the base fact is applied
  to the domain label itself.
* `z10b_fam_of_noAt`, `g2Inst_of_noAt`: the same with `OddPresents` discharged
  (`OwnedG2Present.oddPresents`), leaving `OddNoAt` as the only hypothesis.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedBaseAt

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedFrame
open Tile.Section4.Round3.OwnedZ10B
open Tile.Section4.Round3.OwnedSource
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

noncomputable section

/-- **The weak base fact**: a Z10B source label under an odd-Q6SER head contains no `@`. -/
def BaseOddNoAt : Prop :=
  ∀ y ∈ Tile.Section4.U4.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
    y d = some ℓ → OwnedCore.HeadIn OwnedZ10B.oddHeads ℓ → '@' ∉ ℓ.toList

/-- The literal head list of the walk is `oddHeads`. -/
theorem walk_heads : OwnedBaseAtWalk.H = OwnedZ10B.oddHeads := rfl

/-- **`BaseOddNoAt` from `OddNoAt`**, by the structural walk of the source base. -/
theorem baseOddNoAt (hN : OwnedZ10B.OddNoAt) : BaseOddNoAt := by
  intro y hy d ℓ hℓ hh
  rw [← walk_heads] at hh
  exact OwnedBaseAtWalk.base_stock_ok hN y hy d ℓ hℓ hh

/-- The strong fact implies the weak one. -/
theorem baseOddNoAt_of_baseNoAt (hB : BaseNoAt) : BaseOddNoAt :=
  fun y hy d ℓ hℓ _ => hB y hy d ℓ hℓ

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **The owner family of the G2 instance**, every frame, from `OddPresents`, `OddNoAt` and
the weak base fact. -/
theorem z10b_fam' (hP : OddPresents) (hN : OddNoAt) (hB : BaseOddNoAt) (j' : Fin 4) :
    G2Fam D (.z10b j') := by
  intro b s t final u hu e _he x hx hxe hs
  have hσ : σW D b s = ⇑(turnJ (opp s)) := funext (σW_eq D b s)
  rw [hσ, fW_eq] at hxe hs
  rw [fW_eq]
  rw [tile_face] at hxe hs
  obtain ⟨ℓ, hℓ, -⟩ := Option.map_eq_some_iff.mp (Option.isSome_iff_exists.mp hs).choose_spec
  rw [hℓ, Option.map_some] at hxe
  obtain ⟨hnoat', hhead⟩ := domRoute_label hu hℓ
  have hnoat := hnoat' hN
  have hin : HeadIn oddHeads (FrozenFrames.label (opp s) ℓ) := (hhead hP).append _
  rcases R5ExemptWorld.mem_installed_family_cases hx with ⟨hx', -⟩ | ⟨j'', p, -, rfl, -⟩
  · obtain ⟨y, hy, rfl⟩ := (z10b_stock j' x).mp hx'
    by_cases hjj : j' = opp s
    · subst hjj
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exfalso
      rw [FrozenFrames.tile_apply] at hxe
      obtain ⟨ℓy, hℓy, hlab⟩ := Option.map_eq_some_iff.mp hxe
      by_cases h0 : opp s = 0
      · rw [h0, FrozenFrames.label_zero] at hlab
        have hj' : j' ≠ 0 := fun h => hjj (h.trans h0.symm)
        exact hnoat (hlab ▸ at_mem_suffix j' hj' ℓy)
      · by_cases h0' : j' = 0
        · rw [h0', FrozenFrames.label_zero] at hlab
          have hiny : HeadIn oddHeads ℓy := by rw [hlab]; exact hin
          exact hB y hy _ ℓy hℓy hiny (hlab ▸ at_mem_suffix (opp s) h0 ℓ)
        · exact hjj (frame_eq_of_label h0' h0 hlab)
  · exfalso
    exact seamFork_off_odd j'' p _ _ (by rw [hxe]; exact Option.mem_toList.mpr rfl) hin

/-- **`G2Inst` from `OddPresents` and the weak base fact.** -/
theorem g2Inst_of' (hP : OddPresents) (hB : BaseOddNoAt) : G2Inst D := by
  intro b s t final u hu e _he x hx
  obtain ⟨hxs, hbond⟩ := mem_incomingTiles.mp hx
  have hb := (Sz_bond _ _).mp hbond
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hb.2
  have hhead : HeadIn oddHeads ℓ := (domRoute_label hu hℓ).2 hP
  have hxℓ : x e.opposite = some ℓ := hb.1.trans hℓ
  change FrozenFrames.tile (opp s) x ∈ R5Platform.platform.tileSet
  apply R5Platform.mem_platform_of_mem_old_stock
  · exact Inventory.mem_stock.mpr ⟨.z10b (opp s), (z10b_stock (opp s) _).mpr ⟨x, hxs, rfl⟩⟩
  · intro hdel
    obtain ⟨j, p, -, heq⟩ := (P5SeamRepair.delete6_iff _).mp hdel
    have h1 : FrozenFrames.tile (opp s) x (turnJ (opp s) e).opposite =
        some (FrozenFrames.label (opp s) ℓ) := by
      rw [tile_face_opp, hxℓ]
      rfl
    rw [heq, P5ForkReplacementDesign.oldFork, FrozenFrames.tile_apply] at h1
    obtain ⟨ℓf, hℓf, hlab⟩ := Option.map_eq_some_iff.mp h1
    have hf := fork_faces p _ ℓf (by rw [hℓf]; exact Option.mem_toList.mpr rfl)
    by_cases hjs : j = opp s
    · subst hjs
      exact hf.1 (FrozenFrames.label_injective _ hlab ▸ hhead)
    · have hxat := hB x hxs _ ℓ hxℓ hhead
      by_cases h0 : opp s = 0
      · rw [h0, FrozenFrames.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hjs (h.trans h0.symm)
        exact hxat (hlab ▸ at_mem_suffix j hj0 ℓf)
      · by_cases hj0 : j = 0
        · rw [hj0, FrozenFrames.label_zero] at hlab
          exact hf.2 (hlab ▸ at_mem_suffix (opp s) h0 ℓ)
        · exact hjs (frame_eq_of_label hj0 h0 hlab)

/-- The owner family with `OddPresents` discharged: `OddNoAt` is the only hypothesis. -/
theorem z10b_fam_of_noAt (hN : OddNoAt) (j' : Fin 4) : G2Fam D (.z10b j') :=
  z10b_fam' D OwnedG2Present.oddPresents hN (baseOddNoAt hN) j'

/-- `G2Inst` with `OddPresents` discharged: `OddNoAt` is the only hypothesis. -/
theorem g2Inst_of_noAt (hN : OddNoAt) : G2Inst D :=
  g2Inst_of' D OwnedG2Present.oddPresents (baseOddNoAt hN)

end
end Tile.Section4.Round3.OwnedBaseAt

#print axioms Tile.Section4.Round3.OwnedBaseAt.baseOddNoAt
#print axioms Tile.Section4.Round3.OwnedBaseAt.z10b_fam'
#print axioms Tile.Section4.Round3.OwnedBaseAt.g2Inst_of'
#print axioms Tile.Section4.Round3.OwnedBaseAt.z10b_fam_of_noAt
#print axioms Tile.Section4.Round3.OwnedBaseAt.g2Inst_of_noAt
