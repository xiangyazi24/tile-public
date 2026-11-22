/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.Receiver
import Tile.Construction.Seed.SeedInterior

/-! # M4: the native seed misses the deep interior of every undecoded block

`docs/r5-m4-proof.md` §2.2 line 113 ("the nonseed interior excludes initial
residue"), §2.3 and §2.4 ("seed residue misses this nonseed interior").

* `origin_decoded`: the target seed block is decoded in every producible state;
* `ne_origin_of_undecoded`: an undecoded block is not the seed block;
* `Deep`: strictly deeper than 122 from each horizontal face of its own block,
  the depth bound of foreign outgoing material in `RegistrationEnvelope`;
* `seed_vacant_of_deep`: a deep cell of a nonseed block is vacant in the
  repaired simulator's seed (the existing `Tile.Construction.Seed.SeedInterior.interior_seed_vacant`
  on the identical native seed,
  `Tile.Construction.Platform.Construction.simulator_seed_eq_native`). -/
set_option autoImplicit false
namespace Tile.Construction.Seed.Interior
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Strictly deeper than the foreign outgoing bound 122 from every face. -/
def Deep (n : ℕ) (p : Position 3) : Prop :=
  ∀ f : Fin 4, 122 < Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f
    (Tile.Construction.Model.ServiceModel.centred n (Blocks.blockIndex
        (Tile.Construction.Model.Repr.blockScale n) p) p)

/-- The target seed block is decoded in every producible state. -/
theorem origin_decoded (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hst
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact Tile.Construction.Seed.Receiver.target_seed_origin code hcode hseed

/-- An undecoded block of a producible state is not the seed block. -/
theorem ne_origin_of_undecoded {st : (simulator code hcode hseed).State}
    (hst : (simulator code hcode hseed).Producible st) {y : Position 2}
    (hy : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        st.1 y = none) :
    y ≠ (nativeSeedInput code hseed).origin := by
  rintro rfl
  rw [origin_decoded st hst] at hy
  cases hy

/-- The scale is twice the half scale. -/
theorem scale_eq_two_half (n : ℕ) :
    Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hh := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  unfold Blocks.scaleInt Tile.Construction.Model.Repr.blockScale
  simp only [PNat.mk_coe]
  rw [hh,hc]
  unfold Tile.Construction.Chain.RetentionHome.hz
  push_cast
  ring

/-- A cell is the block embedding of its centred coordinates, which lie in the cube. -/
theorem at_centred_of_blockIndex (n : ℕ) {p q : Position 3}
    (hp : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q) :
    Tile.Construction.Chain.RetentionCommit.at_ n q (Tile.Construction.Model.ServiceModel.centred n
        q p) = p ∧
      Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
          (Tile.Construction.Model.ServiceModel.centred n q p) := by
  have hmem : p ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale n) q :=
      (Blocks.mem_cells_iff _ _ _).mpr hp
  obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hmem
  have hs := scale_eq_two_half n
  have hr : ∀ i, ((r i : ℕ) : ℤ) < Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) := by
    intro i
    unfold Blocks.scaleInt
    exact_mod_cast (r i).isLt
  refine ⟨?_,?_⟩
  · funext k
    fin_cases k <;>
      simp [Tile.Construction.Chain.RetentionCommit.at_,
          Tile.Construction.Model.ServiceModel.centred, Tile.Construction.Chain.RetentionHome.vec,
          Blocks.cellOf]
  · have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp only [Tile.Construction.Chain.RetentionCommit.InCube,
        Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- **Deep cells of a nonseed block are vacant in the native seed.** -/
theorem seed_vacant_of_deep {b : Position 2} (hb : b ≠ (nativeSeedInput code hseed).origin)
    {p : Position 3}
    (hp : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b)
    (hdeep : Deep code.tiles.length p) :
    (simulator code hcode hseed).seed p = none := by
  obtain ⟨hat,hcube⟩ := at_centred_of_blockIndex code.tiles.length hp
  have h0 := hdeep 0
  have h1 := hdeep 1
  have h2 := hdeep 2
  have h3 := hdeep 3
  rw [hp] at h0 h1 h2 h3
  simp only [Tile.Construction.Native.RetentionNotch.depthOf] at h0 h1 h2 h3
  have hv := Tile.Construction.Seed.SeedInterior.interior_seed_vacant code hcode hseed 0 [] b hb
    (Tile.Construction.Model.ServiceModel.centred code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed b) p) hcube
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  rw [hat] at hv
  rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native]
  exact hv

#print axioms origin_decoded
#print axioms ne_origin_of_undecoded
#print axioms scale_eq_two_half
#print axioms at_centred_of_blockIndex
#print axioms seed_vacant_of_deep

end
end Tile.Construction.Seed.Interior
