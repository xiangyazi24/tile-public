/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.Ref
import Tile.Construction.Passes.Lift.ChainStock
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Intake.DispEnvTail
import Tile.Construction.FrameZero.Base
import Tile.Construction.Native.DispData
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved

/-!
# Structural membership of the CHAIN source roles

Every source role of a CHAIN template (`Tile.Construction.Passes.Lift.ChainStock.roles`) is a tile
of the installed structural base, so every numeric CHAIN template occurrence is one
(`chain_entry_mem_base`, through `chain_source`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (Entry dec mv atL pm route walkMoves)

/-- Every role is in the actual installed structural base before framing. -/
theorem role_mem_base (r : Role) : faces r ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock _).mpr
  apply Or.inr
  apply Or.inr
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  cases r with
  | inl r =>
      apply Or.inr
      apply Or.inl
      change Tile.Construction.Prefix.WorkingReset.faces r ∈
          Tile.Construction.Prefix.WorkingReset.recipe.family.stock
      rw [Tile.Construction.Prefix.Index.Recipe.family_stock]
      exact Tile.Construction.Prefix.WorkingReset.recipe.mem_stock_iff.mpr ⟨r, rfl⟩
  | inr r =>
      cases r with
      | inl r =>
          have hr : Tile.Construction.Prefix.Return.faces r ∈
              Tile.Construction.Prefix.Return.family.stock := by
            change Tile.Construction.Prefix.Return.faces r ∈
                Tile.Construction.Prefix.Return.recipe.family.stock
            rw [Tile.Construction.Prefix.Index.Recipe.family_stock]
            exact (Tile.Construction.Prefix.Return.mem_stock_iff
                (Tile.Construction.Prefix.Return.faces r)).mpr ⟨r, rfl⟩
          change _ ∨ _ ∨ Tile.Construction.Prefix.Return.faces r ∈
              Tile.Construction.Prefix.Return.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inl hr))
      | inr r =>
          have hr : Tile.Construction.Prefix.SealLN.faces r ∈
              Tile.Construction.Prefix.SealLN.family.stock := by
            with_reducible exact ((Tile.Construction.Prefix.SealLN.mem_stock_iff
                (Tile.Construction.Prefix.SealLN.faces r)).mpr ⟨r, rfl⟩)
          change _ ∨ _ ∨ _ ∨ Tile.Construction.Prefix.SealLN.faces r ∈
              Tile.Construction.Prefix.SealLN.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inr (Or.inl hr)))

end Tile.Construction.Passes.Lift.ChainStock

#print axioms Tile.Construction.Passes.Lift.ChainStock.chain_source