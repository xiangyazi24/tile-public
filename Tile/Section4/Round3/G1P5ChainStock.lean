/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.ChainRef
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.U4.Z10BStructuralBase
import Tile.Section4.Round3.R5NativeDispData
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-!
Source-constructor provenance for the CHAIN templates. Each template is
decomposed into the actual installed working-reset, return, and seal grammar.
The finite correspondence checks compare only these eight template lists;
they never enumerate the installed stock or search for an arbitrary witness.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G1P5ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6serGen (CKind chainTmpl)
open PassDriverChain (Entry dec mv atL pm route walkMoves)

/-- Semantic constructor provenance for one CHAIN tile. -/
abbrev Role := Q6StructuralWorkingReset.ResetRole ⊕
  (Q6StructuralReturn.Role ⊕ Q6StructuralSealLN.Role)

/-- Full physical tile of a source role before framing. -/
def faces : Role → PhysicalTile 3 String
  | .inl r => Q6StructuralWorkingReset.faces r
  | .inr (.inl r) => Q6StructuralReturn.faces r
  | .inr (.inr r) => Q6StructuralSealLN.faces r

private def resetRoles (p : Q6StructuralStitch.ResetPhase) : List Role :=
  List.ofFn fun i : Fin (Q6StructuralStitch.points p).length => .inl (.inl ⟨p, i⟩)

private def resetFork (first : Bool) : Role := .inl (.inr first)

private def returnRoles {n : ℕ} (f : Fin n → Q6StructuralReturn.Role) : List Role :=
  List.ofFn fun i => .inr (.inl (f i))

private def sealRoles {n : ℕ} (f : Fin n → Q6StructuralSealLN.Role) : List Role :=
  List.ofFn fun i => .inr (.inr (f i))

/-- The original eight CHAIN pieces, by semantic phase and phase ordinal.
X is an unplaced PROBE launch and is deliberately outside this grammar. -/
def roles : CKind → List Role
  | .P => resetRoles .tail ++ [resetFork true]
  | .F => resetRoles .lowerFirst ++ resetRoles .west ++ [resetFork false]
  | .M => resetRoles .lowerMiddle ++ resetRoles .west ++ [resetFork false]
  | .HE => resetRoles .head ++ returnRoles (.entrance) ++ [.inr (.inl .fork)]
  | .Q => returnRoles (.middle) ++ [.inr (.inl .fork)]
  | .TC => returnRoles (.terminal) ++ sealRoles (.cap) ++ [.inr (.inr .fork)]
  | .W => sealRoles (.west) ++ [.inr (.inr .fork)]
  | .HS => sealRoles (.head)
  | .X => []

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Z10BString.labelName (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

/-- Every role is in the actual installed structural base before framing. -/
theorem role_mem_base (r : Role) : faces r ∈ Z10BStructural.base.stock := by
  apply (Z10BStructural.mem_base_stock _).mpr
  apply Or.inr
  apply Or.inr
  apply (Z10BStructuralCore.mem_core_stock _).mpr
  cases r with
  | inl r =>
      apply Or.inr
      apply Or.inl
      change Q6StructuralWorkingReset.faces r ∈ Q6StructuralWorkingReset.recipe.family.stock
      rw [Q6StructuralIndex.Recipe.family_stock]
      exact Q6StructuralWorkingReset.recipe.mem_stock_iff.mpr ⟨r, rfl⟩
  | inr r =>
      cases r with
      | inl r =>
          have hr : Q6StructuralReturn.faces r ∈ Q6StructuralReturn.family.stock := by
            change Q6StructuralReturn.faces r ∈ Q6StructuralReturn.recipe.family.stock
            rw [Q6StructuralIndex.Recipe.family_stock]
            exact (Q6StructuralReturn.mem_stock_iff (Q6StructuralReturn.faces r)).mpr ⟨r, rfl⟩
          change _ ∨ _ ∨ Q6StructuralReturn.faces r ∈ Q6StructuralReturn.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inl hr))
      | inr r =>
          have hr : Q6StructuralSealLN.faces r ∈ Q6StructuralSealLN.family.stock := by
            with_reducible exact ((Q6StructuralSealLN.mem_stock_iff (Q6StructuralSealLN.faces r)).mpr ⟨r, rfl⟩)
          change _ ∨ _ ∨ _ ∨ Q6StructuralSealLN.faces r ∈ Q6StructuralSealLN.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inr (Or.inl hr)))

/-- Numeric template occurrences obtain actual structural membership from
their source-role correspondence, not from fixture row bounds. -/
theorem chain_entry_mem_base (k : CKind) (hk : k ≠ .X) (e : Entry)
    (he : e ∈ chainTmpl k) :
    GlueLift.liftTile Z10BString.labelName (dec e).2 ∈ Z10BStructural.base.stock := by
  have h : GlueLift.liftTile Z10BString.labelName (dec e).2 ∈
      (chainTmpl k).map (fun e => GlueLift.liftTile Z10BString.labelName (dec e).2) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  rw [chain_source k hk] at h
  obtain ⟨r, _, hr⟩ := List.mem_map.mp h
  exact hr ▸ role_mem_base r

/-- Catalog membership is proved with an abstract inventory, before the
large installed catalog is supplied. -/
private theorem inventory_member (I : Inventory String) (j : I.Fam)
    (t : PhysicalTile 3 String) (ht : t ∈ (I.family j).stock) : t ∈ I.stock :=
  Inventory.mem_stock.mpr ⟨j, ht⟩

end Tile.Section4.Round3.G1P5ChainStock

#print axioms Tile.Section4.Round3.G1P5ChainStock.chain_source