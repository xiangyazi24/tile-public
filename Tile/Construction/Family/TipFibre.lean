/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.CodebookPremisesProved


/-!
# The native repair-row exclusion and unconditional TipFibre


The RET generated table is checked once, as a finite literal.
Everything after that check is structural list reasoning.
-/


set_option autoImplicit false


namespace Tile.Construction.Family.FamNativeCentre


open Tile.Geometry


/-- In the 305 literal RET rows, a face whose *decoded* label is
    index 1 belongs to row 72 or row 302.  Six faces per row:
    305 * 6 = 1830 finite alternatives.


    The source is a generated literal table, not a grammar;
    this is the sole table-wide kernel computation. -/
private theorem generated_label_one_row :
    ∀ (r : Fin 305) (d : Direction 3),
      (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind (fun t => t d) =
        some (1 : Tile.Construction.Return.Generated.Label) →
      r.val = 72 ∨ r.val = 302 := by
  decide +kernel


/-- Membership exclusions from the three source-owned lists. -/
private theorem walk11_excludes_72_302 :
    (72 : Fin 305) ∉ Tile.Construction.Return.RoleData.walk11Continuation ∧
    (302 : Fin 305) ∉ Tile.Construction.Return.RoleData.walk11Continuation := by
  decide


private theorem realC_excludes_72_302 :
    (72 : Fin 305) ∉ Tile.Construction.Return.RoleData.realC ∧
    (302 : Fin 305) ∉ Tile.Construction.Return.RoleData.realC := by
  decide


private theorem realD_excludes_72_302 :
    (72 : Fin 305) ∉ Tile.Construction.Return.RoleData.realD ∧
    (302 : Fin 305) ∉ Tile.Construction.Return.RoleData.realD := by
  decide


/-- A source list avoiding rows 72 and 302 cannot produce
    label index 1 on any of its six faces. -/
private theorem source_list_avoids_one
    (L : List (Fin 305))
    (h72 : (72 : Fin 305) ∉ L)
    (h302 : (302 : Fin 305) ∉ L)
    (r : Fin 305) (hr : r ∈ L) (d : Direction 3) :
    (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind (fun t => t d) ≠
      some (1 : Tile.Construction.Return.Generated.Label) := by
  intro h
  rcases generated_label_one_row r d h with hrow | hrow
  · have heq : r = (72 : Fin 305) := Fin.ext hrow
    exact h72 (by simpa only [heq] using hr)
  · have heq : r = (302 : Fin 305) := Fin.ext hrow
    exact h302 (by simpa only [heq] using hr)


/-- The unique residual premise of tipFibre_native_fz. -/
theorem repair194RowsAvoidK1_proof : Repair194RowsAvoidK1 := by
  intro r hr d
  have hmem :
      r ∈ Tile.Construction.Return.RoleData.walk11Continuation ∨
      r ∈ Tile.Construction.Return.RoleData.realC ∨
      r ∈ Tile.Construction.Return.RoleData.realD := by
    simpa only [List.mem_append, or_assoc] using hr
  rcases hmem with hw | hc | hd
  · exact source_list_avoids_one _
      walk11_excludes_72_302.1
      walk11_excludes_72_302.2 r hw d
  · exact source_list_avoids_one _
      realC_excludes_72_302.1
      realC_excludes_72_302.2 r hc d
  · exact source_list_avoids_one _
      realD_excludes_72_302.1
      realD_excludes_72_302.2 r hd d


/-- Unconditional TipFibre for every installed outer frame. -/
theorem tipFibre_native_all (frame : Fin 4) : TipFibre frame :=
  tipFibre_native_fz
    Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
    Tile.Construction.Family.CodebookPremisesProved.q6eCodebookCentreFree
    RetStripCentreSafe_sourceProof
    repair194RowsAvoidK1_proof
    frame


end Tile.Construction.Family.FamNativeCentre


#print axioms Tile.Construction.Family.FamNativeCentre.repair194RowsAvoidK1_proof
#print axioms Tile.Construction.Family.FamNativeCentre.tipFibre_native_all
#check @Tile.Construction.Family.FamNativeCentre.tipFibre_native_all
