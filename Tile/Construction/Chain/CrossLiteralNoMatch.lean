/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossTdnPhysicalShape
public import Tile.Construction.Chain.CrossTdnPairs
public import Tile.Construction.Chain.ProbeTailScheduleEntryPieces

@[expose] public section


/-!
# Finite source literals and physical slots cannot match

This is the arithmetic core of the shallow crossing comparison. The inputs
retain actual chain-parts membership and the TDN phase/slot source predicate.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossLiteralNoMatch

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)
open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)
open Tile.Construction.Chain.CrossTdnPhysicalShape (TdnPieceAt)
open Tile.Construction.Chain.CrossTdnPairs

/-- No exact source literal, column, phase and legal physical slot satisfy
the normalized shallow final-pass equations at C+2=m+1. -/
theorem literal_no_match
    (C M m k : ℕ) (K : CKind) (col : ℤ)
    (t : ℤ × ℤ × ℤ × ℕ) (c : Cell)
    (hpart : (K, col) ∈ chainParts C M)
    (ht : t ∈ chainTmpl K)
    (hm : (m : ℤ) + 1 = (C : ℤ) + 2)
    (hy : t.2.1 ≤ 8)
    (hyrel : c.2.1 = t.2.1 + 17)
    (hzrel : t.2.2.1 = c.2.2 + 7)
    (hxrel : 32 * col + t.1 = c.1 - 32 * (k : ℤ) + 32 * (m : ℤ))
    (hphase : TdnPieceAt m k c) : False := by
  have hmod : (c.1 - t.1) % 32 = 0 := by omega
  have hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0 := by
    exact ⟨hy, by omega, hzrel, hmod⟩
  rcases hphase with ⟨p, b, hc⟩ | ⟨p, hc, hk0⟩ |
      ⟨p, east, hc, heast⟩ | ⟨p, hc, hkm⟩
  · obtain ⟨hK, htx⟩ := station_match_forces_P K t ht p b c hc hgeom
    have hcol : col = (C : ℤ) + 2 := by
      simpa [hK] using (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K
          col).1 hpart
    omega
  · exact prefix_match_impossible K t ht p c hc hgeom
  · obtain ⟨heastFalse, hK, hdelta⟩ :=
      segment_match_forces_P_west K t ht p east c hc hgeom
    have hcol : col = (C : ℤ) + 2 := by
      simpa [hK] using (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K
          col).1 hpart
    rcases heast with ⟨htrue, -⟩ | ⟨hfalse, hkpos⟩
    · rw [heastFalse] at htrue
      cases htrue
    · omega
  · obtain ⟨hKM, hdelta⟩ := head_match_forces_F_or_M K t ht p c hc hgeom
    have hcol0 : 0 ≤ col := by
      have hp := (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K col).1
          hpart
      rcases hKM with hF | hM
      · simp [hF] at hp
        omega
      · simp [hM] at hp
        omega
    omega

end Tile.Construction.Chain.CrossLiteralNoMatch

#print axioms Tile.Construction.Chain.CrossLiteralNoMatch.literal_no_match
