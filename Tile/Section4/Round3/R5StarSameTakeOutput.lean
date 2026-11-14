/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectOutput
import Tile.Section4.Round3.R5StarFirstDecodeChronology
import Tile.Section4.Round3.R5StarStationTake
import Tile.Section4.Round3.R5SelectTakeSites
import Tile.Section4.Round3.R5SelectSiteIndex

/-! # Static whole-word uniqueness after the same SELECT TAKE

The existing complete-path W5 theorem supplies a selected ordinal for each
exit. The observed true flag bit of the same actual TAKE fixes that ordinal.
Both exits retain the original encoded word, even table and start state 3.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSameTakeOutput

open Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.R5StarSource
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5SelectSiteIndex (bits)
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch (CbpExit)

/-- Two actual live exits that pass the very same even SELECT TAKE
    write identical *entire* output words. -/
theorem same_take_exit_output_unique
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (role : SelectStationRole)
    (hodd : role.odd = false) (htake : role.IsTake)
    (W p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W role.word.bits p s)
    (ex₁ ex₂ :
      CbpExit role.word role.side role.odd 3)
    (hpre₁ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₁.output)
    (hpre₂ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₂.output) :
    ex₁.output = ex₂.output := by
  -- This is the *observed* TAKE, not a different TAKE chosen for an exit.
  obtain ⟨d, hd⟩ :
      ∃ d : Fin 4, MacroSeedR5Lane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
      R5StarFirstDecodeChronology.sideIdx_injective) role.side
  obtain ⟨k, hk, hcol, _⟩ :=
    R5StarStationTake.station_take_candidate
      code hcode role hodd htake d hd.symm W p s hEnc d

  -- Decompose just this single named site. No enumeration is used.
  obtain ⟨r, sv, j0, hr1, hrn, hsv, hj0, hsiteIndex⟩ :=
    R5SelectTakeSites.site_decomp code.tiles.length k
      (by simpa [R5SelectSites.siteCount] using hk)
  let s0 : Fin 4 := ⟨sv, hsv⟩

  -- A semantic TAKE output bit is true; the role's actual prefix ends
  -- *at* that fifth bit (not at a whole-symbol boundary).
  have hbp : role.trace.row.bp = true := by
    obtain ⟨_, _, _, _, _, hb, _⟩ :=
      R5TakePrimeRecognition.namedTake_names
        role.trace.row.s role.trace.row.t
        role.trace.row.b role.trace.row.bp htake.2
    exact hb
  have hPrefixLen :
      role.trace.writtenPrefix.length = role.column.val := by
    rw [role.trace.path.length, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]

  have hObserved (ex : CbpExit role.word role.side role.odd 3)
      (hpre :
        role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex.output) :
      ex.output[role.column.val]? = some true := by
    obtain ⟨suffix, hsuffix⟩ := hpre
    rw [← hsuffix, List.getElem?_append_left (by
      rw [List.length_append, hPrefixLen]
      simp)]
    rw [List.getElem?_append_right (by omega)]
    simp [hPrefixLen, hbp]

  -- W5 is the existing complete-body/terminal reverse theorem.
  obtain ⟨hp, dig, cb, probe, hfr, hw, hword⟩ := hEnc
  let cc := CarriedWordSelection.codeContent code hcode dig cb probe
  have hWF : cc.WF :=
    CarriedWordSelection.codeContent_wf code hcode dig cb probe
  obtain ⟨j₁, hj₁, ho₁⟩ :=
    R5StarSelectOutput.select_exit_output
      code hcode ex₁ hodd dig cb probe p s hp hfr hword
  obtain ⟨j₂, hj₂, ho₂⟩ :=
    R5StarSelectOutput.select_exit_output
      code hcode ex₂ hodd dig cb probe p s hp hfr hword

  -- One-site specialization of the installed bit/word layout theorem.
  -- In stage zero, live = some (p,s) and T = some j, for ANY j.
  have hOneHot (j : Nat) :
      (true :: bits (render cc
        (stage (p,s) j code.tiles.length 0)))[R5SelectSites.siteBit code.tiles.length W k]? =
      some (decide ((p,s) = (r,s0)) && decide (j = j0)) := by
    have h := R5SelectSiteIndex.written_site
      cc hWF W hfr.1 hw
      (stage (p,s) j code.tiles.length 0)
      r ⟨hr1, hrn⟩ s0 j0 hj0
    have hcn : cc.n = code.tiles.length := rfl
    have hsn : s0.val = sv := rfl
    rw [hcn, hsn, ← hsiteIndex] at h
    simpa [stage, cursorMarks] using h

  -- Observe the *same* true output bit in each complete W5 word.
  have hbit₁ :
      (true :: bits (render cc
        (stage (p,s) j₁ code.tiles.length 0)))[R5SelectSites.siteBit code.tiles.length W k]? =
      some true := by
    rw [← ho₁, ← hcol]
    exact hObserved ex₁ hpre₁
  have hbit₂ :
      (true :: bits (render cc
        (stage (p,s) j₂ code.tiles.length 0)))[R5SelectSites.siteBit code.tiles.length W k]? =
      some true := by
    rw [← ho₂, ← hcol]
    exact hObserved ex₂ hpre₂

  -- The one-hot T position forces j₁ = j0 = j₂.
  have hjEq₁ : j₁ = j0 := by
    rw [hOneHot j₁] at hbit₁
    simp only [Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at hbit₁
    exact hbit₁.2
  have hjEq₂ : j₂ = j0 := by
    rw [hOneHot j₂] at hbit₂
    simp only [Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at hbit₂
    exact hbit₂.2

  rw [hjEq₁] at ho₁
  rw [hjEq₂] at ho₂
  exact ho₁.trans ho₂.symm

end Tile.Section4.Round3.R5StarSameTakeOutput

#print axioms Tile.Section4.Round3.R5StarSameTakeOutput.same_take_exit_output_unique
#check @Tile.Section4.Round3.R5StarSameTakeOutput.same_take_exit_output_unique
