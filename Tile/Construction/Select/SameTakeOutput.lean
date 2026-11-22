/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Output
import Tile.Construction.Invariant.FirstDecodeChronology
import Tile.Construction.Invariant.StationTake
import Tile.Construction.Select.TakeSites
import Tile.Construction.Select.SiteIndex

/-! # Static whole-word uniqueness after the same SELECT TAKE

The existing complete-path W5 theorem supplies a selected ordinal for each
exit. The observed true flag bit of the same actual TAKE fixes that ordinal.
Both exits retain the original encoded word, even table and start state 3.
-/
set_option autoImplicit false

namespace Tile.Construction.Select.SameTakeOutput

open Tile.Geometry Tile.Simulation
open Tile.Construction.Prefix.Source
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

/-- Two actual live exits that pass the very same even SELECT TAKE
    write identical *entire* output words. -/
theorem same_take_exit_output_unique
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (role : SelectStationRole)
    (hodd : role.odd = false) (htake : role.IsTake)
    (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s)
    (ex₁ ex₂ :
      CbpExit role.word role.side role.odd 3)
    (hpre₁ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₁.output)
    (hpre₂ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₂.output) :
    ex₁.output = ex₂.output := by
  -- This is the *observed* TAKE, not a different TAKE chosen for an exit.
  obtain ⟨d, hd⟩ :
      ∃ d : Fin 4, Tile.Construction.Seed.MacroSeedLane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
      Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) role.side
  obtain ⟨k, hk, hcol, _⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate
      code hcode role hodd htake d hd.symm W p s hEnc d

  -- Decompose just this single named site. No enumeration is used.
  obtain ⟨r, sv, j0, hr1, hrn, hsv, hj0, hsiteIndex⟩ :=
    Tile.Construction.Select.TakeSites.site_decomp code.tiles.length k
      (by simpa [Tile.Construction.Select.Sites.siteCount] using hk)
  let s0 : Fin 4 := ⟨sv, hsv⟩

  -- A semantic TAKE output bit is true; the role's actual prefix ends
  -- *at* that fifth bit (not at a whole-symbol boundary).
  have hbp : role.trace.row.bp = true := by
    obtain ⟨_, _, _, _, _, hb, _⟩ :=
      Tile.Construction.Take.PrimeRecognition.namedTake_names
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
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hWF : cc.WF :=
    Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  obtain ⟨j₁, hj₁, ho₁⟩ :=
    Tile.Construction.Select.Output.select_exit_output
      code hcode ex₁ hodd dig cb probe p s hp hfr hword
  obtain ⟨j₂, hj₂, ho₂⟩ :=
    Tile.Construction.Select.Output.select_exit_output
      code hcode ex₂ hodd dig cb probe p s hp hfr hword

  -- One-site specialization of the installed bit/word layout theorem.
  -- In stage zero, live = some (p,s) and T = some j, for ANY j.
  have hOneHot (j : Nat) :
      (true :: bits (render cc
        (stage (p,s) j code.tiles.length 0)))[Tile.Construction.Select.Sites.siteBit
            code.tiles.length W k]? =
      some (decide ((p,s) = (r,s0)) && decide (j = j0)) := by
    have h := Tile.Construction.Select.SiteIndex.written_site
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
        (stage (p,s) j₁ code.tiles.length 0)))[Tile.Construction.Select.Sites.siteBit
            code.tiles.length W k]? =
      some true := by
    rw [← ho₁, ← hcol]
    exact hObserved ex₁ hpre₁
  have hbit₂ :
      (true :: bits (render cc
        (stage (p,s) j₂ code.tiles.length 0)))[Tile.Construction.Select.Sites.siteBit
            code.tiles.length W k]? =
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

end Tile.Construction.Select.SameTakeOutput

#print axioms Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique
#check @Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique
