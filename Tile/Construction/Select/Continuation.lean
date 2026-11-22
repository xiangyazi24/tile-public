/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Output
import Tile.Construction.Select.TakeRealized
import Tile.Construction.Select.ExitTake
import Tile.Construction.Take.Sites
import Tile.Construction.Passes.Out.Word

/-!
# The SELECT continuation of a TAKE station (transport proof §2.4 Step D, CanonTrace)

The delivery list of `colored_one_step` starts right after the actual TAKE of the decoded
neighbour `x`.  Its first piece is the rest of `x`'s SELECT pass: the remaining slots and columns
and the keyed return, ending in a live exit whose output is the dispatch root's word.  This module
proves that such an exit exists and extends the TAKE's own option path, for a **prospective**
continuation (no history):

* `stp_split`: a semantic TAKE prefix is a legal semantic run of whole symbols, then the
  TAKE step cut at its fifth bit;
* `skip_step`, `frun_taken`: once something is taken, `SKIP` is legal on every symbol, so the
  semantic run continues to the end of any word;
* `take_exit`: for an even semantic TAKE station on a word that encodes a SELECT row, there is
  an installed live exit of the same word, side and parity, with key `ALIGN`, whose output
  extends the TAKE's written prefix and written bit.

The installed option path is realized from the semantic run by the existing table facts
(`effect_of_frun`, `PrefixEffectFact.terminal_forward`), the ALIGN key by the checked end check
`evenData_selEnd` through `scan_eq`.  No table is decided here.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Continuation

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.TakeRealized (FRun effect_of_frun prefix_of_ne_E)
open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix)
open Tile.Construction.Prefix.Source

noncomputable section

/-! ## 1. Semantic runs -/

/-- A semantic TAKE prefix is a run of whole symbols followed by the TAKE step, cut after its
fifth bit. -/
theorem stp_split {q : SState} {l : List Sym} {input out events : List Bool}
    (h : SemanticTakePrefix q l input out events) :
    ∃ (pre rest : List Sym) (x : Sym) (a : Act) (x' : Sym) (q₁ q₂ : SState)
      (oP eP : List Bool),
      l = pre ++ x :: rest ∧ FRun q pre oP eP q₁ ∧
      selectStep (fun _ => a) q₁ x = some (x', q₂) ∧ semanticTake (sig q₁) x a = true ∧
      input = pre.flatMap encF ++ (encF x).take 5 ∧ out = oP ++ (encF x').take 5 ∧
      events = eP ++ expectedEvents (sig q₁) x a 5 := by
  induction h with
  | here q s rest a s' q' _ step take =>
    exact ⟨[], rest, s, a, s', q, q', [], [], rfl, .nil q, step, take, by simp, by simp,
      by simp⟩
  | next q s rest a s' q' input out events step _ ih =>
    obtain ⟨pre, rest', x, a', x', q₁, q₂, oP, eP, hl, hrun, hstep, htk, hi, ho, he⟩ := ih
    refine ⟨s :: pre, rest', x, a', x', q₁, q₂, encF s' ++ oP,
      expectedEvents (sig q) s a (encF s).length ++ eP, by rw [hl]; rfl,
      .cons q s pre a s' q' oP eP q₁ step hrun, hstep, htk, ?_, ?_, ?_⟩
    · rw [hi]; simp
    · rw [ho]; simp
    · rw [he]; simp

/-- Once something is taken, `SKIP` is legal on every symbol. -/
theorem skip_step (q : SState) (h : q.taken.isSome = true) (s : Sym) :
    ∃ s' q₁, selectStep (fun _ => Act.skip) q s = some (s', q₁) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  cases s with
  | flag m e t =>
    by_cases hl : q.live = true
    · exact ⟨Sym.flag m q.first false, ⟨q.b0, q.live, false, q.ord + 1, some k⟩,
        by simp [selectStep, hl, hk, selMark]⟩
    · exact ⟨Sym.flag m e t, q, by simp [selectStep, hl]⟩
  | _ => exact ⟨_, _, rfl⟩

/-- After a TAKE the semantic run continues, under `SKIP`, to the end of any word, and the TAKE
stays recorded. -/
theorem frun_taken : ∀ (l : List Sym) (q : SState), q.taken.isSome = true →
    ∃ o e q', FRun q l o e q' ∧ q'.taken.isSome = true
  | [], q, h => ⟨[], [], q, .nil q, h⟩
  | s :: l, q, h => by
    obtain ⟨s', q₁, hstep⟩ := skip_step q h s
    have h₁ := Tile.Construction.Take.Sites.step_taken_some hstep h
    obtain ⟨o, e, q', hrun, h'⟩ := frun_taken l q₁ h₁
    exact ⟨_, _, q', .cons q s l Act.skip s' q₁ o e q' hstep hrun, h'⟩

/-- The TAKE step records the take. -/
theorem take_taken {q : SState} {s : Sym} {a : Act} {s' : Sym} {q' : SState}
    (step : selectStep (fun _ => a) q s = some (s', q'))
    (ht : semanticTake (sig q) s a = true) : q'.taken.isSome = true := by
  obtain ⟨hlive, huntaken, ha, m, em, t, rfl, hm⟩ :=
    (Tile.Construction.Take.PrimeRecognition.semanticTake_spec (sig q) s a).mp ht
  subst ha
  have hl : q.live = true := hlive
  have hu : q.taken = none := by
    have : q.taken.isSome = false := huntaken
    simpa using this
  rcases hm with rfl | rfl <;>
    simp only [selectStep, hl, hu, if_true, selMark, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at step <;> rw [← step.2] <;> rfl

/-! ## 2. The live exit of a TAKE station -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

theorem tab_keyALIGN (i : Fin 4) : (Tile.Construction.Labels.SelExhaustion.tab i).base.keyALIGN =
    0 := by
  fin_cases i <;> rfl

/-- **SELECT continuation (CanonTrace).** An even semantic TAKE station on a word that encodes
a SELECT row has an installed live exit of the same word, side and parity, with key `ALIGN`, whose
output extends the station's written prefix and written bit. -/
theorem take_exit (role : SelectStationRole) (htake : role.IsTake) (hodd : role.odd = false)
    {W p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit role.word role.side
        role.odd 3,
      exit.key = .align ∧ role.trace.writtenPrefix ++ [role.trace.row.bp] <+: exit.output := by
  obtain ⟨d, hd⟩ : ∃ d, Tile.Construction.Seed.MacroSeedLane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) role.side
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by
    rw [hodd, ← hd]; rfl
  -- the actual option path of the TAKE station, as an effect path
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := effectPath_of_outputPath namedTakeB hpath
  have hr : role.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf role.trace.row.s := by
    have := Tile.Construction.Invariant.StationTake.take_source_keyed role.side role.odd
        role.trace.row.s
      role.trace.row.b role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : EffectPath (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB 3
      (role.word.bits.take role.column.val) role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  have hc := (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d W
      role.word.bits p s
    hEnc role.column.val role.trace.row hr hbit hk role.trace.writtenPrefix events hpath').mpr
    htake.2
  obtain ⟨dig, cb, probe, hfr, -, hw, hsel⟩ := hc
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set body := rowF cc (selInMarks (p, s)) with hbody
  generalize hI : role.word.bits.take role.column.val ++ [role.trace.row.b] = I at hsel
  generalize hO : role.trace.writtenPrefix ++ [role.trace.row.bp] = O at hsel
  generalize hE : events ++ [namedTakeB role.trace.row.s role.trace.row.b role.trace.row.bp
    role.trace.row.t] = E at hsel
  cases hsel with
  | header inp out ev tail =>
  obtain ⟨pre, rest, x, a, x', q₁, q₂, oP, eP, hl, hrun, hstep, htk, -, hout, -⟩ := stp_split tail
  -- the TAKE symbol is a flag of the body
  have hxE : x ≠ Sym.E := by
    obtain ⟨-, -, -, m, em, t, rfl, -⟩ :=
      (Tile.Construction.Take.PrimeRecognition.semanticTake_spec (sig q₁) x a).mp htk
    simp
  obtain ⟨restB, hrestB⟩ := prefix_of_ne_E (l := pre) (rowW := body) (rest := rest) hxE
    (by rw [hl]; simp)
  have hbodyEq : body = pre ++ x :: restB := hrestB.symm.trans (by simp)
  -- the semantic run of the whole body: the TAKE prefix, then SKIP
  obtain ⟨oR, eR, qEnd, hrunR, htakenEnd⟩ := frun_taken restB q₂ (take_taken hstep htk)
  have hrunBody := hrun.append (FRun.cons q₁ x restB a x' q₂ oR eR qEnd hstep hrunR)
  rw [← hbodyEq] at hrunBody
  -- the installed option path of the header, the body and `E`
  obtain ⟨hph, hfin⟩ := render_phRun cc hfr (selInMarks (p, s)) rfl
  have halpha := rowF_sel cc (p, s)
  have hFact := Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)
  obtain ⟨t0, hH, hc0⟩ := hFact.header_forward
  obtain ⟨t1, hB, hc1⟩ := effect_of_frun _ _ _ hFact hrunBody ph0 t0 halpha hph hc0
  rw [hfin] at hc1
  have hx := mem_of_lookupCode hc1
  have hE6 : (encF Sym.E).length = 6 := rfl
  obtain ⟨tEnd, hEp⟩ := hFact.terminal_forward _ hx rfl 6 (by rw [hE6])
  have h6E : (encF Sym.E).take 6 = encF Sym.E := by rw [← hE6, List.take_length]
  rw [h6E] at hEp
  -- the end key is ALIGN
  have hend := List.all_eq_true.mp (Tile.Construction.Select.ExitTake.evenData_selEnd
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    _ hx
  have hend' := List.all_eq_true.mp hend false (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hend'
  obtain ⟨hscan, hkey⟩ := hend'
  have hst := Tile.Construction.Select.ExitTake.scan_eq
      (Tile.Construction.Select.ExitTake.evenData_wf
    (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) false hEp hscan
  rw [hst] at hkey
  have hsigT : (sig qEnd).2.2.2 = true := htakenEnd
  rw [tab_keyALIGN] at hkey
  have hkey' : (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf tEnd = 0 := by
    simpa [hsigT] using hkey
  -- the whole installed path on the word
  have hAll := hH.append (hB.append hEp)
  have hword : role.word.bits = [true] ++ (body.flatMap encF ++ encF Sym.E) := by
    rw [hw, Tile.Construction.Select.Payload.rowWord, render_eq_rowF,
        Tile.Construction.Select.SiteIndex.bits_append,
      Tile.Construction.Select.SiteIndex.bits_cons, Tile.Construction.Select.SiteIndex.bits_nil,
          List.append_nil]
    rfl
  rw [← hword] at hAll
  have hP := hAll.output
  rw [← hD] at hP
  have hlen : 0 < role.word.bits.length := by rw [hword]; simp
  have hcol : role.word.bits.length - 1 + 1 = role.word.bits.length := by omega
  have hsplit := Tile.Construction.Passes.Out.Word.split_last role.word.bits
      (role.word.bits.length - 1) hcol
  rw [hsplit] at hP
  obtain ⟨out', u, r, hp, hrm, hrs, hrb, hoe, hrt⟩ :=
      Tile.Construction.Passes.Out.Word.outputPath_snoc_inv _ _ hP
  let exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit role.word role.side
      role.odd 3 :=
    ⟨⟨role.word.bits.length - 1, by omega⟩, hcol, ⟨out', u, hp, r, hrm, hrs, hrb⟩, .align, by
      show (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).keyOf r.t = 0
      rw [hD, hrt]; exact hkey'⟩
  refine ⟨exit, rfl, ?_⟩
  have hexit : exit.output = [true] ++ ((oP ++ (encF x' ++ oR)) ++ encF Sym.E) := by
    show out' ++ [r.bp] = _
    rw [← hoe]
  rw [hexit, hout]
  refine ⟨(encF x').drop 5 ++ oR ++ encF Sym.E, ?_⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [← List.append_assoc ((encF x').take 5) ((encF x').drop 5), List.take_append_drop]

end

#print axioms stp_split
#print axioms skip_step
#print axioms frun_taken
#print axioms take_taken
#print axioms take_exit

end Tile.Construction.Select.Continuation
