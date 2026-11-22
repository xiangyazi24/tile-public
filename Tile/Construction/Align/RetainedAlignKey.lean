/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Continuation
import Tile.Construction.Select.SeamLifts

/-!
# Actual retained SELECT-return ALIGN key

Originally published Verified by the designated development CHECK with actual public types and
allowed axioms.

This draft extracts the actual-path end-check calculation already performed in
Tile.Construction.Select.Output.path_output. It retains the original exit, row, trace, and end
state throughout. In particular, Tile.Construction.Select.Continuation.take_exit is not used.

The installed PrefixEffectFact reverses the actual body and terminal path.
Data.WF output-determinism (scan_eq) identifies the terminal state with the checked
terminal scan. A live final key forces semantic taken=true; the same check then
forces keyALIGN=0. The original CbpExit.live equation identifies its actual Key.

The Tower wrapper obtains parity, the pristine input word, and TAKE provenance
from selectReturnPriorB on the original registered parent. No classifier, material,
new root, current-child equality, or externally supplied Encodes premise is added.
-/

set_option autoImplicit false

namespace Tile.Construction.Align.RetainedAlignKey

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.ExitTake
open Tile.Construction.Select.Output (select_body_split)
open Tile.Construction.Take.PrimeRecognition (prefixEffectFact_even)
open Tile.Construction.Passes.Out.CarriedWord (Sym render selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The retained final row of an actual installed SELECT path has numeric ALIGN
key. This is the initial actual-trace portion of SelectOutput.path_output, keeping
its terminal end-check equation instead of discarding it after proving taken. -/
theorem actual_path_key_align (i : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (v : List Bool) (hv : v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s)
    (L : Nat) (hL : L + 1 = v.length) (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u)
    (r : Row) (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows) (hs : r.s = u)
        (hb : v[L]? = some r.b)
    (hlive : (Tile.Construction.Family.Select.evenData i).keyOf r.t < 4) :
    (Tile.Construction.Family.Select.evenData i).keyOf r.t = 0 := by
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Sym.E).length = 6 := rfl
  have hflat : (body ++ [Sym.E]).flatMap encF = body.flatMap encF ++ encF Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L = true :: (body.flatMap encF ++ (encF Sym.E).take 5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hlast : (encF Sym.E)[5]? = some r.b := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hb
    exact hb
  rw [htake] at hpath
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨hout0,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t]
        hhead
    obtain ⟨body',used,q',u',o₂,e₁,e₂,hrun,ho,-,hcode',hE5⟩ :=
      select_body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph
          hcode0
        ((encF Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    have hku : 4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u :=
      terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
        (by rw [hE]; omega) o₂ e₂ u hE5
    have hfull : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        ((encF Sym.E).take 6) (o₂ ++ [r.bp]) (e₂ ++ [namedTakeB u r.b r.bp r.t]) r.t := by
      have h6 : (encF Sym.E).take 6 = (encF Sym.E).take 5 ++ [r.b] := by
        rw [List.take_add_one,hlast,Option.toList_some]
      rw [h6]
      exact hE5.append (.cons u r.b [] [] [] r.t r hr hs rfl hku (.nil r.t))
    have h6E : (encF Sym.E).take 6 = encF Sym.E := by rw [← hE, List.take_length]
    obtain ⟨hout,-⟩ := hFact.terminal_reverse _ hx rfl 6 (by rw [hE]) r.t _ _ hfull
    rw [h6E] at hout hfull
    -- the end check at this final-phase code: something was taken
    have hend := List.all_eq_true.mp (evenData_selEnd i) _ hx
    have hend' := List.all_eq_true.mp hend false (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hend'
    obtain ⟨hscan,hkey⟩ := hend'
    have hst := scan_eq (evenData_wf i) false hfull (by rw [hscan,hout])
    rw [hst] at hkey
    have htk : (sig q').2.2.2 = true := by
      by_contra hne
      have hne' : (sig q').2.2.2 = false := by simpa using hne
      simp only [hne',Bool.false_eq_true,
        evenData_liveKeys] at hkey
      have : (Tile.Construction.Family.Select.evenData i).keyOf r.t = 0 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 1 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 2 ∨
              (Tile.Construction.Family.Select.evenData i).keyOf r.t = 3 := by
        omega
      rcases this with h | h | h | h <;> rw [h] at hkey <;> simp at hkey
    rw [Tile.Construction.Select.Continuation.tab_keyALIGN] at hkey
    simpa [htk] using hkey

/-- The actual supplied CbpExit has ALIGN key. No existential exit is chosen. -/
theorem select_exit_key_align
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool)
    (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s) :
    exit.key = .align := by
  subst hodd
  obtain ⟨events, hev⟩ := effectPath_of_outputPath namedTakeB exit.trace.path
  have hlive : (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t < 4 := by
    have h := exit.live
    change (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t = _ at h
    rw [h]
    cases exit.key <;> decide
  have hbL : word.bits[exit.column.val]? = some exit.trace.row.b := by
    rw [exit.trace.read_eq]
    exact List.getElem?_eq_getElem exit.column.isLt
  have hk := actual_path_key_align code hcode side dig cb probe p s hp hfr
    word.bits hw exit.column.val exit.final _ events _ hev
    exit.trace.row exit.trace.row_mem exit.trace.source_eq hbL hlive
  have hkey : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId exit.key = 0 := by
    have h := exit.live
    change (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t = _ at h
    exact h.symm.trans hk
  cases hk' : exit.key <;> simp_all [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

section Tower

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Source producer on the original Tower registration. The role's actual exit
is preserved; selectReturnPriorB supplies its original parity and pristine input.
Its prior-TAKE package is retained by the installed theorem, but no independent
assumption relating a replacement exit to this return is required. -/
theorem tower_selectReturn_key_align (raw : RawSkeleton history) (n : ℕ)
    (T : Tower raw n) (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hs : (T.1 p hp).source = .selectReturn before oldChoice) :
    before.exit.key = .align := by
  obtain ⟨hodd, ⟨dig, a, s, ha, hbits⟩, hprior⟩ :=
    Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp before oldChoice hs
  exact select_exit_key_align code hcode before.exit hodd dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) a s ha
    (Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length) hbits

/-- Exact terminal-return consumer context of SeamLifts.s2_root_binding.
Body and terminal-index hypotheses are accepted unchanged, though key alignment
already holds for every registered SELECT-return role on the same actual exit. -/
theorem retained_selectReturn_key_align (raw : RawSkeleton history) (n : ℕ)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.exit.key = .align := by
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  exact tower_selectReturn_key_align raw n T p hp' before oldChoice hs

end Tower

end Tile.Construction.Align.RetainedAlignKey

-- Public type and axiom evidence for the designated acceptance environment.
#check @Tile.Construction.Align.RetainedAlignKey.actual_path_key_align
#check @Tile.Construction.Align.RetainedAlignKey.select_exit_key_align
#check @Tile.Construction.Align.RetainedAlignKey.tower_selectReturn_key_align
#check @Tile.Construction.Align.RetainedAlignKey.retained_selectReturn_key_align

#print axioms Tile.Construction.Align.RetainedAlignKey.actual_path_key_align
#print axioms Tile.Construction.Align.RetainedAlignKey.select_exit_key_align
#print axioms Tile.Construction.Align.RetainedAlignKey.tower_selectReturn_key_align
#print axioms Tile.Construction.Align.RetainedAlignKey.retained_selectReturn_key_align

