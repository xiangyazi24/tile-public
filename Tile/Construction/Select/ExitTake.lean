/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.PrimeRecognition
public import Tile.Construction.Passes.Cbp.Keys
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! # A live SELECT exit key was preceded by a semantic TAKE

`docs/r5-m4-proof.md` §1 NoPostSelectBeforeDecode ("reverse actual ancestry to a
completed canonical SELECT row; its earlier semantic TAKE"), table half.

On a word that `Encodes` a SELECT row, take an actual option path of the even
installed table from the SELECT start `3` along every bit but the last, and one
further actual row reading the last bit into a state with a live key. Then some
edge of the path carries the named TAKE annotation.

* `run_active`, `terminal_active`: every node the existing local check
  (`prefixLocalCheck`, already kernel-checked per table) visits before the end of
  its input is active; in particular a proper `E` prefix ends in a keyed state;
* `body_split`: an option path along whole body symbols is explained by a legal
  semantic run, with its successor code, and a semantic `taken` that became set
  produced a true event (`take_event`);
* `scan_eq`: options are told apart by the written bit (`WF.optsFun_prop`), so an
  actual path and the act-uniform `tableScan` with the same output end alike;
* `exit_took`: the statement above, from `selEndCheckB` (a live end key needs the
  final phase with something taken).

No table is decided here: the only finite facts are the existing checked
`prefixLocalCheck`, `selEndCheckB`, `TreeOK` and `Data.WF` certificates. -/
set_option autoImplicit false
namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.PrefixLocal
open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode
  prefixEffectFact_even)

/-! ## 1. The local check visits only active states before its end -/

theorem run_active (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, ∀ k, k < input.length → ∀ out events t,
        EffectPath D edge n.1 (input.take k) out events t → active t = true := by
  intro input
  induction input with
  | nil => intro ps nodes _ n _ k hk; simp at hk
  | cons b bs ih =>
    intro ps nodes h n hn k hk out events t hp
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    cases k with
    | zero =>
      cases hp
      exact hl.1
    | succ k =>
      simp only [List.take_succ_cons] at hp
      cases hp with
      | cons s rb rest out events t r hr hs hb hkey hp =>
        have ho : (r.bp,r.t) ∈ opts n.1 b := by
          rw [← hOpts]
          simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
        exact ih (tails ps) _ hh.2.2 _ (next_mem hn ho) k
          (by simp only [List.length_cons] at hk; omega) _ _ _ hp

/-- **A proper `E` prefix from a final-phase code ends in a keyed state.** -/
theorem terminal_active (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) :
    ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k <
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length → ∀ out events t,
      EffectPath D namedTakeB x.2 ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k) out
          events t →
      4 ≤ D.keyOf t := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  -- the terminal conjunct of the local check
  have hh := (Bool.and_eq_true_iff.mp hCheck).2
  intro x hx hp k hk out events t hpath
  have h := List.all_eq_true.mp hh x hx
  have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
  simp only [hn,decide_false,Bool.false_or] at h
  have := run_active D opts active namedTakeB hOpts _ _ [initial (singletonPlans terminalPlan) x.2]
    h (initial (singletonPlans terminalPlan) x.2) (List.mem_singleton_self _) k hk out events t
        hpath
  exact ((hActive t).mp this).2

/-- The four installed even tables pass the local check. -/
theorem prefixLocalCheck_even (i : Fin 4) :
    prefixLocalCheck (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 = true := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.check
  · exact Tile.Construction.Select.PrefixEffectBF1e.check
  · exact Tile.Construction.Select.PrefixEffectBF2e.check
  · exact Tile.Construction.Select.PrefixEffectBF3e.check

theorem treeOK_even (i : Fin 4) :
    Tile.Construction.Select.TraceTable.TreeOK (Tile.Construction.Family.Select.evenData i) := by
  fin_cases i
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

/-! ## 2. A body run, its successor code and its TAKE events -/

/-- A step that sets `taken` is a semantic TAKE: its fifth event bit is true. -/
theorem take_event {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {s s' : Tile.Construction.Passes.Out.CarriedWord.Sym}
    {a : Tile.Construction.Encoding.SelectionAutomaton.Act}
        {r : Tile.Construction.Passes.Out.CarriedWord.SState}
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r))
        (hr : r.taken.isSome = true)
    (hq : q.taken.isSome = false) :
    true ∈ expectedEvents (sig q) s a (encF s).length := by
  rcases q with ⟨b0,live,first,ord,taken⟩
  cases taken with
  | some k => simp at hq
  | none =>
    cases s with
    | flag m e t =>
      cases live with
      | false =>
        simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Bool.false_eq_true,
            ↓reduceIte,Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2] at hr
        simp at hr
      | true =>
        cases m <;> cases a <;>
          simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,
              Tile.Construction.Passes.Out.CarriedWord.selMark,↓reduceIte,Option.map_some,
            Option.map_none,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h
        all_goals obtain ⟨-,rfl⟩ := h
        all_goals first
          | (simp at hr; done)
          | (refine List.mem_map.mpr ⟨4,List.mem_range.mpr ?_,?_⟩
             · cases e <;> cases t <;> decide
             · simp [semanticTake,sig,isTake])
    | B star dag =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr
    | SEG l =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr
    | _ =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr

/-- **An option path along whole body symbols** reaches the code of an actual
legal semantic successor; if that successor has taken, an event was true. -/
theorem body_split (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body → lookupCode ct (p,sig q) = some c →
      ∀ (rest out events : List Bool) (t : Nat),
        EffectPath D namedTakeB c (body.flatMap encF ++ rest) out events t →
        ∃ (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (u : Nat)
            (o₁ o₂ e₁ e₂ : List Bool),
          out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
          lookupCode ct (body.foldl phStep p,sig q') = some u ∧
          EffectPath D namedTakeB u rest o₂ e₂ t ∧
          (q'.taken.isSome = true → q.taken.isSome = true ∨ true ∈ e₁) := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hc rest out events t hpath
    exact ⟨q,c,[],out,[],events,rfl,rfl,hc,by simpa using hpath,fun h => Or.inl h⟩
  | cons s body ih =>
    intro p q c halpha hph hc rest out events t hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc] at hpath
    obtain ⟨u1,oa,ob,ea,eb,ho,he,h₁,h₂⟩ :=
      effectPath_split (encF s) (body.flatMap encF ++ rest) c t out events hpath
    have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) oa ea u1 := by
      simpa only [List.take_length] using h₁
    obtain ⟨a,s',q'',hstep,-,hea,hcode⟩ := hFact.reverse ((p,sig q),c)
      (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u1 oa ea h₁'
    obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q'' hstep
    have hnext : lookupCode ct (phStep p s,sig qnext) = some u1 := by
      rw [hsig]
      exact hcode rfl
    obtain ⟨q',u,o₁,o₂,e₁,e₂,ho',he',hcode',hpath',htaken⟩ :=
      ih (phStep p s) qnext u1 (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
        rest ob eb t h₂
    refine ⟨q',u,oa ++ o₁,o₂,ea ++ e₁,e₂,by rw [ho,ho',List.append_assoc],
      by rw [he,he',List.append_assoc],by simpa only [List.foldl_cons] using hcode',hpath',?_⟩
    intro hq'
    rcases htaken hq' with hn | hn
    · cases hqt : q.taken.isSome
      · right
        apply List.mem_append_left
        rw [hea]
        exact take_event hactual hn hqt
      · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ hn)

/-! ## 3. Actual paths agree with the act-uniform scan -/

/-- **Options are told apart by the written bit**, so an actual path and an
act-uniform scan with the same output end in the same state. -/
theorem scan_eq {D : Data} (hW : D.WF) {edge : Nat → Bool → Bool → Nat → Bool} (a : Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D edge s input out events t →
      (D.tableScan s (input.map fun b => (b,a))).2 = out →
      (D.tableScan s (input.map fun b => (b,a))).1 = t := by
  intro s input out events t h
  induction h with
  | nil s => intro _; rfl
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro hout
    simp only [List.map_cons,Data.tableScan,List.cons.injEq] at hout ⊢
    have hsn : s < D.n := by rw [← hs]; exact ((D.mem_rows r).mp hr).1
    have hrow := hW.rowOf_mem s hsn b a
    have heq := Data.row_eq_of_opts _ hW.optsFun_prop r (D.rowOf s b a) hr hrow hs.symm hb.symm
      hout.1
    have ht : (D.pick s b a).2 = r.t := congrArg Row.t heq
    rw [ht]
    exact ih (by rw [← ht]; exact hout.2)

/-! ## 4. The live exit -/

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

theorem evenData_selEnd (i : Fin 4) :
    (Tile.Construction.Family.Select.evenData i).selEndCheckB (evenCode i)
        (Tile.Construction.Labels.SelExhaustion.tab i).base.keyALIGN =
      true := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).sel_end

theorem evenData_liveKeys (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).liveKeys =
    [0,1,2,3] :=
  (Tile.Construction.Passes.Cbp.Keys.liveKeyTables i false).2.2.2.1

/-- **A live exit key on an encoded SELECT word was preceded by a semantic TAKE.**
The path reads all but the last bit; the exit row reads the last bit. -/
theorem exit_took (code : CanonicalTargetCode 2) (hcode : code.Valid) (i : Fin 4)
    (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (L : Nat)
        (hL : L + 1 = v.length)
    (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u)
    (r : Row) (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows) (hs : r.s = u)
        (hb : v[L]? = some r.b)
    (hlive : (Tile.Construction.Family.Select.evenData i).keyOf r.t < 4) :
    ∃ c : Nat, events[c]? = some true := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  set body := rowF cc (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))
  have hv' : v = true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
      encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length = 6 := rfl
  -- the bits read by the path
  have hflat : (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF =
      body.flatMap encF ++ encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L =
      true :: (body.flatMap encF ++ (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
          5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hlast : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E)[5]? = some r.b := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hb
    exact hb
  rw [htake] at hpath
  -- the header
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨-,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t] hhead
    -- the body
    obtain ⟨q',u',o₁,o₂,e₁,e₂,-,he,hcode',hE5,htaken⟩ :=
      body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph hcode0
        ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    -- the exit row is an actual keyed step
    have hku : 4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u :=
      terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
        (by rw [hE]; omega) o₂ e₂ u hE5
    have hfull : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6) (o₂ ++ [r.bp])
            (e₂ ++ [namedTakeB u r.b r.bp r.t])
        r.t := by
      have h6 : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
          (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 5 ++ [r.b] := by
        rw [List.take_add_one,hlast,Option.toList_some]
      rw [h6]
      exact hE5.append (.cons u r.b [] [] [] r.t r hr hs rfl hku (.nil r.t))
    obtain ⟨hout,-⟩ := hFact.terminal_reverse _ hx rfl 6 (by rw [hE]) r.t _ _ hfull
    have hfull' : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E)
        (o₂ ++ [r.bp]) (e₂ ++ [namedTakeB u r.b r.bp r.t]) r.t := by
      have : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
          encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by
        rw [← hE, List.take_length]
      rwa [this] at hfull
    rw [show (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
        encF Tile.Construction.Passes.Out.CarriedWord.Sym.E by
      rw [← hE, List.take_length]] at hout
    -- the end check at this final-phase code
    have hend := List.all_eq_true.mp (evenData_selEnd i) _ hx
    have hend' := List.all_eq_true.mp hend false (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hend'
    obtain ⟨hscan,hkey⟩ := hend'
    have hst := scan_eq (evenData_wf i) false hfull' (by rw [hscan,hout])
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
    have htrue : true ∈ e₁ := by
      rcases htaken htk with h | h
      · simp [Tile.Construction.Select.Select.Data.q0] at h
      · exact h
    obtain ⟨c,hc⟩ : ∃ c : Nat, e₁[c]? = some true := List.mem_iff_getElem?.mp htrue
    refine ⟨c + 1,?_⟩
    rw [he,List.getElem?_cons_succ,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp hc).1]
    exact hc

#print axioms run_active
#print axioms terminal_active
#print axioms prefixLocalCheck_even
#print axioms treeOK_even
#print axioms take_event
#print axioms body_split
#print axioms scan_eq
#print axioms evenData_wf
#print axioms evenData_selEnd
#print axioms evenData_liveKeys
#print axioms exit_took

end Tile.Construction.Select.ExitTake
