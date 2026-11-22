/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.TakeRealized

/-! # The final binder forces TAKE for every installed fifth-bit option

The producer retains the exact four-bit prefix of the final `f` flag.
Appending any installed fifth-bit option to that same prefix and using the
semantic converse forces its event to be TAKE. No control-state census is used.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.TakeRealizedForced
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.TakeRealized
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every installed fifth-bit option after the same final-flag prefix is TAKE. -/
theorem forced_f_fifth_all_options (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start)
    (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) (hx : x ∈ ct)
    (hphase : phStep x.1.1 (Sym.flag Mark.f false false) ≠ phBad)
    (hlive : x.1.2.2.1 = true) (hno : x.1.2.2.2.2 = false)
    {u : Nat} {o4 e4 : List Bool}
    (h4 : EffectPath D namedTakeB x.2
      ((encF (Sym.flag Mark.f false false)).take 4) o4 e4 u)
    (hu : 4 ≤ D.keyOf u) :
    ∀ r ∈ D.rows, r.s = u → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  intro r hr hs hb
  have hOne : EffectPath D namedTakeB u [false] [r.bp]
      [namedTakeB u false r.bp r.t] r.t :=
    .cons u false [] [] [] r.t r hr hs hb hu (.nil r.t)
  have hFive : EffectPath D namedTakeB x.2
      ((encF (Sym.flag Mark.f false false)).take 5)
      (o4 ++ [r.bp]) (e4 ++ [namedTakeB u false r.bp r.t]) r.t := by
    simpa [encF, enc] using h4.append hOne
  have hfAlphabet : Sym.flag Mark.f false false ∈ selAlphabetF := by decide
  obtain ⟨a,s',q',hstep,-,hevents,-⟩ := hFact.reverse x hx
    (Sym.flag Mark.f false false) hfAlphabet hphase 5 (by decide) r.t
      (o4 ++ [r.bp]) (e4 ++ [namedTakeB u false r.bp r.t]) hFive
  have hact : a = Act.take :=
    (final_flag_requires_take (canon x.1.2) a s' q'
      (by simpa [canon] using hlive) (by simp [canon,hno]) hstep).1
  have hsemantic : semanticTake x.1.2 (Sym.flag Mark.f false false) a = true := by
    simp [semanticTake,isTake,hact,hlive,hno]
  have hlast : (expectedEvents x.1.2 (Sym.flag Mark.f false false) a 5).getLast? = some true :=
    (Tile.Construction.Take.PrimeRecognition.expectedEvents_last_true x.1.2
      (Sym.flag Mark.f false false) a 5).2 ⟨rfl,hsemantic⟩
  rw [← hevents] at hlast
  have hnamed : namedTakeB u false r.bp r.t = true := by
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hlast
  simpa only [hs,hb] using hnamed

/-- The retained final-flag prefix constructs a TAKE and forces every option there. -/
theorem takeRoleF_of_hbind (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s)
    (j : Fin code.tiles.length)
    (hbind : tileAt code j ∈
        bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir s))
    (hf : Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j = Mark.f) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) ∧
      ∀ r ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).rows,
        r.s = take.trace.state → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  classical
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.selectWord.bits p s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨hp, dig, cb, probe, hfr, hw, hv⟩ := hEnc'
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set mk := Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s) with hmk
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hccn : cc.n = code.tiles.length := rfl
  obtain ⟨A, R, hAR, hA, -⟩ :=
    Tile.Construction.Select.Take.render_live_split cc hwf _ hfr.1 hw mk p (by rw [hccn]; exact hp)
        s rfl
  -- the marks of the LIVE segment
  set ms := cc.tab p s with hms
  have hmsEq : ms = List.ofFn (Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)) :=
    Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s
  have hmslen : ms.length = code.tiles.length := by rw [hmsEq, List.length_ofFn]
  have hjlt : j.val < ms.length := by rw [hmslen]; exact j.isLt
  have hbinds := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mp
      hbind).2
  have hget : ∀ (i : Nat) (hi : i < ms.length), ms[i] =
      Tile.Construction.Encoding.SideEncoder.markAt
      code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)
      ⟨i, by rw [← hmslen]; exact hi⟩ := by
    intro i hi
    simp only [hmsEq, List.getElem_ofFn]
  have hmjF : ms[j.val] = Mark.f := by
    rw [hget j.val hjlt]
    simpa using hf
  have hmj : ms[j.val] = Mark.y ∨ ms[j.val] = Mark.f := by
    rw [hget]
    have hne : Tile.Construction.Encoding.SideEncoder.markAt code hcode
        (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j ≠ Mark.n :=
      fun h => ((Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff code hcode _ _ j).mp h)
          hbinds
    revert hne
    cases Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j <;> simp
  have hnotf : ∀ m ∈ ms.take j.val, m ≠ Mark.f := by
    intro m hm hmf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.length_take] at hi
    have hi' : i < j.val := lt_of_lt_of_le hi (min_le_left _ _)
    rw [List.getElem_take, hget i (by omega)] at hmf
    have := Tile.Construction.Encoding.SideEncoder.f_is_last code hcode _ _ _ hmf j hbinds
    exact absurd (show j.val ≤ i from this) (by omega)
  have hsplit : ms = ms.take j.val ++ (ms[j.val] :: ms.drop (j.val + 1)) := by
    rw [← List.drop_eq_getElem_cons hjlt, List.take_append_drop]
  have hflags : Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 ms =
      Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 (ms.take j.val) ++
        (Sym.flag ms[j.val] false false ::
          Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
              (ms.drop (j.val + 1))) := by
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Take.Sites.flagSyms_append, List.length_take,
        Nat.min_eq_left (le_of_lt hjlt),
      zero_add]
    simp [Tile.Construction.Passes.Out.CarriedWord.flagSyms]
  set fj := Sym.flag ms[j.val] false false with hfj
  have hfjF : fj = Sym.flag Mark.f false false := by
    simp only [hfj,hmjF]
  set pre := A ++ Sym.SEG true :: Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0
      (ms.take j.val)
    with hpre
  set rest' := Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
      (ms.drop (j.val + 1)) ++ R
    with hrest'
  have hrender : Tile.Construction.Passes.Out.CarriedWord.render cc mk = (pre ++ [fj]) ++
      rest' := by
    rw [hAR]
    have hem : mk.em = none := rfl
    have ht : mk.t = none := rfl
    rw [hem, ht, hflags]
    simp [hpre, hrest', List.append_assoc]
  -- phases and alphabet of the prefix through flag `j`
  obtain ⟨hph, -⟩ := render_phRun cc hfr mk rfl
  have hfjE : fj ≠ Sym.E := by simp [hfj]
  have hpfx : pre ++ [fj] <+: rowF cc mk :=
    prefix_of_ne_E hfjE (by rw [← render_eq_rowF]; exact hrender)
  obtain ⟨tl, htl⟩ := hpfx
  have hph' : PhRun ph0 (pre ++ [fj]) := phRun_prefix _ _ tl (by rw [htl]; exact hph)
  have hphPre : PhRun ph0 pre := phRun_prefix _ _ _ hph'
  have hphJ := phRun_last ph0 pre fj hph'
  have halpha : ∀ x ∈ pre ++ [fj], x ∈ selAlphabetF := fun x hx =>
    rowF_sel cc (p, s) x (by rw [← htl]; exact List.mem_append_left _ hx)
  -- the semantic run
  have hcount := Tile.Construction.Passes.Out.CarriedWord.render_count_live cc mk p s rfl hp.1 hp.2
  rw [hAR] at hcount
  simp only
      [List.count_append, List.count_cons,
      Tile.Construction.Passes.Out.CarriedWord.count_live_flagSyms,
    beq_self_eq_true, if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  obtain ⟨oA, eA, qA, runA, -, htA⟩ := frun_dead A hA0 Data.q0 rfl
  have htA' : qA.taken = none := htA
  have hseg : selectStep (fun _ => Act.skip) qA (Sym.SEG true) =
      some (Sym.SEG true, ⟨qA.b0, true, true, 0, qA.taken⟩) := rfl
  obtain ⟨oF, eF, qF, runF, hlF, htF, -⟩ := frun_skip_flags (ms.take j.val) 0 hnotf
    ⟨qA.b0, true, true, 0, qA.taken⟩ rfl htA' rfl
  have runPre := runA.append (.cons qA _ _ Act.skip _ _ oF eF qF hseg runF)
  obtain ⟨hstepT, hsem⟩ := take_step qF ms[j.val] hmj hlF htF
  -- the installed option path
  have hFact := Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
    (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
  obtain ⟨t0, hH, hc0⟩ := hFact.header_forward
  obtain ⟨t1, hP, hc1⟩ := effect_of_frun _ _ _ hFact runPre ph0 t0
    (fun x hx => halpha x (List.mem_append_left _ hx)) hphPre hc0
  obtain ⟨t2, hT⟩ := effect_of_cut _ _ _ hFact hstepT _ t1
    (halpha fj (List.mem_append_right _ (List.mem_singleton_self _))) hphJ
    (by simp [hfj, encF, enc]) hc1
  -- Split this exact symbol path after its first four bits.
  have hF45 : (encF fj).take 5 = (encF fj).take 4 ++ [false] := by
    rw [hfjF]
    rfl
  rw [hF45] at hT
  obtain ⟨u,o4,o5,e4,e5,ho4,he4,h4,h5⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split ((encF fj).take 4) [false] t1 t2 _ _ hT
  cases h5 with
  | cons _ _ _ out' events' _ r hr hs hb hk hnil =>
  cases hnil
  set I₀ : List Bool := [true] ++ (pre.flatMap encF ++ (encF fj).take 4) with hI₀
  obtain ⟨o₁,e₁,P₁⟩ : ∃ o₁ e₁, EffectPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false)
      namedTakeB 3 I₀ o₁ e₁ u := by
    have hAll4 := hH.append (hP.append h4)
    change EffectPath _ namedTakeB 3 I₀ _ _ u at hAll4
    exact ⟨_,_,hAll4⟩
  have h4f : EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)))
      namedTakeB t1 ((encF (Sym.flag Mark.f false false)).take 4) o4 e4 u := by
    rw [← hfjF]
    exact h4
  have hphaseF : phStep (pre.foldl phStep ph0) (Sym.flag Mark.f false false) ≠ phBad := by
    rw [← hfjF]
    exact hphJ
  have hX : ((pre.foldl phStep ph0,sig qF),t1) ∈
      Tile.Construction.Take.PrimeRecognition.evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)) :=
    mem_of_lookupCode hc1
  have hallOpts : ∀ r' ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false).rows,
      r'.s = u → r'.b = false → namedTakeB r'.s r'.b r'.bp r'.t = true := by
    exact forced_f_fifth_all_options
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          (2 + context.side)))
      (Tile.Construction.Take.PrimeRecognition.evenCode
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))) 3
      hFact _ hX hphaseF (by simpa only [sig] using hlF)
      (by simp only [sig,htF,Option.isSome_none]) h4f hk
  have hev : namedTakeB u false r.bp r.t = true := by
    simpa only [hs,hb] using hallOpts r hr hs hb
  -- the word read by the receiver's SELECT
  have hword : context.selectWord.bits =
      I₀ ++ (false :: (false :: rest'.flatMap encF)) := by
    rw [hv]
    unfold Tile.Construction.Select.Payload.rowWord
    rw [hrender]
    simp [hI₀, hfj, encF, enc, Tile.Construction.Select.SiteIndex.bits, List.flatMap_append]
  have hcollt : I₀.length < context.selectWord.bits.length := by
    have hl := congrArg List.length hword
    simp only [List.length_append, List.length_cons] at hl
    omega
  have htake : context.selectWord.bits.take I₀.length = I₀ := by
    rw [hword, List.take_left' rfl]
  have hgetcol : context.selectWord.bits[I₀.length]'hcollt = false := by
    simp only [hword, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  let colF : Fin context.selectWord.bits.length := ⟨I₀.length, hcollt⟩
  have hpath : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false) 3
      (context.selectWord.bits.take colF.val) o₁ u := by
    change Tile.Construction.Select.PrefixEffect.OutputPath _ 3
        (context.selectWord.bits.take I₀.length) o₁ u
    rw [htake]; exact P₁.output
  have hread : r.b = context.selectWord.bits[colF.val]'colF.isLt := hb.trans hgetcol.symm
  let tr : SelectColumn (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false
      context.selectWord.bits colF := ⟨o₁, u, hpath, r, hr, hs, hread⟩
  have h8 := Tile.Construction.Select.PrefixStations.slot_eight_lt
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
    false r.b r.bp rfl hb
  let take : SelectStationRole :=
    ⟨context.selectWord, Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side), false,
        colF, tr, ⟨8, h8⟩,
      context.selectFrame hcode hseed, (cbpFrame_sideIdx (2 + context.side)).symm⟩
  refine ⟨take, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have key : ∀ b : Bool, b = false →
        ∀ h8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).length,
        (((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).get ⟨8, h8⟩).2.2 = Tile.Construction.Select.Select.Mode.choice := by
      intro b hb' h8'
      subst hb'
      have hc := Tile.Construction.Native.SelectClassifier.even_commit_getElem
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) r.bp
      rw [List.get_eq_getElem, (List.getElem_eq_iff h8').mpr hc]
    exact key r.b hb h8
  · change namedTakeB r.s r.b r.bp r.t = true
    rw [hs, hb]; exact hev
  · change I₀.length = _
    have hlenF := Tile.Construction.Select.SiteIndex.len_flagSyms true none none 0 (ms.take j.val)
    rw [List.length_take, Nat.min_eq_left (le_of_lt hjlt)] at hlenF
    have hpreLen : (pre.flatMap encF).length = (Tile.Construction.Select.SiteIndex.bits A).length +
        6 + 6 * j.val := by
      rw [hpre, List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
      change (Tile.Construction.Select.SiteIndex.bits A).length + ((encF (Sym.SEG true)).length +
        (Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.flagSyms
            true none none 0 (ms.take j.val))).length) = _
      rw [hlenF]; simp [encF, enc]; ring
    have h4 : ((encF fj).take 4).length = 4 := by simp [hfj, encF, enc]
    rw [hI₀, List.length_append, List.length_append, hpreLen, h4, List.length_singleton]
    rw [hccn] at hA
    have hpos : 0 < code.tiles.length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjn := j.isLt
    have hs4 := s.isLt
    unfold Tile.Construction.Select.Sites.siteBit
        Tile.Construction.Select.PrefixStations.bindingSite
    have hk1 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        code.tiles.length = 4 * (p - 1) + s.val := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          j.val + code.tiles.length * (4 * (p - 1) + s.val) by ring,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hjn, zero_add]
    have hk2 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        (4 * code.tiles.length) = p - 1 := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          (code.tiles.length * s.val + j.val) + 4 * code.tiles.length * (p - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    rw [hk1, hk2]
    have hp1 : 1 ≤ p := hp.1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hA ⊢
    nlinarith
  · intro r' hr' hs' hb'
    change r'.s = u at hs'
    exact hallOpts r' hr' hs' hb'

/-- An encoded receiver input's final binder supplies an all-options forced TAKE. -/
theorem takeRoleF_allOptions_exists (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s) (j : Fin code.tiles.length)
    (hf : Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j = Mark.f) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) ∧
      ∀ r ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).rows,
        r.s = take.trace.state → r.b = false → namedTakeB r.s r.b r.bp r.t = true := by
  have hb := ((Tile.Construction.Encoding.SideEncoder.markAt_eq_f_iff code hcode _ _ j).mp hf).1
  have hbind : tileAt code j ∈ bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) :=
    (Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mpr
      ⟨Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset code j,hb⟩
  exact takeRoleF_of_hbind context hEnc j hbind hf

end
end Tile.Construction.Select.TakeRealizedForced

#print axioms Tile.Construction.Select.TakeRealizedForced.forced_f_fifth_all_options
#print axioms Tile.Construction.Select.TakeRealizedForced.takeRoleF_of_hbind
#print axioms Tile.Construction.Select.TakeRealizedForced.takeRoleF_allOptions_exists
