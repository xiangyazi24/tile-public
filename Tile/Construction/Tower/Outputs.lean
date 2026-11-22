/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Ancestry
import Tile.Construction.Tower.Sites
import Tile.Construction.Tower.ChoiceCut

/-!
# Setting-B outputs of the sender induction on a corrected tower

Review the source analysis §3 (`ReceiverNormalizedB`), review the source analysis §5.2
(`S2PriorInputAndTake`) and §7.3 (`S4TowerEnvelope`): the sender-induction outputs that
`SourceRegistration` consumes, stated on a corrected `Tower raw n`
(`Tile.Construction.Tower.BirthChain`) instead of a complete ancestry.  Each is the
complete-ancestry theorem applied to the prefix ancestry `Tile.Construction.Tower.Ancestry.ancT`,
whose registrations are literally the tower's.

Part A strengthens the complete-ancestry descent from a SELECT return to its TAKE
(`Tile.Construction.Transport.SenderCommit.return_take_anc`) to what the prior SELECT root binding
needs (`return_take_prior`): the TAKE station is registered with **its own birth as the retained
choice** (`take_choice_self`: the choice slot of an even read-zero row is index 8 and nothing
before it is a choice, so the bound choice atom is the TAKE's own site, hence the TAKE itself by
one-site-one-occurrence), its written prefix plus its written bit is a prefix of the return's exit
output, and it has the return's word, side, parity and frame.

Part B, on a tower `T` and a registered occurrence `p` of rank `< n`:
* `receiverNormalizedB`: at a receiver role of `r`, `r.selectWord.bits` is the pristine row word
  `rowWord dig (seedCB n) (seedProbe n) a s` with `1 ≤ a ≤ n` (and `r.original.bits` encodes it);
* `outgoingEnvelopeB`: at an outgoing occurrence, the root-indexed envelope `O_at root bay`;
* `selectReturnPriorB`: at a SELECT return `final`, `final.odd = false`, its word bits are a
  pristine row word, and there is a strictly earlier registered TAKE of the tower with its own
  birth as choice, the same word, written prefix `<+: final.exit.output`, side, parity, frame —
  the data of `SelectedRootBindingPrior` for the dispatch born from this return (S2).
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime
open Tile.Construction.Tower.Ancestry Tile.Construction.Tower.BirthChain
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)
open Classical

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

/-! ## A. The TAKE of a SELECT return, with its self-choice (complete ancestry) -/

/-- No slot before index 8 of an even read-zero row is a choice slot. -/
theorem no_choice_before_eight (side : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots false bp).take 8).any
        Tile.Construction.Tower.ChoiceCut.isChoice = false := by
  fin_cases side <;> cases bp <;> rfl

section Complete
variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **A registered even read-zero station at slot 8 retains its own birth as choice.** -/
theorem take_choice_self (ancestry : AuthenticatedAncestry raw) (a : history.NonseedOccurrence)
    (r : SelectStationRole) (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hreg : (ancestry.registration a).source = .selectStation r c)
    (hodd : r.odd = false) (hb : r.trace.row.b = false) (hslot : r.slot.val = 8) :
    c = some (.birth (history.rank a)) := by
  have hbound := (ancestry.registration a).choice_bound
  have hnode := (ancestry.registration a).node_eq
  rw [hreg] at hbound hnode
  change r.ChoiceBinding history a c at hbound
  change (r.position, r.tile) = ((history.placement a).position, (history.placement a).tile)
    at hnode
  obtain ⟨hpos, htile⟩ := Prod.mk.inj hnode
  cases c with
  | none =>
    change r.choiceReached = false at hbound
    rw [Tile.Construction.Select.Trace.choiceReached_of_eight r hodd hb (by omega)] at hbound
    cases hbound
  | some ref =>
    obtain ⟨i, hi, hmode, hbind, -⟩ := hbound
    have hi8 : i.val = 8 := by
      by_contra hne
      have hlt : i.val < 8 := by omega
      have hget : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b
          r.trace.row.bp).take 8)[i.val]? =
          some (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
              r.trace.row.b
            r.trace.row.bp).get i) := by
        rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem i.isLt]
        rfl
      have hany : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b
          r.trace.row.bp).take 8).any Tile.Construction.Tower.ChoiceCut.isChoice = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hget, by
          unfold Tile.Construction.Tower.ChoiceCut.isChoice
          rw [hmode]
          rfl⟩
      rw [Tile.Construction.Return.Take.cbpData_even hodd, hb, no_choice_before_eight] at hany
      cases hany
    have hi' : i = r.slot := Fin.ext (by omega)
    subst hi'
    change history.Binds ref r.position r.tile at hbind
    rw [hpos, htile] at hbind
    cases ref with
    | seed q =>
      obtain ⟨hq, hs⟩ := hbind
      rw [hq, Tile.Construction.Tower.Sites.history_nonseed history a] at hs
      cases hs
    | birth m =>
      change history.lookup m = some ((history.placement a).position, (history.placement a).tile)
        at hbind
      obtain ⟨z, hz, hzpos, -⟩ := Tile.Construction.Tower.BindingReindex.lookup_some history hbind
      have hza : z = a := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
          hzpos
      subst hza
      rw [hz]

/-- `Tile.Construction.Transport.SenderCommit.return_station_anc` with the frame kept. -/
theorem return_station_frame (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw fin child ∧
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧ r.frame = role.frame ∧
        r.column.val = role.exit.column.val ∧
        r.trace.writtenPrefix = role.exit.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, Relation.ReflTransGen.single hpc, hps, hw, hs, ho, hf, hcol,
          hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hanc, hreg, hw', hs', ho', hf', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hanc.tail hpc, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho,
          hf'.trans hf, hcol'.trans hcol, hwp'.trans hwp⟩

/-- **The TAKE of a registered SELECT return, as the prior root binding needs it**
(`Tile.Construction.Transport.SenderCommit.return_take_anc` with the choice, written prefix, side
and frame): a strictly earlier registered semantic TAKE station with its own birth as the retained
choice, the return's word, its written prefix plus written bit a prefix of the exit output, and the
return's side, parity and frame. -/
theorem return_take_prior (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole),
      Anc raw a child ∧ history.rank a < history.rank child ∧
      (ancestry.registration a).source = .selectStation sr (some (.birth (history.rank a))) ∧
      sr.IsTake ∧ sr.word = role.word ∧
      sr.trace.writtenPrefix ++ [sr.trace.row.bp] <+: role.exit.output ∧
      sr.side = role.side ∧ sr.odd = role.odd ∧ sr.frame = role.frame := by
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
      Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
  -- the exit's own option path and its named TAKE column
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB
      ex.path
  have hL : L + 1 = v.length := role.exit.final
  have hbL : v[L]? = some ex.row.b := by
    rw [ex.read_eq]; exact List.getElem?_eq_getElem role.exit.column.isLt
  obtain ⟨c, hc⟩ : ∃ c : Nat, events[c]? = some true := by
    have hev' := hev
    rw [← hDdef, hD] at hev'
    have hr := ex.row_mem
    change ex.row ∈ D.rows at hr
    rw [hD] at hr
    have hlive := role.exit.live
    change D.keyOf ex.row.t = _ at hlive
    rw [hD] at hlive
    refine Tile.Construction.Select.ExitTake.exit_took code hcode role.side W v p s hEnc L hL _
        events
      ex.state hev' ex.row hr ex.source_eq hbL ?_
    rw [hlive]
    cases role.exit.key <;> decide
  have hclen : c < L := by
    have h1 := (List.getElem?_eq_some_iff.mp hc).1
    have h2 := hev.lengths.2
    rw [List.length_take, Nat.min_eq_left (by omega)] at h2
    omega
  -- split the exit path at column c
  have hsplit : v.take L = v.take c ++ (v.drop c).take (L - c) := by
    calc v.take L = v.take (c + (L - c)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
      _ = v.take c ++ (v.drop c).take (L - c) := List.take_add
  have hcv : c < v.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, L - c = m + 1 := ⟨L - c - 1, by omega⟩
  have hrest : (v.drop c).take (L - c) = v[c] :: (v.drop (c+1)).take m := by
    rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
  rw [hsplit, hrest] at hev
  obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev
  have hl₁ := h₁.lengths
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hcv)] at hl₁
  cases h₂ with
  | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
  have hnamed : namedTakeB u1 v[c] r1.bp r1.t = true := by
    rw [hevs, List.getElem?_append_right (by omega), show c - e₁.length = 0 by omega] at hc
    exact Option.some.inj hc
  -- the final station and the last-slot station of column c
  obtain ⟨fin, rf, cf, hancf, hfin, hwf, hsf, hof, hff, hcolf, hwpf⟩ :=
    return_station_frame ancestry child role choice hsrc
  obtain ⟨anc, r', c', hanc', hreg', hcol', hlast', hw', hs', ho', hf', hpre⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry fin rf cf hfin c
        (by rw [hcolf]; exact hclen)
  have hpre0 := hpre
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  have hfr : r'.frame = role.frame := hf'.trans hff
  -- its written prefix and bit are those of the exit path at column c
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
  have hexwp : ex.writtenPrefix = o₁ ++ r1.bp :: out2 := hout
  rw [hwpf, hexwp] at hpre
  obtain ⟨tl, htl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at htl
  have hinj := List.append_inj htl (by rw [hwplen]; omega)
  have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
  have hbp : r'.trace.row.bp = r1.bp := (List.cons.inj hinj.2).1
  -- the station's own path ends where the exit path is at column c
  have hp' : OutputPath D 3 (v.take c) r'.trace.writtenPrefix r'.trace.state := by
    have h0 := r'.trace.path
    have hI : r'.word.bits.take r'.column.val = v.take c := by rw [hcol', hw]
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW h₁.output hp' hwpo.symm
  have hr'mem : r'.trace.row ∈ D.rows := by
    have h0 := r'.trace.row_mem
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hDD] at h0
    exact h0
  have hbit : v[c]? = some r'.trace.row.b :=
    Tile.Construction.Select.Trace.read_at (r := r') (congrArg
        Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
  have hbit' : r1.b = r'.trace.row.b := by
    rw [hb1]
    rw [List.getElem?_eq_getElem hcv] at hbit
    exact Option.some.inj hbit
  have hrow : r1 = r'.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r'.trace.row r1 hr'mem hr1
      (by rw [hs1, hu1, r'.trace.source_eq]) hbit' hbp.symm
  have htake : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
    have h1 : namedTakeB r1.s r1.b r1.bp r1.t = true := by rw [hs1, hb1]; exact hnamed
    rw [← hrow]; exact h1
  obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      htake
  have hodd' : r'.odd = false := hod.trans hodd
  -- its slot-8 ancestor is the TAKE station
  have h8len : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd).slots
      r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', hanc8, hreg8, -, hslot8, hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  have hcs : c'' = some (.birth (history.rank a8)) :=
    take_choice_self ancestry a8 r'' c'' hreg8 ho'' hb'' hslot8
  rw [hcs] at hreg8
  have hancA : Anc raw a8 child := (hanc8.trans hanc').trans hancf
  have hne : a8 ≠ child := by
    intro h
    rw [h, hsrc] at hreg8
    cases hreg8
  refine ⟨a8, r'', hancA, rank_lt_of_anc_ne hancA hne, hreg8, ⟨?_, ?_⟩, by rw [hw8, hw], ?_,
    hs8.trans hsd, ho8.trans hod, hf8.trans hfr⟩
  · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
      r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake
  · -- the TAKE's written prefix and bit, a prefix of the exit output
    rw [hwp8, hrow'']
    have h1 : r'.trace.writtenPrefix ++ [r'.trace.row.bp] <+: role.exit.trace.writtenPrefix := by
      rw [← hwpf]; exact hpre0
    exact h1.trans (List.prefix_append _ _)

end Complete

/-! ## B. The outputs on a corrected tower -/

section Tower
variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **`S4TowerEnvelope`** (review the source analysis §7.3, output (iv) on the tower): every
outgoing occurrence registered in the tower carries the root-indexed envelope of some root and
bay. -/
theorem outgoingEnvelopeB (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (hs : (T.1 p hp).source = .outgoing before) :
    ∃ (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3),
      Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed root bay before := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source = .outgoing before := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨ρ, bay, -, -, -, -, -, -, hO⟩ :=
    Tile.Construction.Labels.SenderOutputs.outgoing_O
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) (ancT raw n T)
      _ before hreg
  obtain ⟨b, -, hb, -⟩ := Tile.Construction.Chain.FactsOfEnvelope.O_of_chainFacts
    (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed) hO
  exact ⟨ρ, b, hb⟩

/-- **`S2PriorInputAndTake`** (review the source analysis §5.2): at a SELECT return `final`
registered in the tower, the return is even, its word bits are a pristine row word, and a strictly
earlier TAKE station of the tower is registered with its own birth as choice, the same word, written
prefix plus written bit a prefix of `final.exit.output`, and the same side, parity and frame. -/
theorem selectReturnPriorB (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (final : SelectReturnRole) (lastChoice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hs : (T.1 p hp).source = .selectReturn final lastChoice) :
    final.odd = false ∧
    (∃ (dig : Bool × Bool) (a : ℕ) (s : Fin 4) (_ha : 1 ≤ a ∧ a ≤ code.tiles.length),
      final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
        a s) ∧
    ∃ (take : history.NonseedOccurrence) (role : SelectStationRole)
      (ht : history.rank take < n),
      history.rank take < history.rank p ∧
      (T.1 take ht).source = .selectStation role (some (.birth (history.rank take))) ∧
      role.IsTake ∧ role.word = final.word ∧
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
      role.side = final.side ∧ role.odd = final.odd ∧ role.frame = final.frame := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source =
      .selectReturn final lastChoice := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  -- the receiver whose normalized word the return reads
  obtain ⟨src, context, index, -, hsrc, hwctx, -, hodd, -⟩ :=
    Tile.Construction.Select.Input.select_return_input (ancT raw n T) _ final lastChoice hreg
  have hinv := inv_all (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, dig, a, s, ha, hEnc, hsel, -⟩ := hinv
  have hbits : final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      a s := by
    rw [hwctx]; exact hsel
  have hEncF : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      final.word.bits a s := by
    rw [hwctx]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits a s hEnc
  refine ⟨hodd, ⟨dig, a, s, ha, hbits⟩, ?_⟩
  -- the TAKE on the prefix history, returned to the tower
  obtain ⟨take', sr, -, hlt, hreg', htake, hw, hpre, hside, ho, hf⟩ :=
    return_take_prior (ancT raw n T) _ final lastChoice hreg hodd _ a s hEncF
  rw [ancT_source, rank_src raw n take'] at hreg'
  rw [rank_src raw n take', rank_src raw n ((K raw n).occ p hp), (K raw n).src_occ hp] at hlt
  exact ⟨(K raw n).src take', sr, (K raw n).src_keep take', hlt, hreg', htake, hw, hpre, hside,
    ho, hf⟩

end Tower

end

#print axioms no_choice_before_eight
#print axioms take_choice_self
#print axioms return_take_prior
#print axioms outgoingEnvelopeB
#print axioms selectReturnPriorB

end Tile.Construction.Tower.Outputs
