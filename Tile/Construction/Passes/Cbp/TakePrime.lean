/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingSource
import Tile.Construction.Take.LastClosed
import Tile.Construction.Passes.Cbp.Static45
import Tile.Construction.Passes.Cbp.InstalledContracts

/-!
# A prime TAKE face on an actual CBP station tile

`docs/r5-m1m2-proof.md` §0.1–0.2 (TakePrime, C3, C5).  Every CBP station source role
(`Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole`: SELECT, ALIGN/PACE dispatch and OUT
stations all use it) evaluates the installed option arrays `cbpData side odd` with the CBP spelling.
If its full tile carries the prime TAKE face of side `i` then

* `cbp_takePrime`: the role is on side `i`, at even parity, at its `Mode.choice` slot, on a
  read-zero row whose named edge is a semantic TAKE (`namedTakeB`);
* `cbp_takePrime_header`: if the role's row is the current row of an actual installed path
  from a header `H`, that header is `H.sel` (C5,
  `Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures`).

The side is recovered from the `c43-r1-BF<side>` namespace
(`Tile.Construction.Labels.SelExhaustion.spell_class`), the written bit and parity from the
comma-separated store spelling, the choice slot from the symbolic slot shapes
(`Tile.Construction.Native.SelectClassifier.store_slots`).  No stock, row table or transition table
is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakePrime

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Row Label Kind zp Mode)
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName wrap_eq)
open Tile.Construction.Native.SelectClassifier
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Platform.StaticContracts

/-- The CBP frame rotation fixes the upward face. -/
theorem zp_fixed (d : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d).val)).symm zp = zp := by
  fin_cases d <;> rfl

theorem parity_comma_free (p : Tile.Construction.Labels.SourceSpell.Parity) : ',' ∉
    p.text.toList := by
  cases p <;> decide

/-- The store spelling retains its parity field. -/
theorem storeLabel_parity_unique (d : Fin 4) (p p' : Tile.Construction.Labels.SourceSpell.Parity)
    (bp bp' : Bool)
    (s t s' t' : StateName) (h : storeLabel d p bp s t = storeLabel d p' bp' s' t') :
    p = p' := by
  simp only [storeLabel, wrap_eq, Tile.Construction.Labels.SourceSpell.lab] at h
  simp only [String.intercalate_cons_cons, String.intercalate_singleton,
    String.append_assoc, String.append_right_inj] at h
  obtain ⟨hp, _⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_separator_inj ',' _ _ _ _
    (parity_comma_free p) (parity_comma_free p')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc] using h)
  cases p <;> cases p' <;> first | rfl | (exact absurd hp (by decide))

theorem installedData_eq (d : Fin 4) (odd : Bool) : installedData d odd = cbpData d odd := rfl

/-- **A prime TAKE face on a CBP station role.** -/
theorem cbp_takePrime (r : CbpStationRole) (i : Fin 4) (k : Nat)
    (h : Tile.Construction.Take.Prime.TakePrime i k r.fullTile) :
    r.side = i ∧ r.odd = false ∧ r.sourceSlot.2.2 = Mode.choice ∧ r.row.b = false ∧
      Tile.Construction.Select.PrefixEffect.namedTakeB r.row.s r.row.b r.row.bp r.row.t = true := by
  obtain ⟨s, t, hsem, hz⟩ := h
  unfold CbpStationRole.fullTile CbpStationRole.sourceTile at hz
  rw [Tile.Construction.Frames.Frozen.tile_apply, zp_fixed, GlueLift.liftTile_apply, Option.map_map]
      at hz
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  -- the side, from the BF digit
  have hdig := Tile.Construction.Take.LastClosed.storeLabel_digit i .e true s t
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
  have hside : r.side = i := by
    rcases Tile.Construction.Labels.SelExhaustion.spell_class
        Tile.Construction.Passes.Cbp.Static45.cbp r.side (r.odd, l) with h1 | h1
    · have h2 : Tile.Construction.Labels.SelExhaustion.DigitBF r.side
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              r.side)
            (Tile.Construction.Family.SelectSpelling.spell r.side (r.odd, l))) := h1.append _
      rw [he] at h2
      exact Tile.Construction.Labels.SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : Tile.Construction.Labels.SelExhaustion.BStem
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              r.side)
            (Tile.Construction.Family.SelectSpelling.spell r.side (r.odd, l))) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  have hspell : Tile.Construction.Family.SelectSpelling.spell i (r.odd, l) =
      storeLabel i .e true s t := by
    rw [← hside]
    apply Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
    rw [he, hside]
  -- the store class and the symbolic slot shape
  obtain ⟨bp', hcls⟩ := Tile.Construction.Select.SpellStoreClassProved.spellStoreClass r.odd i l .e
      true s t hspell
  have hx : r.sourceSlot ∈ (installedData r.side r.odd).slots r.row.b r.row.bp :=
    List.getElem_mem _
  have hclass : r.sourceSlot.2.1.classAt zp = some (storeClass r.odd bp') := by
    have hm : ((cbpData r.side r.odd).tile r.sourceSlot.2.1 r.row zp).map Prod.fst = some l.1 := by
      unfold CbpStationRole.rawTile at hl
      rw [hl]; rfl
    rw [hcls] at hm
    simpa only [Tile.Construction.Select.Select.Data.tile, Kind.classAt, Option.map_map,
        Function.comp_def] using hm
  have hfilter : r.sourceSlot ∈ ((installedData r.side r.odd).slots r.row.b r.row.bp).filter
      (fun y => decide (y.2.1.classAt zp = some (storeClass r.odd bp'))) :=
    List.mem_filter.mpr ⟨hx, by simpa using hclass⟩
  rw [store_slots] at hfilter
  split_ifs at hfilter with hbp
  swap
  · exact absurd hfilter (List.not_mem_nil)
  have hslot := List.mem_singleton.mp hfilter
  have hkind : r.sourceSlot.2.1 = commitKind r.side r.odd bp' := congrArg (fun y => y.2.1) hslot
  have hmode : r.sourceSlot.2.2 = Mode.choice := congrArg (fun y => y.2.2) hslot
  -- the actual upward label of the commit tile
  have hrow : r.row ∈ (selectData r.side r.odd).rows := by
    have := r.row_mem
    cases hodd : r.odd <;> simp only [hodd] at this <;> exact this
  have hl' : l = (storeClass r.odd bp', [r.row.s, r.row.t]) := by
    have hc := commitTile_up r.side r.odd bp' r.row
    have hraw : r.rawTile = commitTile r.side r.odd bp' r.row := by
      unfold CbpStationRole.rawTile commitTile
      rw [hkind]
      cases r.odd <;> rfl
    rw [← hraw, hl] at hc
    exact Option.some.inj hc
  obtain ⟨a, z, hsa, hza⟩ := Tile.Construction.Select.RowNamesTransfer.selectData_skipRowNames
      r.side r.odd r.row hrow
  have hactual := Tile.Construction.Select.SkipRows.renderedCommit_store_spelling_of_rowNames r.side
      r.odd bp'
    r.row hsa hza
  rw [← hl', hside, hspell] at hactual
  have hpar := storeLabel_parity_unique i _ _ _ _ _ _ _ _ hactual
  have hodd : r.odd = false := by
    cases ho : r.odd
    · rfl
    · rw [ho] at hpar; exact absurd hpar (by decide)
  rw [hodd] at hactual
  simp only [Bool.false_eq_true, if_false] at hactual
  have hbt : bp' = true :=
    (Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel_bit_unique i _ _ _ _ _ _ _ _
        hactual).symm
  subst hbt
  have hpair := Tile.Construction.Take.PrimeRecognition.storeLabel_even_true_pair_inj i s t a z
      hactual
  refine ⟨hside, hodd, hmode, hbp.1, ?_⟩
  have hsa' := Tile.Construction.Take.PrimeRecognition.stationSemantic_of_text hsa
  have hza' := Tile.Construction.Take.PrimeRecognition.stationSemantic_of_text hza
  refine (Tile.Construction.Select.PrefixEffect.namedTakeB_spec r.row.s r.row.t r.row.b r.row.bp a z
      hsa' hza').mpr
    ⟨hbp.1, hbp.2, ?_⟩
  rw [← hpair.1, ← hpair.2]
  exact hsem

/-- An actual output path is an installed unrestricted path. -/
theorem path_of_outputPath {side : Fin 4} {odd : Bool} {start finish : Nat}
    {input output : List Bool}
    (h : Tile.Construction.Select.PrefixEffect.OutputPath (cbpData side odd) start input output
        finish) :
    InstalledCbp.Path side odd start input output finish := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out t row hr hs hb _ _ ih =>
      have hedge := ((cbpData side odd).mem_rows row).mp hr
      subst hs hb
      exact .cons hedge.2 ih

/-- **C5 at an actual CBP column.**  A prime TAKE face on a station role whose row is the
current row of an actual installed path from header `H` forces `H = H.sel`. -/
theorem cbp_takePrime_header (r : CbpStationRole) (i : Fin 4) (k : Nat)
    (h : Tile.Construction.Take.Prime.TakePrime i k r.fullTile) (header : InstalledCbp.Header)
    (input output : List Bool)
    (path : InstalledCbp.Path r.side r.odd header.index input output r.row.s) :
    header = .select := by
  obtain ⟨-, -, -, -, hn⟩ := cbp_takePrime r i k h
  obtain ⟨a, z, hs, ht, -, -, hsem⟩ :=
    Tile.Construction.Take.PrimeRecognition.namedTake_names r.row.s r.row.t r.row.b r.row.bp hn
  have hedge : InstalledCbp.Edge r.side r.odd r.row.s r.row.b r.row.bp r.row.t :=
    ((cbpData r.side r.odd).mem_rows r.row).mp r.row_mem |>.2
  have hreach : InstalledCbp.ReachableTake r.side r.odd header a z :=
    ⟨r.row.s, r.row.t, r.row.b, r.row.bp, ⟨input, output, path⟩, hedge, hn, hs, ht⟩
  exact ((Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures r.side r.odd header a z).mp
      hreach).1

#print axioms zp_fixed
#print axioms storeLabel_parity_unique
#print axioms cbp_takePrime
#print axioms path_of_outputPath
#print axioms cbp_takePrime_header

end Tile.Construction.Passes.Cbp.TakePrime
