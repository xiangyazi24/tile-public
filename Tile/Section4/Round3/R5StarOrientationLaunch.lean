/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationClosure
import Tile.Section4.Round3.R5StarDispatchReturnRegistration
import Tile.Section4.Round3.R5StarBtermLiftRegistration

/-!
# The remaining keyed launch contacts

The source split is by the actual keyed role, key and parity. Odd ALIGN/PACE
launches enter the existing even SELECT block; even ALIGN/PACE launches enter
the odd SELECT block; both BTERM launches enter the existing LIFT/COPY block.
The resulting full keyed contact law implies the unchanged LaunchOpen.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOrientationClosure (Src tileRaw input SumCase)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N R5StarConstruction.simulator
  P5SeamRepair.r5InventorySeam

/-- Lift the already committed nonterminal keyed contact law. -/
theorem keyedNonterminal_all_case (k : Fin 4)
    (idx : FamilySelectKeyedRouteStructural.Index)
    (hn : idx.role ≠ .head 50) :
    SumCase (.base (.keyed (.keyed k idx))) :=
  R5StarOrientationClosure.lift
    (R5StarOrientationCertificate.keyedNonterminal_all_case k idx hn)

/-- Lift the already committed FUP launch law at either parity. -/
theorem keyedFup_all_terminal_case (k : Fin 4) (parity : Bool) :
    SumCase (.base (.keyed (.keyed k ⟨parity, .fup, .head 50⟩))) :=
  R5StarOrientationClosure.lift
    (R5StarOrientationCertificate.keyedFup_all_terminal_case k parity)

/-- Odd ALIGN/PACE launches already land in even SELECT sources. -/
theorem keyedOddLaunch_case (k : Fin 4)
    (c : R5StarOrientationSelectKeyedLaunch.LaunchKey) :
    SumCase (.base (.keyed (.keyed k
      (R5StarOrientationSelectKeyedLaunch.index c)))) :=
  R5StarOrientationClosure.lift
    (R5StarOrientationCertificate.keyedOddLaunch_case k c)

/-- The original row and index-zero LU occurrence of the elbowed odd station. -/
noncomputable def oddHeaderOccurrence (k : Fin 4) (q : Nat)
    (hq : q < (FamilySelect.oddData k).n) :
    R5StarOrientationOddsel.OddOccurrence k where
  row := (FamilySelect.oddData k).rowOf q false false
  row_mem := by
    rw [CBPElbow.rows_elbow]
    exact (R5StarCbpStationLinks.odd_wf k).rowOf_mem q hq false false
  index := 0
  slot := (PassDriverSelect.pos (-1) 1 1,
    (FamilySelect.oddData k).elbow.luKind, PassDriverSelect.Mode.plain)
  slot_at := by
    rw [← List.head?_eq_getElem?]
    exact R5StarOddCbpRegistration.Elbow.head k _ _

theorem oddHeaderOccurrence_tile (k : Fin 4) (q : Nat)
    (hq : q < (FamilySelect.oddData k).n) :
    (oddHeaderOccurrence k q hq).tile =
      R5StarSeamReification.cbpHeader k true q := by
  change R5NativeSelectClassifier.renderSelect k true
    ((FamilySelect.oddData k).elbow.tile (FamilySelect.oddData k).elbow.luKind
      ((FamilySelect.oddData k).rowOf q false false)) = _
  rw [R5StarOddCbpRegistration.Elbow.tile_lu]
  rfl

theorem oddHeaderOccurrence_input (k : Fin 4) (q : Nat)
    (hq : q < (FamilySelect.oddData k).n) :
    (oddHeaderOccurrence k q hq).pred = zm := by
  change R5SelExhaustion.σk k (oddHeaderOccurrence k q hq).sourcePred = zm
  rw [(oddHeaderOccurrence k q hq).sourcePred_zero rfl]
  exact R5StarOrientationKeyedChildren.σk_zm k

/-- Every valid odd LU state is an odd SELECT source with input zm. -/
theorem oddHeader_src (k : Fin 4) (q : Nat)
    (hq : q < (FamilySelect.oddData k).n) :
    ∃ s' : Src, tileRaw s' = R5StarSeamReification.cbpHeader k true q ∧
      input s' = zm := by
  refine ⟨.oddsel (.station k (oddHeaderOccurrence k q hq)), ?_, ?_⟩
  · exact oddHeaderOccurrence_tile k q hq
  · exact oddHeaderOccurrence_input k q hq

/-- An original LIFT1 entry keeps its designated input in the full LIFT/COPY block. -/
theorem lftStation_src
    (f : Fin 4) (p : R5Lift1J.Parity) (q : LiftLft1R5Control.State) (b : Bool)
    (en : R5Lift1J.Ent)
    (hen : en ∈ R5Lift1J.ents p b (LiftLft1R5Control.written q b)) :
    ∃ s' : R5StarOrientationLft.Src,
      R5StarOrientationLft.tileRaw s' =
        FrozenFrames.tile f (R5StarLft1StationOrient.strTile p q b en) ∧
      R5StarOrientationLft.input s' = R5StarTrvStationOrient.rot f en.ind := by
  have hmem : R5StarLft1StationOrient.strTile p q b en ∈
      LiftCopyR5Family.lftFamily.stock := by
    rw [LiftCopyR5Family.lftFamily, Family.stock_union]
    apply Finset.mem_union_left
    rw [LiftLft1R5Shear.lift1Family, Family.stock_union]
    exact Finset.mem_union_left _
      (R5StarLft1StationOrient.strTile_mem_station p q b en hen)
  let s' : R5StarOrientationLft.Src :=
    ⟨f, ⟨R5StarLft1StationOrient.strTile p q b en, hmem⟩⟩
  have hface : en.t en.ind = some (R5Lift1J.inLab en) :=
    R5Lift1J.inFace_some
      ((R5Lift1J.allShapes p b (LiftLft1R5Control.written q b)).ent en hen).1
  have hin : R5StarLft1StationOrient.strTile p q b en en.ind =
      some (R5Lift1J.spellG (R5Lift1J.tag p q b (R5Lift1J.inLab en))) := by
    rw [R5StarLft1StationOrient.strTile_eq]
    simp only [R5Lift1J.relabel, hface, Option.map_some]
  have hrecv : R5StarLftCopyGrammar.RecvLft
      (R5Lift1J.spellG (R5Lift1J.tag p q b (R5Lift1J.inLab en))) en.ind := by
    refine Or.inl (Or.inl ⟨_, ⟨p, q, b, en, hen, en.ind, ?_⟩, rfl, ?_⟩)
    · simp only [R5Lift1J.relabel, hface, Option.map_some]
    · exact (R5Lift1J.recv_in p q b
        (R5Lift1J.allShapes p b (LiftLft1R5Control.written q b)) en hen).2
  have hind : R5StarOrientationLft.input0 s' = en.ind := by
    classical
    by_contra hne
    have hback := (R5StarOrientationLft.input_spec s').1.2
      en.ind _ hin (Ne.symm hne)
    have bad := R5StarLftCopyGrammar.recvLft_functional _ _ _ hback hrecv
    exact Direction.opposite_ne_self en.ind bad
  refine ⟨s', rfl, ?_⟩
  change R5StarTrvStationOrient.rot f (R5StarOrientationLft.input0 s') =
    R5StarTrvStationOrient.rot f en.ind
  rw [hind]

/-- BTERM enters the initial LIFT1 LU with its full-block input exactly -z. -/
theorem lftInitial_src (f : Fin 4) (p : R5Lift1J.Parity) :
    ∃ s' : R5StarOrientationLft.Src,
      R5StarOrientationLft.tileRaw s' =
        FrozenFrames.tile f
          (LiftLft1R5Reader.readerTile p LiftLft1R5Control.initial false .lu) ∧
      R5StarOrientationLft.input s' = zm := by
  obtain ⟨en, hh, hc, ht⟩ :=
    (R5Lift1J.allShapes p false
      (LiftLft1R5Control.written LiftLft1R5Control.initial false)).head
  have hen : en ∈ R5Lift1J.ents p false
      (LiftLft1R5Control.written LiftLft1R5Control.initial false) :=
    List.mem_of_mem_head? hh
  have hind : en.ind = zm := by
    have annotated : en.ind = R5Lift1J.dirTo en.c R5Lift1J.parentC := by
      change (R5Lift1J.annotate R5Lift1J.parentC
        (R5Lift1J.stationL p false
          (LiftLft1R5Control.written LiftLft1R5Control.initial false))).head? =
            some en at hh
      cases moves : R5Lift1J.stationL p false
          (LiftLft1R5Control.written LiftLft1R5Control.initial false) with
      | nil => rw [moves] at hh; cases hh
      | cons m rest =>
          rw [moves] at hh
          simp only [R5Lift1J.annotate, List.head?_cons, Option.some.injEq] at hh
          subst en
          rfl
    rw [hc] at annotated
    exact annotated.trans (by rfl)
  have full : R5StarLft1StationOrient.strTile p LiftLft1R5Control.initial false en =
      LiftLft1R5Reader.readerTile p LiftLft1R5Control.initial false .lu := by
    rw [R5StarLft1StationOrient.strTile, ht, R5Lift1J.readerTile_eq]
  obtain ⟨s', htile, hinput⟩ :=
    lftStation_src f p LiftLft1R5Control.initial false en hen
  refine ⟨s', htile.trans (congrArg (FrozenFrames.tile f) full), ?_⟩
  rw [hinput, hind]
  exact R5StarOrientationTdn.rot_zm f

/-- Every keyed terminal receives on physical zm. -/
theorem keyedHead_input (k : Fin 4) (p : Bool)
    (key : FamilySelectKeyedRouteStructural.Key) :
    input (.base (.keyed (.keyed k ⟨p, key, .head 50⟩))) = zm := by
  change R5SelExhaustion.σk k zm = zm
  exact R5StarOrientationKeyedChildren.σk_zm k

/-- Even ALIGN and PACE head-50 outputs enter odd LU states 0 and 2. -/
theorem keyedEvenLaunch_case (k : Fin 4)
    (c : R5StarOrientationSelectKeyedLaunch.LaunchKey) :
    SumCase (.base (.keyed (.keyed k
      ⟨false, R5StarOrientationSelectKeyedLaunch.sourceKey c, .head 50⟩))) := by
  intro u e hu hpos
  by_cases hi : e = input (.base (.keyed (.keyed k
      ⟨false, R5StarOrientationSelectKeyedLaunch.sourceKey c, .head 50⟩)))
  · exact Or.inl hi
  have hne : e ≠ zm := by simpa only [keyedHead_input] using hi
  obtain ⟨L, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨he, hL⟩ := R5StarDispatchReturnRegistration.head50_noninput k false
    (R5StarOrientationSelectKeyedLaunch.sourceKey c) e L hs hne
  subst e
  rw [hL] at hr
  cases c with
  | align =>
      have ht := R5StarOddAlignInventory.star_odd_align_header k u hu hr
      obtain ⟨s', htile, hinput⟩ :=
        oddHeader_src k 0 (by fin_cases k <;> change 0 < 2904 <;> omega)
      exact Or.inr ⟨s', htile.trans ht.symm, hinput.symm⟩
  | pace =>
      have ht := R5StarOddAlignInventory.star_odd_pace_header k u hu hr
      obtain ⟨s', htile, hinput⟩ :=
        oddHeader_src k 2 (by fin_cases k <;> change 2 < 2904 <;> omega)
      exact Or.inr ⟨s', htile.trans ht.symm, hinput.symm⟩

/-- Each parity of BTERM enters the initial LIFT1 LU in the opposite parity. -/
theorem keyedBterm_case (k : Fin 4) (p : Bool) :
    SumCase (.base (.keyed (.keyed k ⟨p, .bterm, .head 50⟩))) := by
  intro u e hu hpos
  by_cases hi : e = input (.base (.keyed (.keyed k ⟨p, .bterm, .head 50⟩)))
  · exact Or.inl hi
  have hne : e ≠ zm := by simpa only [keyedHead_input] using hi
  obtain ⟨L, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨he, hL⟩ :=
    R5StarDispatchReturnRegistration.head50_noninput k p .bterm e L hs hne
  subst e
  rw [hL] at hr
  have ht := R5StarBtermLiftRegistration.star_bterm_receiver k p u hu hr
  rw [R5StarOutgoingSource.plainTile_eq] at ht
  obtain ⟨s', htile, hinput⟩ :=
    lftInitial_src (CBPElbow.cbpFrameIndex k)
      (DelayStructuralControl.Parity.ofBool (!p))
  exact Or.inr ⟨.base (.lft s'), htile.trans ht.symm, hinput.symm⟩

/-- All keyed roles have a closed contact law in the committed closure sum. -/
theorem keyed_sumCase (s : R5StarOrientationKeyed.Src) :
    SumCase (.base (.keyed s)) := by
  cases s with
  | keyed k idx =>
      rcases idx with ⟨p, key, r⟩
      by_cases hr : r = .head 50
      · subst r
        cases key with
        | fup => exact keyedFup_all_terminal_case k p
        | bterm => exact keyedBterm_case k p
        | align =>
            cases p with
            | false => exact keyedEvenLaunch_case k .align
            | true => exact keyedOddLaunch_case k .align
        | pace =>
            cases p with
            | false => exact keyedEvenLaunch_case k .pace
            | true => exact keyedOddLaunch_case k .pace
      · exact keyedNonterminal_all_case k ⟨p, key, r⟩ hr

/-- The exact launch premise of the committed closure is discharged. -/
theorem launchOpen : R5StarOrientationClosure.LaunchOpen := by
  intro s u e hu hpos hne _hLaunch
  rcases keyed_sumCase s u e hu hpos with hi | hchild
  · exact (hne hi).elim
  · exact hchild

end Tile.Section4.Round3.R5StarOrientationLaunch

#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedNonterminal_all_case
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedFup_all_terminal_case
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedOddLaunch_case
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.oddHeaderOccurrence_tile
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.oddHeaderOccurrence_input
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.oddHeader_src
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.lftStation_src
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.lftInitial_src
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedHead_input
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedEvenLaunch_case
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyedBterm_case
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.keyed_sumCase
#print axioms Tile.Section4.Round3.R5StarOrientationLaunch.launchOpen
