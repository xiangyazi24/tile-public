/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Closure
import Tile.Construction.Dispatch.ReturnRegistration
import Tile.Construction.Passes.Out.BtermLiftRegistration

/-!
# The remaining keyed launch contacts

The source split is by the actual keyed role, key and parity. Odd ALIGN/PACE
launches enter the existing even SELECT block; even ALIGN/PACE launches enter
the odd SELECT block; both BTERM launches enter the existing LIFT/COPY block.
The resulting full keyed contact law implies the unchanged LaunchOpen.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Launch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Orientation.Closure (Src tileRaw input SumCase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Lift the already committed nonterminal keyed contact law. -/
theorem keyedNonterminal_all_case (k : Fin 4)
    (idx : Tile.Construction.Family.SelectKeyedRoute.Index)
    (hn : idx.role ≠ .head 50) :
    SumCase (.base (.keyed (.keyed k idx))) :=
  Tile.Construction.Orientation.Closure.lift
    (Tile.Construction.Orientation.OrientationCertificate.keyedNonterminal_all_case k idx hn)

/-- Lift the already committed FUP launch law at either parity. -/
theorem keyedFup_all_terminal_case (k : Fin 4) (parity : Bool) :
    SumCase (.base (.keyed (.keyed k ⟨parity, .fup, .head 50⟩))) :=
  Tile.Construction.Orientation.Closure.lift
    (Tile.Construction.Orientation.OrientationCertificate.keyedFup_all_terminal_case k parity)

/-- Odd ALIGN/PACE launches already land in even SELECT sources. -/
theorem keyedOddLaunch_case (k : Fin 4)
    (c : Tile.Construction.Orientation.SelectKeyedLaunch.LaunchKey) :
    SumCase (.base (.keyed (.keyed k
      (Tile.Construction.Orientation.SelectKeyedLaunch.index c)))) :=
  Tile.Construction.Orientation.Closure.lift
    (Tile.Construction.Orientation.OrientationCertificate.keyedOddLaunch_case k c)

/-- The original row and index-zero LU occurrence of the elbowed odd station. -/
noncomputable def oddHeaderOccurrence (k : Fin 4) (q : Nat)
    (hq : q < (Tile.Construction.Family.Select.oddData k).n) :
    Tile.Construction.Orientation.Oddsel.OddOccurrence k where
  row := (Tile.Construction.Family.Select.oddData k).rowOf q false false
  row_mem := by
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
    exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf k).rowOf_mem q hq false false
  index := 0
  slot := (Tile.Construction.Select.Select.pos (-1) 1 1,
    (Tile.Construction.Family.Select.oddData k).elbow.luKind,
        Tile.Construction.Select.Select.Mode.plain)
  slot_at := by
    rw [← List.head?_eq_getElem?]
    exact Tile.Construction.Odd.CbpRegistration.Elbow.head k _ _

theorem oddHeaderOccurrence_tile (k : Fin 4) (q : Nat)
    (hq : q < (Tile.Construction.Family.Select.oddData k).n) :
    (oddHeaderOccurrence k q hq).tile =
      Tile.Construction.Select.SeamReification.cbpHeader k true q := by
  change Tile.Construction.Native.SelectClassifier.renderSelect k true
    ((Tile.Construction.Family.Select.oddData k).elbow.tile
        (Tile.Construction.Family.Select.oddData k).elbow.luKind
      ((Tile.Construction.Family.Select.oddData k).rowOf q false false)) = _
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.tile_lu]
  rfl

theorem oddHeaderOccurrence_input (k : Fin 4) (q : Nat)
    (hq : q < (Tile.Construction.Family.Select.oddData k).n) :
    (oddHeaderOccurrence k q hq).pred = zm := by
  change Tile.Construction.Labels.SelExhaustion.σk k (oddHeaderOccurrence k q hq).sourcePred = zm
  rw [(oddHeaderOccurrence k q hq).sourcePred_zero rfl]
  exact Tile.Construction.Orientation.KeyedChildren.σk_zm k

/-- Every valid odd LU state is an odd SELECT source with input zm. -/
theorem oddHeader_src (k : Fin 4) (q : Nat)
    (hq : q < (Tile.Construction.Family.Select.oddData k).n) :
    ∃ s' : Src, tileRaw s' = Tile.Construction.Select.SeamReification.cbpHeader k true q ∧
      input s' = zm := by
  refine ⟨.oddsel (.station k (oddHeaderOccurrence k q hq)), ?_, ?_⟩
  · exact oddHeaderOccurrence_tile k q hq
  · exact oddHeaderOccurrence_input k q hq

/-- An original LIFT1 entry keeps its designated input in the full LIFT/COPY block. -/
theorem lftStation_src
    (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (q : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written q b)) :
    ∃ s' : Tile.Construction.Orientation.Lft.Src,
      Tile.Construction.Orientation.Lft.tileRaw s' =
        Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p q b en) ∧
      Tile.Construction.Orientation.Lft.input s' = Tile.Construction.Travel.TrvStationOrient.rot f
          en.ind := by
  have hmem : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p q b en ∈
      Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_left _
      (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p q b en hen)
  let s' : Tile.Construction.Orientation.Lft.Src :=
    ⟨f, ⟨Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p q b en, hmem⟩⟩
  have hface : en.t en.ind = some (Tile.Construction.Passes.Lift.Lift1J.inLab en) :=
    Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b
          (Tile.Construction.Passes.Lift.Lft1Control.written q b)).ent en hen).1
  have hin : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p q b en en.ind =
      some (Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p
          q b (Tile.Construction.Passes.Lift.Lift1J.inLab en))) := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq]
    simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hface, Option.map_some]
  have hrecv : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft
      (Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p q b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en))) en.ind := by
    refine Or.inl (Or.inl ⟨_, ⟨p, q, b, en, hen, en.ind, ?_⟩, rfl, ?_⟩)
    · simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hface, Option.map_some]
    · exact (Tile.Construction.Passes.Lift.Lift1J.recv_in p q b
        (Tile.Construction.Passes.Lift.Lift1J.allShapes p b
            (Tile.Construction.Passes.Lift.Lft1Control.written q b)) en hen).2
  have hind : Tile.Construction.Orientation.Lft.input0 s' = en.ind := by
    classical
    by_contra hne
    have hback := (Tile.Construction.Orientation.Lft.input_spec s').1.2
      en.ind _ hin (Ne.symm hne)
    have bad := Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional _ _ _ hback hrecv
    exact Direction.opposite_ne_self en.ind bad
  refine ⟨s', rfl, ?_⟩
  change Tile.Construction.Travel.TrvStationOrient.rot f
      (Tile.Construction.Orientation.Lft.input0 s') =
    Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  rw [hind]

/-- BTERM enters the initial LIFT1 LU with its full-block input exactly -z. -/
theorem lftInitial_src (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) :
    ∃ s' : Tile.Construction.Orientation.Lft.Src,
      Tile.Construction.Orientation.Lft.tileRaw s' =
        Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
              Tile.Construction.Passes.Lift.Lft1Control.initial false .lu) ∧
      Tile.Construction.Orientation.Lft.input s' = zm := by
  obtain ⟨en, hh, hc, ht⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.Lft1Control.initial false)).head
  have hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p false
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.Lft1Control.initial false) :=
    List.mem_of_mem_head? hh
  have hind : en.ind = zm := by
    have annotated : en.ind = Tile.Construction.Passes.Lift.Lift1J.dirTo en.c
        Tile.Construction.Passes.Lift.Lift1J.parentC := by
      change (Tile.Construction.Passes.Lift.Lift1J.annotate
          Tile.Construction.Passes.Lift.Lift1J.parentC
        (Tile.Construction.Passes.Lift.Lift1J.stationL p false
          (Tile.Construction.Passes.Lift.Lft1Control.written
              Tile.Construction.Passes.Lift.Lft1Control.initial false))).head? =
            some en at hh
      cases moves : Tile.Construction.Passes.Lift.Lift1J.stationL p false
          (Tile.Construction.Passes.Lift.Lft1Control.written
              Tile.Construction.Passes.Lift.Lft1Control.initial false) with
      | nil => rw [moves] at hh; cases hh
      | cons m rest =>
          rw [moves] at hh
          simp only [Tile.Construction.Passes.Lift.Lift1J.annotate, List.head?_cons,
              Option.some.injEq] at hh
          subst en
          rfl
    rw [hc] at annotated
    exact annotated.trans (by rfl)
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p
      Tile.Construction.Passes.Lift.Lft1Control.initial false en =
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          Tile.Construction.Passes.Lift.Lft1Control.initial false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile, ht,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  obtain ⟨s', htile, hinput⟩ :=
    lftStation_src f p Tile.Construction.Passes.Lift.Lft1Control.initial false en hen
  refine ⟨s', htile.trans (congrArg (Tile.Construction.Frames.Frozen.tile f) full), ?_⟩
  rw [hinput, hind]
  exact Tile.Construction.Orientation.Tdn.rot_zm f

/-- Every keyed terminal receives on physical zm. -/
theorem keyedHead_input (k : Fin 4) (p : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    input (.base (.keyed (.keyed k ⟨p, key, .head 50⟩))) = zm := by
  change Tile.Construction.Labels.SelExhaustion.σk k zm = zm
  exact Tile.Construction.Orientation.KeyedChildren.σk_zm k

/-- Even ALIGN and PACE head-50 outputs enter odd LU states 0 and 2. -/
theorem keyedEvenLaunch_case (k : Fin 4)
    (c : Tile.Construction.Orientation.SelectKeyedLaunch.LaunchKey) :
    SumCase (.base (.keyed (.keyed k
      ⟨false, Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey c, .head 50⟩))) := by
  intro u e hu hpos
  by_cases hi : e = input (.base (.keyed (.keyed k
      ⟨false, Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey c, .head 50⟩)))
  · exact Or.inl hi
  have hne : e ≠ zm := by simpa only [keyedHead_input] using hi
  obtain ⟨L, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨he, hL⟩ := Tile.Construction.Dispatch.ReturnRegistration.head50_noninput k false
    (Tile.Construction.Orientation.SelectKeyedLaunch.sourceKey c) e L hs hne
  subst e
  rw [hL] at hr
  cases c with
  | align =>
      have ht := Tile.Construction.Odd.AlignInventory.star_odd_align_header k u hu hr
      obtain ⟨s', htile, hinput⟩ :=
        oddHeader_src k 0 (by fin_cases k <;> change 0 < 2904 <;> omega)
      exact Or.inr ⟨s', htile.trans ht.symm, hinput.symm⟩
  | pace =>
      have ht := Tile.Construction.Odd.AlignInventory.star_odd_pace_header k u hu hr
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
  obtain ⟨L, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨he, hL⟩ :=
    Tile.Construction.Dispatch.ReturnRegistration.head50_noninput k p .bterm e L hs hne
  subst e
  rw [hL] at hr
  have ht := Tile.Construction.Passes.Out.BtermLiftRegistration.star_bterm_receiver k p u hu hr
  rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq] at ht
  obtain ⟨s', htile, hinput⟩ :=
    lftInitial_src (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!p))
  exact Or.inr ⟨.base (.lft s'), htile.trans ht.symm, hinput.symm⟩

/-- All keyed roles have a closed contact law in the committed closure sum. -/
theorem keyed_sumCase (s : Tile.Construction.Orientation.Keyed.Src) :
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
theorem launchOpen : Tile.Construction.Orientation.Closure.LaunchOpen := by
  intro s u e hu hpos hne _hLaunch
  rcases keyed_sumCase s u e hu hpos with hi | hchild
  · exact (hne hi).elim
  · exact hchild

end Tile.Construction.Orientation.Launch

#print axioms Tile.Construction.Orientation.Launch.keyedNonterminal_all_case
#print axioms Tile.Construction.Orientation.Launch.keyedFup_all_terminal_case
#print axioms Tile.Construction.Orientation.Launch.keyedOddLaunch_case
#print axioms Tile.Construction.Orientation.Launch.oddHeaderOccurrence_tile
#print axioms Tile.Construction.Orientation.Launch.oddHeaderOccurrence_input
#print axioms Tile.Construction.Orientation.Launch.oddHeader_src
#print axioms Tile.Construction.Orientation.Launch.lftStation_src
#print axioms Tile.Construction.Orientation.Launch.lftInitial_src
#print axioms Tile.Construction.Orientation.Launch.keyedHead_input
#print axioms Tile.Construction.Orientation.Launch.keyedEvenLaunch_case
#print axioms Tile.Construction.Orientation.Launch.keyedBterm_case
#print axioms Tile.Construction.Orientation.Launch.keyed_sumCase
#print axioms Tile.Construction.Orientation.Launch.launchOpen
