/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationChainAlias
import Tile.Section4.Round3.R5StarOrientationStationPort
import Tile.Section4.Round3.R5StarOrientationSplicePort
import Tile.Section4.Round3.R5StarOrientationHead
import Tile.Section4.Round3.R5StarOrientationFup
import Tile.Section4.Round3.R5StarOrientationEvenSplice
import Tile.Section4.Round3.R5StarOrientationDelayRetained
import Tile.Section4.Round3.R5StarOrientationOrigin
import Tile.Section4.Round3.R5StarProbeTerminal
import Tile.Section4.Round3.R5StarOrientationGateSelect
import Tile.Section4.Round3.R5StarOrientationFan
import Tile.Section4.Round3.R5StarOrientationKeyedChildren
import Tile.Section4.Round3.R5StarHeadContactEven
import Tile.Section4.Round3.R5StarOrientationTdn
import Tile.Section4.Round3.R5StarOrientationTdm
import Tile.Section4.Round3.R5StarOrientationDelay
import Tile.Section4.Round3.R5StarOrientationLft

/-!
# Orientation cone: the sum of the landed blocks

The cone `Src` of `R5StarOrientationCone` (field `orientation`) as the sum of the family blocks
committed so far: the odd Q6 core (`R5StarOrientationOddCore`), RACE55 serial roles and RET rows
(`R5StarOrientationRaceRet`), FUP rows (`R5StarOrientationFup`), the ordinary HEADs
(`R5StarOrientationHead`), the even splice (`R5StarOrientationEvenSplice`: Q6ESTITCH and the
retained even seal), the retained DELAY sources (`R5StarOrientationDelayRetained`) and
the ORIGIN rows/seal (`R5StarOrientationOrigin`) and the PROBE stations/reset sources
(`R5StarOrientationProbe`), and the gate/even SELECT sources
(`R5StarOrientationGateSelect`), FAN (`R5StarOrientationFan`) and all keyed
parities (`R5StarOrientationKeyed`).

Proved here for the sum: `tile` (nonblank U* tiles), `hin`, `hinOK` (no input is a seed port
face), `hhead`, `zmClosed`, and the `ConeLaw` clause (`SumCase`)
of every source whose family law names only children inside the sum:

* odd stations, working reset, periodic return (`OddCore.station_case`/`reset_case`/`return_case`);
* odd HEAD (child: the LN0 station occurrence);
* retained odd seal (children: original CHAIN sources and PROBE stations);
* PROBE stations and retained resets (children: PROBE sources and the RACE55 apex);
* RACE55 serial roles and RET rows (children: serial roles, RET rows and side gates);
* gates, SELECT header/stations/EXTRA and nonterminal keyed roles;
* keyed FUP terminals at either parity (child: the original FUP row);
* odd keyed ALIGN/PACE terminals (child: an actual even SELECT occurrence);
* FUP rows (children: FUP and FAN sources);
* Q6ESTITCH (children: stitch roles, the first even-seal cap);
* retained even seal (children: retained seal roles and the ORIGIN seal);
* DELAY idle-prefix terminals (child: the retained tail fork);
* TDN rows (children: the input, a TDN source, an ordinary HEAD source);
* TDM rows (children: the input, a TDM source, the first DELAY tile, the first TDN LO3 tile);
* the full DELAY block, conditional on its two remaining external child classes;
* LIFT/COPY rows, conditional on the first TRAVEL reader;
* the even ordinary HEAD, conditional on the Q6E even reader LN0 cell;
* ORIGIN rows/seal, FAN and keyed roles, conditional on the ORIGIN gate, the FAN BF launch and
the four head-50 launch boundaries respectively.

The four committed row blocks are added as the last four constructors:
`R5StarOrientationTdn` (row 24), `R5StarOrientationTdm` (row 23), the full
`R5StarOrientationDelay` (row 20) and `R5StarOrientationLft` (row 22), each with its
`hin`, `hinOK` and `tile_mem` clauses. `tdm_case` closes the first DELAY child through the
full DELAY block (`delayChild_src`) and the first TDN LO3 child through a TDN station source
(`tdnChild_src`). The full DELAY block's cone clause is stated conditionally on its two
remaining external child classes (`delayFull_sumCase_of_NChild_TRVChild`), and LIFT/COPY's
conditionally on its TRAVEL reader (`lft_sumCase_of_TRVChild`); neither disjunct is a field
or a ledger assumption. `ofRetained_tile`/`ofRetained_input` show the retained DELAY sources
are sources of the full block, so they add no new external child.

Still outside the sum (the blocks name them, their families are not yet blocks):
the even ALIGN/PACE and both BTERM keyed head-50 launch boundaries, the FAN
BF launch, the even HEAD reader LN0 (Q6E core), the ORIGIN gate child of the ORIGIN block,
the DELAY first-deposit child and the TRAVEL readers, the children of the DELAY tail fork.
The ORIGIN sources have input and membership clauses here; their `GateChild` alternative
remains external, so no closed `SumCase` for arbitrary ORIGIN sources is asserted.
The closure list — every external child of every source of the sum, its exact predicate and
the block that will discharge it — is `OrientationCertificate.REPORT.md`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The cone sources: the sum of the landed blocks. -/
inductive Src where
  | odd (s : R5StarOrientationOddCore.Src)
  | raceRet (s : R5StarOrientationRaceRet.Src)
  | fup (s : R5StarOrientationFup.Src)
  | head (s : R5StarOrientationHead.Src)
  | even (s : R5StarOrientationEvenSplice.Src)
  | delay (s : R5StarOrientationDelayRetained.Src)
  | origin (s : R5StarOrientationOrigin.Src)
  | probe (s : R5StarOrientationProbe.Src)
  | gateSelect (s : R5StarOrientationGateSelect.Src)
  | fan (s : R5StarOrientationFan.Src)
  | keyed (s : R5StarOrientationKeyed.Src)
  | tdn (s : R5StarOrientationTdn.Src)
  | tdm (s : R5StarOrientationTdm.Src)
  | delayFull (s : R5StarOrientationDelay.Src)
  | lft (s : R5StarOrientationLft.Src)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .odd s => R5StarOrientationOddCore.tileRaw s
  | .raceRet s => R5StarOrientationRaceRet.tileRaw s
  | .fup s => R5StarOrientationFup.tileRaw s
  | .head s => R5StarOrientationHead.tileRaw s
  | .even s => R5StarOrientationEvenSplice.tileRaw s
  | .delay s => R5StarOrientationDelayRetained.tileRaw s
  | .origin s => R5StarOrientationOrigin.tileRaw s
  | .probe s => R5StarOrientationProbe.tileRaw s
  | .gateSelect s => R5StarOrientationGateSelect.tileRaw s
  | .fan s => R5StarOrientationFan.tileRaw s
  | .keyed s => R5StarOrientationKeyed.tileRaw s
  | .tdn s => R5StarOrientationTdn.tileRaw s
  | .tdm s => R5StarOrientationTdm.tileRaw s
  | .delayFull s => R5StarOrientationDelay.tileRaw s
  | .lft s => R5StarOrientationLft.tileRaw s

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .odd s => R5StarOrientationOddCore.input s
  | .raceRet s => R5StarOrientationRaceRet.input s
  | .fup s => R5StarOrientationFup.input s
  | .head s => R5StarOrientationHead.input s
  | .even s => R5StarOrientationEvenSplice.input s
  | .delay s => R5StarOrientationDelayRetained.input s
  | .origin s => R5StarOrientationOrigin.input s
  | .probe s => R5StarOrientationProbe.input s
  | .gateSelect s => R5StarOrientationGateSelect.input s
  | .fan s => R5StarOrientationFan.input s
  | .keyed s => R5StarOrientationKeyed.input s
  | .tdn s => R5StarOrientationTdn.input s
  | .tdm s => R5StarOrientationTdm.input s
  | .delayFull s => R5StarOrientationDelay.input s
  | .lft s => R5StarOrientationLft.input s

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .odd s => R5StarOrientationOddCore.hin s
  | .raceRet s => R5StarOrientationRaceRet.hin s
  | .fup s => R5StarOrientationFup.hin s
  | .head s => R5StarOrientationHead.hin s
  | .even s => R5StarOrientationEvenSplice.hin s
  | .delay s => R5StarOrientationDelayRetained.hin s
  | .origin s => R5StarOrientationOrigin.hin s
  | .probe s => R5StarOrientationProbe.hin s
  | .gateSelect s => R5StarOrientationGateSelect.hin s
  | .fan s => R5StarOrientationFan.hin s
  | .keyed s => R5StarOrientationKeyed.hin s
  | .tdn s => R5StarOrientationTdn.hin s
  | .tdm s => R5StarOrientationTdm.hin s
  | .delayFull s => R5StarOrientationDelay.hin s
  | .lft s => R5StarOrientationLft.hin s

theorem tile_mem : ∀ s : Src, tileRaw s ∈ nonblankStock
  | .odd s => R5StarOrientationOddCore.tile_mem s
  | .raceRet s => R5StarOrientationRaceRet.tile_mem s
  | .fup s => R5StarOrientationFup.tile_mem s
  | .head s => R5StarOrientationHead.tile_mem s
  | .even s => R5StarOrientationEvenSplice.tile_mem s
  | .delay s => R5StarOrientationDelayRetained.tile_mem s
  | .origin s => R5StarOrientationOrigin.tile_mem s
  | .probe s => R5StarOrientationProbe.tile_mem s
  | .gateSelect s => R5StarOrientationGateSelect.tile_mem s
  | .fan s => R5StarOrientationFan.tile_mem s
  | .keyed s => R5StarOrientationKeyed.tile_mem s
  | .tdn s => R5StarOrientationTdn.tile_mem s
  | .tdm s => R5StarOrientationTdm.tile_mem s
  | .delayFull s => R5StarOrientationDelay.tile_mem s
  | .lft s => R5StarOrientationLft.tile_mem s

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## HEAD and `ZmClosed` -/

/-- **The HEAD clause**: every ordinary HEAD is a source with input `zm`. -/
theorem hhead (parity : Bool) (turn : Fin 4) :
    ∃ s : Src, (tile s).val = ordinaryHead parity turn ∧ input s = zm :=
  ⟨.head (parity, turn), rfl, rfl⟩

/-- **`ZmClosed`** for the sum. -/
theorem zmClosed : R5StarOrientationCone.ZmClosed tile :=
  R5StarOrientationHead.zmClosed tile fun turn => ⟨.head (true, turn), rfl⟩

/-! ## Port faces -/

theorem hinOK_odd : ∀ s : R5StarOrientationOddCore.Src,
    ¬ R5StarOrientationCone.PortFace (tileRaw (.odd s)) (input (.odd s))
  | .station turn s b k hk => R5StarOrientationStationPort.hinOK_station turn s b k hk
  | .reset turn r => R5StarOrientationChainAlias.hinOK_reset turn r
  | .ret turn r => R5StarOrientationChainAlias.hinOK_ret turn r
  | .seal turn r => R5StarOrientationChainAlias.hinOK_seal turn r

theorem hinOK_raceRet (s : R5StarOrientationRaceRet.Src) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.raceRet s)) (input (.raceRet s)) :=
  R5StarOrientationRaceRet.hinOK s

theorem hinOK_fup (s : R5StarOrientationFup.Src) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.fup s)) (input (.fup s)) :=
  R5StarOrientationFup.hinOK s

theorem hinOK_head (s : R5StarOrientationHead.Src) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.head s)) (input (.head s)) :=
  R5StarOrientationHead.hinOK s

theorem hinOK_even : ∀ s : R5StarOrientationEvenSplice.Src,
    ¬ R5StarOrientationCone.PortFace (tileRaw (.even s)) (input (.even s))
  | .stitch turn r => R5StarOrientationSplicePort.hinOK_stitch turn r
  | .eseal turn r => R5StarOrientationSplicePort.hinOK_eseal turn r

theorem hinOK_delay : ∀ s : R5StarOrientationDelayRetained.Src,
    ¬ R5StarOrientationCone.PortFace (tileRaw (.delay s)) (input (.delay s))
  | .idle μ p a j => R5StarOrientationSplicePort.hinOK_idle μ p a j
  | .tailFork μ p s hs j => R5StarOrientationSplicePort.hinOK_tailFork μ p s hs j
  | .travelLU r μ p => R5StarOrientationSplicePort.hinOK_travelLU r μ p

private theorem p5_input_not_port (j : Fin 4) (l : String)
    (hclosed : Q6ESourceLabels.Closed l) (hclass : P5TOwnClass.P5Cls l) :
    ¬ R5SeedRootedNative.portP (FrozenFrames.label j l) := by
  rintro ⟨k,hk⟩
  rw [R5StarOrientationResidueGate.port_eq] at hk
  have hport : Q6ESourceLabels.Closed DRPString.portLabel := by
    unfold Q6ESourceLabels.Closed DRPString.portLabel
    decide
  have hl := (P5TOwnStrings.label_eq_of_closed hclosed hport hk).2
  rw [hl] at hclass
  exact P5TOwnBase.portLabel_off hclass

/-- Original decoded PROBE inputs retain closed P5 spellings, which cannot
be the framed Q6SER HEAD launch of a seed port. -/
private theorem probe_hinOK : ∀ s : R5StarOrientationProbe.Src,
    ¬ R5StarOrientationCone.PortFace (R5StarOrientationProbe.tileRaw s)
      (R5StarOrientationProbe.input s)
  | .station j a ha => by
      obtain ⟨l,hl,hd⟩ := R5StarProbeStationFaces.in_face ha
      have hi := R5StarProbeReceivers.stile_face j a _ l hl
        (R5StarOrientationProbe.nonterm_of_decoded hd)
      rintro ⟨hz,L,hL,hport⟩
      rw [← hz] at hL
      change R5StarProbeReceivers.stile j a
        (P5TOwnFibre.turn j (R5StarProbeStationFaces.inF a)) = some L at hL
      have he := Option.some.inj (hi.symm.trans hL)
      apply p5_input_not_port j (Q6StructuralProbeReader.labelSpell l)
        (R5StarProbeReceivers.probe_closed l) (P5TOwnClass.probe_headIn l)
      rwa [he]
  | .reset j r hk hg => by
      obtain ⟨g,hg'⟩ := R5StarProbeResetFaces.in_face r hg
      have hi := R5StarProbeReceivers.rtile_face j r _ g hg'
      rintro ⟨hz,L,hL,hport⟩
      rw [← hz] at hL
      change R5StarProbeReceivers.rtile j r
        (P5TOwnFibre.turn j (R5StarProbeResetFaces.rIn r)) = some L at hL
      have he := Option.some.inj (hi.symm.trans hL)
      apply p5_input_not_port j (Q6StructuralProbeResetLN.spell g)
        (R5StarProbeReceivers.reset_closed g) (P5TOwnClass.reset_port_headIn g)
      rwa [he]

/-- **No source input is a seed port face** (the `hinOK` clause of `valid`). -/
theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tile s).val (input s)
  | .odd s => hinOK_odd s
  | .raceRet s => hinOK_raceRet s
  | .fup s => hinOK_fup s
  | .head s => hinOK_head s
  | .even s => hinOK_even s
  | .delay s => hinOK_delay s
  | .origin s => R5StarOrientationOrigin.hinOK s
  | .probe s => probe_hinOK s
  | .gateSelect s => R5StarOrientationGateSelect.hinOK s
  | .fan s => R5StarOrientationFan.hinOK s
  | .keyed s => R5StarOrientationKeyed.hinOK s
  | .tdn s => R5StarOrientationTdn.hinOK s
  | .tdm s => R5StarOrientationTdm.hinOK s
  | .delayFull s => R5StarOrientationDelay.hinOK s
  | .lft s => R5StarOrientationLft.hinOK s

/-! ## The cone clauses that close inside the sum -/

/-- The `ConeLaw` clause of one source of the sum. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

theorem of_odd {s : R5StarOrientationOddCore.Src} (h : R5StarOrientationOddCore.Case s) :
    SumCase (.odd s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem station_case (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool) (k : ℕ)
    (hk : k < (R5StarQ6StationRoute.route s b).length) : SumCase (.odd (.station turn s b k hk)) :=
  of_odd (R5StarOrientationOddCore.station_case turn s b k hk)

theorem reset_case (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    SumCase (.odd (.reset turn r)) :=
  of_odd (R5StarOrientationOddCore.reset_case turn r)

theorem return_case (turn : Fin 4) (r : Q6StructuralReturn.Role) :
    SumCase (.odd (.ret turn r)) :=
  of_odd (R5StarOrientationOddCore.return_case turn r)

/-- The retained odd seal's former external launch lands in the PROBE block. -/
theorem oddSeal_case (turn : Fin 4) (r : Q6StructuralSealLN.Role) :
    SumCase (.odd (.seal turn r)) := by
  intro u e hu hpos
  rcases R5StarOrientationProbe.seal_case turn r u e hu hpos with h | h | ⟨s,ht,hi⟩
  · exact Or.inl h
  · obtain ⟨s,ht,hi⟩ := R5StarOrientationChainAlias.chain_src turn u e.opposite h
    exact Or.inr ⟨.odd s,ht,hi.symm⟩
  · exact Or.inr ⟨.probe s,ht,hi⟩

/-- Every original PROBE station has its whole-U* child in this sum,
including the terminal fork's original RACE55 apex child. -/
theorem probeStation_case (j : Fin 4) (a : PhysicalTile 3 Q6StructuralProbeReader.Label)
    (ha : a ∈ R5StarProbeStationFaces.TS) : SumCase (.probe (.station j a ha)) := by
  intro u e hu hpos
  rcases R5StarProbeTerminal.station_case_full j a ha u e hu hpos with
    h | ⟨s,ht,hi⟩ | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩
  · exact Or.inr ⟨.raceRet s,ht,hi⟩

/-- Every retained non-guard PROBE reset source has its child in this sum. -/
theorem probeReset_case (j : Fin 4) (r : Q6StructuralProbeResetLN.Role)
    (hk : Z10BStructuralProbe.keepReset r = true) (hg : r ≠ .guard) :
    SumCase (.probe (.reset j r hk hg)) := by
  intro u e hu hpos
  rcases R5StarOrientationProbe.reset_case j r hk hg u e hu hpos with h | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩

theorem oddHead_case (turn : Fin 4) : SumCase (.head (true, turn)) := by
  intro u e hu hpos
  rcases R5StarOrientationHead.odd_case turn u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem race_case (j s : Fin 4) (r : Race55Source.Role) (hr : R5StarOrientationRaceRet.Serial r)
    (hmem : R5StarRaceLabels.raceTile j s r ∈ starInventory.stock) :
    SumCase (.raceRet (.race j s r hr hmem)) := by
  intro u e hu hpos
  rcases R5StarOrientationRaceRet.race_case_inner j s r hr hmem u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.raceRet s', hx, hd⟩

theorem stitch_case (turn : Fin 4) (r : Q6StructuralStitch.StitchRole) :
    SumCase (.even (.stitch turn r)) := by
  intro u e hu hpos
  rcases R5StarOrientationEvenSplice.stitch_case turn r u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even s', hx, hd⟩

/-- The retained even seal's original ORIGIN child now belongs to the sum.
The ORIGIN block's own gate child remains an external obligation. -/
theorem evenSeal_case (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole) :
    SumCase (.even (.eseal turn r)) := by
  intro u e hu hpos
  rcases R5StarOrientationEvenSplice.seal_case turn r u e hu hpos with
      (h | ⟨child,hchild,hinput⟩) | ⟨hchild,hinput⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even child,hchild,hinput⟩
  · have member : FamilyOriginE.rotate turn FamilyOriginE.seal0 ∈ starInventory.stock :=
      hchild ▸ hu
    refine Or.inr ⟨.origin (.seal turn member),hchild.symm,?_⟩
    change e.opposite = R5StarOrientationOrigin.σ turn ym
    have frame : R5StarOrientationOrigin.σ turn ym = OwnedFrame.turnJ turn ym := by
      fin_cases turn <;> rfl
    rw [frame]
    exact hinput

theorem idle_case (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (a : R5StarOrientationDelayIdleTerminal.IdleState) (j : Fin 4) :
    SumCase (.delay (.idle μ p a j)) := by
  intro u e hu hpos
  rcases R5StarOrientationDelayRetained.idle_case μ p a j u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.delay s', hx, hd⟩


/-- Embed a closed gate/SELECT clause without changing its actual source or child. -/
theorem of_gateSelect {s : R5StarOrientationGateSelect.Src}
    (h : R5StarOrientationGateSelect.Case s) : SumCase (.gateSelect s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨child,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect child,ht,hi⟩

theorem gate_case (turn : Fin 4) : SumCase (.gateSelect (.gate (.gate turn))) :=
  of_gateSelect (R5StarOrientationGateSelect.gate_case turn)

theorem sideGate_case (side outer : Fin 4) :
    SumCase (.gateSelect (.gate (.side side outer))) :=
  of_gateSelect (R5StarOrientationGateSelect.side_case side outer)

theorem selectHeader_case (turn : Fin 4) : SumCase (.gateSelect (.header turn)) :=
  of_gateSelect (R5StarOrientationGateSelect.header_case turn)

theorem selectStation_case (k : Fin 4)
    (o : R5StarOrientationSelectOccurrence.EvenOccurrence k) :
    SumCase (.gateSelect (.station k o)) :=
  of_gateSelect (R5StarOrientationGateSelect.station_case k o)

theorem selectExtra_case (k : Fin 4) (key : FamilySelectKeyedRouteStructural.Key) :
    SumCase (.gateSelect (.extra k key)) :=
  of_gateSelect (R5StarOrientationGateSelect.extra_case k key)

/-- The actual launch role remains excluded here; its three non-FUP keys are open. -/
theorem keyedNonterminal_case (k : Fin 4) (key : FamilySelectKeyedRouteStructural.Key)
    (r : FamilySelectKeyedRouteStructural.Role) (hn : r ≠ .head 50) :
    SumCase (.gateSelect (.keyed k key r)) :=
  of_gateSelect (R5StarOrientationGateSelect.keyed_nonterminal_case k key r hn)

/-- The terminal FUP launch retains the existing full FUP source as its child. -/
theorem keyedFupTerminal_case (k : Fin 4) :
    SumCase (.gateSelect (.keyed k .fup (.head 50))) := by
  intro u e hu hpos
  rcases R5StarOrientationGateSelect.keyed_fup_terminal k u e hu hpos with
    h | ⟨child,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.fup child,ht,hi⟩

/-- Every original RET row's side-gate child now belongs to the sum. -/
theorem ret_case (j s : Fin 4) (i : Nat) (p : Direction 3)
    (hp : R5StarRetContact.predOf i = some p)
    (hmem : R5RetNativeJ.fN j s (PassDriverReturnGenerated.inventoryTileAt i) ∈
      starInventory.stock) : SumCase (.raceRet (.ret j s i p hp hmem)) := by
  intro u e hu hpos
  rcases R5StarOrientationRaceRet.ret_case j s i p hp hmem u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨outer,side,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.raceRet child,ht,hi⟩
  · exact Or.inr ⟨.gateSelect (.gate (.side side outer)),ht.symm,hi⟩


/-- FAN sources retain their precise external BF receiver boundary. -/
theorem fan_contact (s : R5StarOrientationFan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.fan s)) u e) :
    e = input (.fan s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      R5StarOrientationFan.BFChild u e := by
  rcases R5StarOrientationFan.case s u e hu hpos with h | ⟨child,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.fan child,ht,hi⟩)
  · exact Or.inr (Or.inr h)

/-- Every original FUP source now has its FAN launch child in the sum. -/
theorem fup_case (s : R5StarOrientationFup.Src) : SumCase (.fup s) := by
  intro u e hu hpos
  rcases R5StarOrientationFup.case s u e hu hpos with h | ⟨child,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr ⟨.fup child,ht,hi⟩
  · obtain ⟨child,ht,hi⟩ := R5StarOrientationFan.fanChild_src u e hu h
    exact Or.inr ⟨.fan child,ht,hi⟩

/-- All parity/key sources retain only the actual unresolved launch alternative;
FUP and even-occurrence children already lie inside the sum. -/
theorem keyed_contact (s : R5StarOrientationKeyed.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.keyed s)) u e) :
    e = input (.keyed s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      R5StarOrientationKeyedChildren.LaunchChild u e := by
  rcases R5StarOrientationKeyedChildren.case s u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨child,ht,hi⟩ | ⟨k,o,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.keyed child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.fup child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.gateSelect (.station k o),ht.symm,hi⟩)
  · exact Or.inr (Or.inr h)

/-- Every nonterminal role at either parity closes, using the original typed
face and the already proved whole-U* nonlaunch receiver theorem. -/
theorem keyedNonterminal_all_case (k : Fin 4) (idx : FamilySelectKeyedRouteStructural.Index)
    (hn : idx.role ≠ .head 50) : SumCase (.keyed (.keyed k idx)) := by
  intro u e hu hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (R5StarOrientationSelectKeyedFibre.renderKeyed k idx) u e at hpos
  obtain ⟨L,hs,hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  obtain ⟨d,rfl⟩ : ∃ d, R5SelExhaustion.σk k d = e :=
    ⟨perm.symm e,Equiv.apply_symm_apply perm e⟩
  obtain ⟨p,hp,hpl⟩ := R5StarOrientationSelectKeyedContact.rendered_face_some k idx d L hs
  by_cases hi : d = R5OutBtermLiftJ.inDir (R5StarOrientationSelectKeyedRoles.inputPort idx.role)
  · exact Or.inl (by rw [hi]; rfl)
  have hnl : p ≠ .launch := fun heq => hn
    (R5StarOrientationKeyedChildren.launch_role (heq ▸ hp))
  obtain ⟨r,-,ht,hd⟩ := R5StarOrientationGateSelect.keyed_nonlaunch_receiver
    k idx d p hp hi hnl u hu (hr.trans (congrArg some hpl.symm))
  exact Or.inr ⟨.keyed (.keyed k ⟨idx.parity,idx.key,r⟩),ht.symm,hd⟩

/-- Either parity's FUP terminal is the actual existing FUP row on its input. -/
theorem keyedFup_all_terminal_case (k : Fin 4) (parity : Bool) :
    SumCase (.keyed (.keyed k ⟨parity,.fup,.head 50⟩)) := by
  intro u e hu hpos
  obtain ⟨L,-,hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  rcases R5StarCbpFupLaunch.launch_positive_contact k parity u e hu hpos with
    ⟨hz,-⟩ | ⟨row,hrow,hpred,ht,hd⟩
  · exact Or.inl (hz.trans (R5StarOrientationKeyedChildren.σk_zm k).symm)
  · have hmem : R5StarFupContact.fupTile k row ∈ starInventory.stock := ht ▸ hu
    have hsome : (R5StarFupContact.fupTile k row (R5StarFupContact.R k zm)).isSome = true := by
      rw [← ht]
      change (u (R5StarFupContact.R k R5StarCbpFupLaunch.zm)).isSome = true
      rw [← hd,hr]
      rfl
    exact Or.inr ⟨.fup (.fup k row hrow zm hpred hmem hsome),ht.symm,hd⟩

/-- Odd ALIGN and PACE terminal launches land at their actual even occurrence. -/
theorem keyedOddLaunch_case (k : Fin 4)
    (c : R5StarOrientationSelectKeyedLaunch.LaunchKey) :
    SumCase (.keyed (.keyed k (R5StarOrientationSelectKeyedLaunch.index c))) := by
  intro u e hu hpos
  rcases R5StarOrientationSelectKeyedLaunch.positive_contact k c u hu e hpos with
    h | ⟨o,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect (.station k o),ht.symm,hi⟩

/-! ## The four committed row blocks: TDN, TDM, the full DELAY block and LIFT/COPY -/

/-- **The first TDN station entry** of parity `p`, bit `b`: the annotated LU cell of pass `0`,
which receives on `zm` and carries the reader tile `readerTileL false .lu`. -/
theorem first_entry (p b : Bool) :
    ∃ en : R5Lift1J.Ent, en ∈ R5TdnStructJ.entsN p b ∧
      en.ind = zm ∧ en.t = R5Lift1J.readerTileL false .lu := by
  obtain ⟨en, hh, hc, ht⟩ := (R5TdnStructJ.allShapesN p b).head
  have member : en ∈ R5TdnStructJ.entsN p b := by
    have hhead := hh
    rw [List.head?_eq_getElem?] at hhead
    obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp hhead
    exact chosen ▸ List.getElem_mem bound
  refine ⟨en, member, ?_, ht⟩
  cases station : R5TdnStructJ.stationN p b with
  | nil => simp [R5TdnStructJ.entsN, station, R5Lift1J.annotate] at hh
  | cons m rest =>
    simp only [R5TdnStructJ.entsN, station, R5Lift1J.annotate,
      List.head?_cons, Option.some.injEq] at hh
    subst en
    change R5Lift1J.dirTo (R5Lift1J.P3 m.1) R5Lift1J.parentC = zm
    change R5Lift1J.P3 m.1 = (-1, 1, 1) at hc
    rw [hc]
    rfl

/-- **The TDM block's first-TDN child is a TDN source.**  The exact first LO3 tile
`FrozenFrames.tile f (firstLO3 0 p)` is the station source of the first entry of pass `0`,
parity `p`, bit `false`; its designated input is `zm`. -/
theorem tdnChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : R5StarOrientationTdm.TdnChild u e) :
    ∃ s' : R5StarOrientationTdn.Src,
      R5StarOrientationTdn.tileRaw s' = u ∧ e.opposite = R5StarOrientationTdn.input s' := by
  obtain ⟨f, p, hu, hd⟩ := h
  obtain ⟨en, hen, hind, hent⟩ := first_entry p false
  have hsome : en.t zm = some (R5Lift1J.LL.lo false 3) := by
    rw [hent]
    exact R5StarOrientationTdn.readerTileL_lu_zm
  have hface : R5StarTdnStationOrient.strTile 0 p false en en.ind =
      some (TdnStructuralCore.lo 0 p 3) := by
    rw [hind]
    change (en.t zm).map (R5TdnStructJ.spellN 0 p false) =
      some (TdnStructuralCore.lo 0 p 3)
    rw [hsome]
    rfl
  have hstr : R5StarTdnStationOrient.strTile 0 p false en =
      R5StarTdnRouteReceiving.firstLO3 0 p :=
    R5StarTdnRouteReceiving.station_lo3_same 0 p false en hen 0 p hface
  have hmem : FrozenFrames.tile f (R5StarTdnStationOrient.strTile 0 p false en) ∈
      starInventory.stock := by
    rw [hstr]
    exact R5StarTdnRouteReceiving.firstLO3_mem_star 0 p f
  refine ⟨.station f 0 p false en hen hmem, ?_, ?_⟩
  · show FrozenFrames.tile f (R5StarTdnStationOrient.strTile 0 p false en) = u
    rw [hstr]
    exact hu.symm
  · show e.opposite = R5StarTrvStationOrient.rot f en.ind
    rw [hind, R5StarOrientationTdn.rot_zm]
    exact hd

/-- **TDN closes.**  Its three alternatives are the input, a TDN source and an ordinary
HEAD source. -/
theorem tdn_case (s : R5StarOrientationTdn.Src) : SumCase (.tdn s) := by
  intro u e hu hpos
  rcases R5StarOrientationTdn.case s u e hu hpos with h | ⟨s', ht, hi⟩ | ⟨hh, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.tdn s', ht, hi⟩
  · exact Or.inr ⟨.head hh, ht, hi⟩

/-- **TDM closes.**  The first DELAY child is a source of the full DELAY block and the
first TDN LO3 child is a TDN station source. -/
theorem tdm_case (s : R5StarOrientationTdm.Src) : SumCase (.tdm s) := by
  intro u e hu hpos
  rcases R5StarOrientationTdm.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hd | ht
  · exact Or.inl h
  · exact Or.inr ⟨.tdm s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := R5StarOrientationDelay.delayChild_src u e hd
    exact Or.inr ⟨.delayFull s', ht, hi⟩
  · obtain ⟨s', hi', hi⟩ := tdnChild_src u e ht
    exact Or.inr ⟨.tdn s', hi', hi⟩

/-- Contact of a full DELAY source: the input, a source of the sum (the block's own sources
and the TDM sources), or one of the block's two remaining external child classes. -/
theorem delayFull_contact (s : R5StarOrientationDelay.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.delayFull s)) u e) :
    e = input (.delayFull s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      R5StarOrientationDelay.NChild u e ∨ R5StarOrientationDelay.TRVChild u e := by
  rcases R5StarOrientationDelay.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.delayFull s', ht, hi⟩)
  · exact Or.inr (Or.inr (Or.inl hN))
  · exact Or.inr (Or.inr (Or.inr hT))
  · exact Or.inr (Or.inl ⟨.tdm s', ht, hi⟩)

/-- **The full DELAY block, conditional on its two external child classes.**  The hypotheses
are exactly the child-membership statements `sumCase_of_<child>`; they are not fields,
not ledger assumptions and never dropped. -/
theorem delayFull_sumCase_of_NChild_TRVChild (s : R5StarOrientationDelay.Src)
    (hN : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationDelay.NChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s')
    (hT : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationDelay.TRVChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.delayFull s) := by
  intro u e hu hpos
  rcases delayFull_contact s u e hu hpos with h | h | hN' | hT'
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (hN u e hN')
  · exact Or.inr (hT u e hT')

/-- Contact of a LIFT/COPY source: the input, a source of the block, or the block's external
TRAVEL reader child. -/
theorem lft_contact (s : R5StarOrientationLft.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.lft s)) u e) :
    e = input (.lft s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      R5StarOrientationLft.TRVChild u e := by
  rcases R5StarOrientationLft.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.lft s', ht, hi⟩)
  · exact Or.inr (Or.inr hT)

/-- **LIFT/COPY, conditional on its TRAVEL reader child.** -/
theorem lft_sumCase_of_TRVChild (s : R5StarOrientationLft.Src)
    (hT : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationLft.TRVChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.lft s) := by
  intro u e hu hpos
  rcases lft_contact s u e hu hpos with h | h | hT'
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (hT u e hT')

/-- The retained DELAY block's tiles are the full block's tiles. -/
theorem retained_tile (s : R5StarOrientationDelayRetained.Src) :
    tileRaw (.delay s) = tileRaw (.delayFull (R5StarOrientationDelay.ofRetained s)) :=
  (R5StarOrientationDelay.ofRetained_tile s).symm

/-- The retained DELAY block's designated inputs are the full block's. -/
theorem retained_input (s : R5StarOrientationDelayRetained.Src) :
    input (.delay s) = input (.delayFull (R5StarOrientationDelay.ofRetained s)) :=
  (R5StarOrientationDelay.ofRetained_input s).symm

/-- **The retained DELAY sources add no external child**: their cone clause is the full
block's, transported along `retained_tile` and `retained_input`. -/
theorem sumCase_of_retained (s : R5StarOrientationDelayRetained.Src)
    (h : SumCase (.delayFull (R5StarOrientationDelay.ofRetained s))) : SumCase (.delay s) := by
  intro u e hu hpos
  have hpos' : 0 < bondStrength R5Platform.glue.interactionLaw
      (tileRaw (.delayFull (R5StarOrientationDelay.ofRetained s))) u e := by
    rwa [← retained_tile s]
  rcases h u e hu hpos' with hd | ⟨s', ht, hi⟩
  · exact Or.inl (by rw [retained_input s]; exact hd)
  · exact Or.inr ⟨s', ht, hi⟩

/-! ### The remaining external child classes of the older constructors

Each of these is a conditional `SumCase` whose only hypothesis is the exact
child-membership statement of one closure-list class; none is a field and none is
dropped. -/

/-- Contact of an ORIGIN source: the input, an ORIGIN source, or the ORIGIN gate child. -/
theorem origin_contact (s : R5StarOrientationOrigin.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.origin s)) u e) :
    e = input (.origin s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      R5StarOrientationOrigin.GateChild u e := by
  rcases R5StarOrientationOrigin.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hG
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.origin s', ht, hi⟩)
  · exact Or.inr (Or.inr hG)

/-- **ORIGIN rows and seal, conditional on the ORIGIN gate child.** -/
theorem origin_sumCase_of_GateChild (s : R5StarOrientationOrigin.Src)
    (hG : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationOrigin.GateChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.origin s) := by
  intro u e hu hpos
  rcases origin_contact s u e hu hpos with h | h | hG'
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (hG u e hG')

/-- **FAN, conditional on the BF launch child.** -/
theorem fan_sumCase_of_BFChild (s : R5StarOrientationFan.Src)
    (hB : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationFan.BFChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.fan s) := by
  intro u e hu hpos
  rcases fan_contact s u e hu hpos with h | h | hB'
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (hB u e hB')

/-- **Keyed roles, conditional on the four head-50 launch boundaries.** -/
theorem keyed_sumCase_of_LaunchChild (s : R5StarOrientationKeyed.Src)
    (hL : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      R5StarOrientationKeyedChildren.LaunchChild u e →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.keyed s) := by
  intro u e hu hpos
  rcases keyed_contact s u e hu hpos with h | h | hL'
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (hL u e hL')

/-- Contact of an even HEAD: the input `zm`, or the actual even reader LN0 cell of the Q6E
station with its own predecessor. -/
theorem evenHead_contact (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.head (false, turn))) u e) :
    e = input (.head (false, turn)) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = R5StarEvenHeadInstalled.receiver turn ∧
        e.opposite = R5StarEvenHeadInstalled.receiverPred turn) := by
  rcases R5StarHeadContactEven.positive_contact turn u e hu hpos with hz | ⟨ht, hp⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inr ⟨ht, hp.symm⟩)

/-- **The even ordinary HEAD, conditional on the Q6E even reader LN0 child.** -/
theorem evenHead_sumCase_of_LN0 (turn : Fin 4)
    (hN : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      u = R5StarEvenHeadInstalled.receiver turn →
      e.opposite = R5StarEvenHeadInstalled.receiverPred turn →
        ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') :
    SumCase (.head (false, turn)) := by
  intro u e hu hpos
  rcases evenHead_contact turn u e hu hpos with hz | h | ⟨ht, hp⟩
  · exact Or.inl hz
  · exact Or.inr h
  · exact Or.inr (hN u e ht hp)

end Tile.Section4.Round3.R5StarOrientationCertificate

#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.hin
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.hhead
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.zmClosed
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.station_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.reset_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.return_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.oddHead_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.race_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.stitch_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.idle_case

#check Tile.Section4.Round3.R5StarOrientationCertificate.evenSeal_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.evenSeal_case

#check Tile.Section4.Round3.R5StarOrientationOrigin.case
#check Tile.Section4.Round3.R5StarOriginContact.core
#print axioms Tile.Section4.Round3.R5StarOrientationOrigin.case

#check @Tile.Section4.Round3.R5StarOrientationCertificate.oddSeal_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.oddSeal_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.probeStation_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.probeStation_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.probeReset_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.probeReset_case

#check @Tile.Section4.Round3.R5StarOrientationCertificate.of_gateSelect
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.of_gateSelect
#check @Tile.Section4.Round3.R5StarOrientationCertificate.gate_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.gate_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.sideGate_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.sideGate_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.selectHeader_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.selectHeader_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.selectStation_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.selectStation_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.selectExtra_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.selectExtra_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyedNonterminal_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyedNonterminal_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyedFupTerminal_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyedFupTerminal_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.ret_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.ret_case

#check @Tile.Section4.Round3.R5StarOrientationCertificate.fan_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.fan_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.fup_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.fup_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyed_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyed_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyedNonterminal_all_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyedNonterminal_all_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyedFup_all_terminal_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyedFup_all_terminal_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyedOddLaunch_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyedOddLaunch_case

#check @Tile.Section4.Round3.R5StarOrientationTdn.case
#check @Tile.Section4.Round3.R5StarOrientationTdm.case
#check @Tile.Section4.Round3.R5StarOrientationDelay.case
#check @Tile.Section4.Round3.R5StarOrientationLft.case
#check @Tile.Section4.Round3.R5StarOrientationTdn.hinOK
#check @Tile.Section4.Round3.R5StarOrientationTdm.hinOK
#check @Tile.Section4.Round3.R5StarOrientationDelay.hinOK
#check @Tile.Section4.Round3.R5StarOrientationLft.hinOK

#check @Tile.Section4.Round3.R5StarOrientationCertificate.first_entry
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.first_entry
#check @Tile.Section4.Round3.R5StarOrientationCertificate.tdnChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.tdnChild_src
#check @Tile.Section4.Round3.R5StarOrientationCertificate.tdn_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.tdn_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.tdm_case
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.tdm_case
#check @Tile.Section4.Round3.R5StarOrientationCertificate.delayFull_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.delayFull_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.delayFull_sumCase_of_NChild_TRVChild
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.delayFull_sumCase_of_NChild_TRVChild
#check @Tile.Section4.Round3.R5StarOrientationCertificate.lft_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.lft_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.lft_sumCase_of_TRVChild
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.lft_sumCase_of_TRVChild
#check @Tile.Section4.Round3.R5StarOrientationCertificate.retained_tile
#check @Tile.Section4.Round3.R5StarOrientationCertificate.retained_input
#check @Tile.Section4.Round3.R5StarOrientationCertificate.sumCase_of_retained
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.sumCase_of_retained
#check @Tile.Section4.Round3.R5StarOrientationCertificate.origin_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.origin_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.origin_sumCase_of_GateChild
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.origin_sumCase_of_GateChild
#check @Tile.Section4.Round3.R5StarOrientationCertificate.fan_sumCase_of_BFChild
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.fan_sumCase_of_BFChild
#check @Tile.Section4.Round3.R5StarOrientationCertificate.keyed_sumCase_of_LaunchChild
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.keyed_sumCase_of_LaunchChild
#check @Tile.Section4.Round3.R5StarOrientationCertificate.evenHead_contact
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.evenHead_contact
#check @Tile.Section4.Round3.R5StarOrientationCertificate.evenHead_sumCase_of_LN0
#print axioms Tile.Section4.Round3.R5StarOrientationCertificate.evenHead_sumCase_of_LN0
#check @Tile.Section4.Round3.R5StarEvenHeadInstalled.receiver
#check @Tile.Section4.Round3.R5StarEvenHeadInstalled.receiverPred
#check @Tile.Section4.Round3.R5StarHeadContactEven.positive_contact

-- Lean 4.33's optional theorem-suggestion exporter exceeds its recursion limit on this
-- concrete sum. Omit only this namespace from that index; all proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "R5StarOrientationCertificate"
