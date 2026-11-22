/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.ChainAlias
import Tile.Construction.Orientation.StationPort
import Tile.Construction.Orientation.SplicePort
import Tile.Construction.Orientation.Head
import Tile.Construction.Orientation.Fup
import Tile.Construction.Orientation.EvenSplice
import Tile.Construction.Orientation.DelayRetained
import Tile.Construction.Orientation.Origin
import Tile.Construction.Probe.Terminal
import Tile.Construction.Orientation.GateSelect
import Tile.Construction.Orientation.Fan
import Tile.Construction.Orientation.KeyedChildren
import Tile.Construction.Head.ContactEven
import Tile.Construction.Orientation.Tdn
import Tile.Construction.Orientation.Tdm
import Tile.Construction.Orientation.Delay
import Tile.Construction.Orientation.Lft

/-!
# Orientation cone: the sum of the landed blocks

The cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`) as the sum of the
family blocks committed so far: the odd Q6 core (`Tile.Construction.Orientation.OddCore`), RACE55
serial roles and RET rows (`Tile.Construction.Orientation.RaceRet`), FUP rows
(`Tile.Construction.Orientation.Fup`), the ordinary HEADs (`Tile.Construction.Orientation.Head`),
the even splice (`Tile.Construction.Orientation.EvenSplice`: Q6ESTITCH and the retained even seal),
the retained DELAY sources (`Tile.Construction.Orientation.DelayRetained`) and the ORIGIN rows/seal
(`Tile.Construction.Orientation.Origin`) and the PROBE stations/reset sources
(`Tile.Construction.Orientation.Probe`), and the gate/even SELECT sources
(`Tile.Construction.Orientation.GateSelect`), FAN (`Tile.Construction.Orientation.Fan`) and all
keyed parities (`Tile.Construction.Orientation.Keyed`).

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
`Tile.Construction.Orientation.Tdn` (row 24), `Tile.Construction.Orientation.Tdm` (row 23), the full
`Tile.Construction.Orientation.Delay` (row 20) and `Tile.Construction.Orientation.Lft` (row 22),
each with its `hin`, `hinOK` and `tile_mem` clauses. `tdm_case` closes the first DELAY child through
the full DELAY block (`delayChild_src`) and the first TDN LO3 child through a TDN station source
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

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The cone sources: the sum of the landed blocks. -/
inductive Src where
  | odd (s : Tile.Construction.Orientation.OddCore.Src)
  | raceRet (s : Tile.Construction.Orientation.RaceRet.Src)
  | fup (s : Tile.Construction.Orientation.Fup.Src)
  | head (s : Tile.Construction.Orientation.Head.Src)
  | even (s : Tile.Construction.Orientation.EvenSplice.Src)
  | delay (s : Tile.Construction.Orientation.DelayRetained.Src)
  | origin (s : Tile.Construction.Orientation.Origin.Src)
  | probe (s : Tile.Construction.Orientation.Probe.Src)
  | gateSelect (s : Tile.Construction.Orientation.GateSelect.Src)
  | fan (s : Tile.Construction.Orientation.Fan.Src)
  | keyed (s : Tile.Construction.Orientation.Keyed.Src)
  | tdn (s : Tile.Construction.Orientation.Tdn.Src)
  | tdm (s : Tile.Construction.Orientation.Tdm.Src)
  | delayFull (s : Tile.Construction.Orientation.Delay.Src)
  | lft (s : Tile.Construction.Orientation.Lft.Src)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .odd s => Tile.Construction.Orientation.OddCore.tileRaw s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.tileRaw s
  | .fup s => Tile.Construction.Orientation.Fup.tileRaw s
  | .head s => Tile.Construction.Orientation.Head.tileRaw s
  | .even s => Tile.Construction.Orientation.EvenSplice.tileRaw s
  | .delay s => Tile.Construction.Orientation.DelayRetained.tileRaw s
  | .origin s => Tile.Construction.Orientation.Origin.tileRaw s
  | .probe s => Tile.Construction.Orientation.Probe.tileRaw s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.tileRaw s
  | .fan s => Tile.Construction.Orientation.Fan.tileRaw s
  | .keyed s => Tile.Construction.Orientation.Keyed.tileRaw s
  | .tdn s => Tile.Construction.Orientation.Tdn.tileRaw s
  | .tdm s => Tile.Construction.Orientation.Tdm.tileRaw s
  | .delayFull s => Tile.Construction.Orientation.Delay.tileRaw s
  | .lft s => Tile.Construction.Orientation.Lft.tileRaw s

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .odd s => Tile.Construction.Orientation.OddCore.input s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.input s
  | .fup s => Tile.Construction.Orientation.Fup.input s
  | .head s => Tile.Construction.Orientation.Head.input s
  | .even s => Tile.Construction.Orientation.EvenSplice.input s
  | .delay s => Tile.Construction.Orientation.DelayRetained.input s
  | .origin s => Tile.Construction.Orientation.Origin.input s
  | .probe s => Tile.Construction.Orientation.Probe.input s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.input s
  | .fan s => Tile.Construction.Orientation.Fan.input s
  | .keyed s => Tile.Construction.Orientation.Keyed.input s
  | .tdn s => Tile.Construction.Orientation.Tdn.input s
  | .tdm s => Tile.Construction.Orientation.Tdm.input s
  | .delayFull s => Tile.Construction.Orientation.Delay.input s
  | .lft s => Tile.Construction.Orientation.Lft.input s

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .odd s => Tile.Construction.Orientation.OddCore.hin s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.hin s
  | .fup s => Tile.Construction.Orientation.Fup.hin s
  | .head s => Tile.Construction.Orientation.Head.hin s
  | .even s => Tile.Construction.Orientation.EvenSplice.hin s
  | .delay s => Tile.Construction.Orientation.DelayRetained.hin s
  | .origin s => Tile.Construction.Orientation.Origin.hin s
  | .probe s => Tile.Construction.Orientation.Probe.hin s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.hin s
  | .fan s => Tile.Construction.Orientation.Fan.hin s
  | .keyed s => Tile.Construction.Orientation.Keyed.hin s
  | .tdn s => Tile.Construction.Orientation.Tdn.hin s
  | .tdm s => Tile.Construction.Orientation.Tdm.hin s
  | .delayFull s => Tile.Construction.Orientation.Delay.hin s
  | .lft s => Tile.Construction.Orientation.Lft.hin s

theorem tile_mem : ∀ s : Src, tileRaw s ∈ nonblankStock
  | .odd s => Tile.Construction.Orientation.OddCore.tile_mem s
  | .raceRet s => Tile.Construction.Orientation.RaceRet.tile_mem s
  | .fup s => Tile.Construction.Orientation.Fup.tile_mem s
  | .head s => Tile.Construction.Orientation.Head.tile_mem s
  | .even s => Tile.Construction.Orientation.EvenSplice.tile_mem s
  | .delay s => Tile.Construction.Orientation.DelayRetained.tile_mem s
  | .origin s => Tile.Construction.Orientation.Origin.tile_mem s
  | .probe s => Tile.Construction.Orientation.Probe.tile_mem s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.tile_mem s
  | .fan s => Tile.Construction.Orientation.Fan.tile_mem s
  | .keyed s => Tile.Construction.Orientation.Keyed.tile_mem s
  | .tdn s => Tile.Construction.Orientation.Tdn.tile_mem s
  | .tdm s => Tile.Construction.Orientation.Tdm.tile_mem s
  | .delayFull s => Tile.Construction.Orientation.Delay.tile_mem s
  | .lft s => Tile.Construction.Orientation.Lft.tile_mem s

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## HEAD and `ZmClosed` -/

/-! ## Port faces -/

theorem hinOK_odd : ∀ s : Tile.Construction.Orientation.OddCore.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.odd s)) (input (.odd s))
  | .station turn s b k hk => Tile.Construction.Orientation.StationPort.hinOK_station turn s b k hk
  | .reset turn r => Tile.Construction.Orientation.ChainAlias.hinOK_reset turn r
  | .ret turn r => Tile.Construction.Orientation.ChainAlias.hinOK_ret turn r
  | .seal turn r => Tile.Construction.Orientation.ChainAlias.hinOK_seal turn r

theorem hinOK_raceRet (s : Tile.Construction.Orientation.RaceRet.Src) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.raceRet s)) (input (.raceRet s)) :=
  Tile.Construction.Orientation.RaceRet.hinOK s

theorem hinOK_fup (s : Tile.Construction.Orientation.Fup.Src) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.fup s)) (input (.fup s)) :=
  Tile.Construction.Orientation.Fup.hinOK s

theorem hinOK_head (s : Tile.Construction.Orientation.Head.Src) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.head s)) (input (.head s)) :=
  Tile.Construction.Orientation.Head.hinOK s

theorem hinOK_even : ∀ s : Tile.Construction.Orientation.EvenSplice.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.even s)) (input (.even s))
  | .stitch turn r => Tile.Construction.Orientation.SplicePort.hinOK_stitch turn r
  | .eseal turn r => Tile.Construction.Orientation.SplicePort.hinOK_eseal turn r

theorem hinOK_delay : ∀ s : Tile.Construction.Orientation.DelayRetained.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.delay s)) (input (.delay s))
  | .idle μ p a j => Tile.Construction.Orientation.SplicePort.hinOK_idle μ p a j
  | .tailFork μ p s hs j => Tile.Construction.Orientation.SplicePort.hinOK_tailFork μ p s hs j
  | .travelLU r μ p => Tile.Construction.Orientation.SplicePort.hinOK_travelLU r μ p

private theorem p5_input_not_port (j : Fin 4) (l : String)
    (hclosed : Tile.Construction.Prefix.EvenSourceLabels.Closed l)
        (hclass : Tile.Construction.FrameZero.ProbeTailOwnClass.P5Cls l) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label j l) := by
  rintro ⟨k,hk⟩
  rw [Tile.Construction.Orientation.ResidueGate.port_eq] at hk
  have hport : Tile.Construction.Prefix.EvenSourceLabels.Closed
      Tile.Construction.Labels.DRPString.portLabel := by
    unfold Tile.Construction.Prefix.EvenSourceLabels.Closed
        Tile.Construction.Labels.DRPString.portLabel
    decide
  have hl := (Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed hclosed hport hk).2
  rw [hl] at hclass
  exact Tile.Construction.FrameZero.ProbeTailOwnBase.portLabel_off hclass

/-- Original decoded PROBE inputs retain closed P5 spellings, which cannot
be the framed Q6SER HEAD launch of a seed port. -/
private theorem probe_hinOK : ∀ s : Tile.Construction.Orientation.Probe.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (Tile.Construction.Orientation.Probe.tileRaw s)
      (Tile.Construction.Orientation.Probe.input s)
  | .station j a ha => by
      obtain ⟨l,hl,hd⟩ := Tile.Construction.Probe.StationFaces.in_face ha
      have hi := Tile.Construction.Probe.Receivers.stile_face j a _ l hl
        (Tile.Construction.Orientation.Probe.nonterm_of_decoded hd)
      rintro ⟨hz,L,hL,hport⟩
      rw [← hz] at hL
      change Tile.Construction.Probe.Receivers.stile j a
        (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn j
            (Tile.Construction.Probe.StationFaces.inF a)) = some L at hL
      have he := Option.some.inj (hi.symm.trans hL)
      apply p5_input_not_port j (Tile.Construction.Prefix.ProbeReader.labelSpell l)
        (Tile.Construction.Probe.Receivers.probe_closed l)
            (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
      rwa [he]
  | .reset j r hk hg => by
      obtain ⟨g,hg'⟩ := Tile.Construction.Probe.ResetFaces.in_face r hg
      have hi := Tile.Construction.Probe.Receivers.rtile_face j r _ g hg'
      rintro ⟨hz,L,hL,hport⟩
      rw [← hz] at hL
      change Tile.Construction.Probe.Receivers.rtile j r
        (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn j
            (Tile.Construction.Probe.ResetFaces.rIn r)) = some L at hL
      have he := Option.some.inj (hi.symm.trans hL)
      apply p5_input_not_port j (Tile.Construction.Prefix.ProbeResetLN.spell g)
        (Tile.Construction.Probe.Receivers.reset_closed g)
            (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn g)
      rwa [he]

/-- **No source input is a seed port face** (the `hinOK` clause of `valid`). -/
theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tile s).val (input s)
  | .odd s => hinOK_odd s
  | .raceRet s => hinOK_raceRet s
  | .fup s => hinOK_fup s
  | .head s => hinOK_head s
  | .even s => hinOK_even s
  | .delay s => hinOK_delay s
  | .origin s => Tile.Construction.Orientation.Origin.hinOK s
  | .probe s => probe_hinOK s
  | .gateSelect s => Tile.Construction.Orientation.GateSelect.hinOK s
  | .fan s => Tile.Construction.Orientation.Fan.hinOK s
  | .keyed s => Tile.Construction.Orientation.Keyed.hinOK s
  | .tdn s => Tile.Construction.Orientation.Tdn.hinOK s
  | .tdm s => Tile.Construction.Orientation.Tdm.hinOK s
  | .delayFull s => Tile.Construction.Orientation.Delay.hinOK s
  | .lft s => Tile.Construction.Orientation.Lft.hinOK s

/-! ## The cone clauses that close inside the sum -/

/-- The `ConeLaw` clause of one source of the sum. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

theorem of_odd {s : Tile.Construction.Orientation.OddCore.Src}
    (h : Tile.Construction.Orientation.OddCore.Case s) :
    SumCase (.odd s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem station_case (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
        SumCase (.odd (.station turn s b k hk)) :=
  of_odd (Tile.Construction.Orientation.OddCore.station_case turn s b k hk)

theorem reset_case (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    SumCase (.odd (.reset turn r)) :=
  of_odd (Tile.Construction.Orientation.OddCore.reset_case turn r)

theorem return_case (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    SumCase (.odd (.ret turn r)) :=
  of_odd (Tile.Construction.Orientation.OddCore.return_case turn r)

/-- The retained odd seal's former external launch lands in the PROBE block. -/
theorem oddSeal_case (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    SumCase (.odd (.seal turn r)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Probe.seal_case turn r u e hu hpos with h | h | ⟨s,ht,hi⟩
  · exact Or.inl h
  · obtain ⟨s,ht,hi⟩ := Tile.Construction.Orientation.ChainAlias.chain_src turn u e.opposite h
    exact Or.inr ⟨.odd s,ht,hi.symm⟩
  · exact Or.inr ⟨.probe s,ht,hi⟩

/-- Every original PROBE station has its whole-U* child in this sum,
including the terminal fork's original RACE55 apex child. -/
theorem probeStation_case (j : Fin 4) (a : PhysicalTile 3
    Tile.Construction.Prefix.ProbeReader.Label)
    (ha : a ∈ Tile.Construction.Probe.StationFaces.TS) : SumCase (.probe (.station j a ha)) := by
  intro u e hu hpos
  rcases Tile.Construction.Probe.Terminal.station_case_full j a ha u e hu hpos with
    h | ⟨s,ht,hi⟩ | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩
  · exact Or.inr ⟨.raceRet s,ht,hi⟩

/-- Every retained non-guard PROBE reset source has its child in this sum. -/
theorem probeReset_case (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role)
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) (hg : r ≠ .guard) :
    SumCase (.probe (.reset j r hk hg)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Probe.reset_case j r hk hg u e hu hpos with h | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩

theorem oddHead_case (turn : Fin 4) : SumCase (.head (true, turn)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Head.odd_case turn u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem race_case (j s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : Tile.Construction.Orientation.RaceRet.Serial r)
    (hmem : Tile.Construction.Race.Labels.raceTile j s r ∈ starInventory.stock) :
    SumCase (.raceRet (.race j s r hr hmem)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.RaceRet.race_case_inner j s r hr hmem u e hu hpos with
      h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.raceRet s', hx, hd⟩

theorem stitch_case (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    SumCase (.even (.stitch turn r)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.EvenSplice.stitch_case turn r u e hu hpos with
      h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even s', hx, hd⟩

/-- The retained even seal's original ORIGIN child now belongs to the sum.
The ORIGIN block's own gate child remains an external obligation. -/
theorem evenSeal_case (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    SumCase (.even (.eseal turn r)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.EvenSplice.seal_case turn r u e hu hpos with
      (h | ⟨child,hchild,hinput⟩) | ⟨hchild,hinput⟩
  · exact Or.inl h
  · exact Or.inr ⟨.even child,hchild,hinput⟩
  · have member : Tile.Construction.Family.OriginE.rotate turn
      Tile.Construction.Family.OriginE.seal0 ∈ starInventory.stock :=
      hchild ▸ hu
    refine Or.inr ⟨.origin (.seal turn member),hchild.symm,?_⟩
    change e.opposite = Tile.Construction.Orientation.Origin.σ turn ym
    have frame : Tile.Construction.Orientation.Origin.σ turn ym =
        Tile.Construction.Family.OwnedFrame.turnJ turn ym := by
      fin_cases turn <;> rfl
    rw [frame]
    exact hinput

/-- Embed a closed gate/SELECT clause without changing its actual source or child. -/
theorem of_gateSelect {s : Tile.Construction.Orientation.GateSelect.Src}
    (h : Tile.Construction.Orientation.GateSelect.Case s) : SumCase (.gateSelect s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨child,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect child,ht,hi⟩

theorem gate_case (turn : Fin 4) : SumCase (.gateSelect (.gate (.gate turn))) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.gate_case turn)

theorem sideGate_case (side outer : Fin 4) :
    SumCase (.gateSelect (.gate (.side side outer))) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.side_case side outer)

theorem selectHeader_case (turn : Fin 4) : SumCase (.gateSelect (.header turn)) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.header_case turn)

theorem selectStation_case (k : Fin 4)
    (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k) :
    SumCase (.gateSelect (.station k o)) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.station_case k o)

theorem selectExtra_case (k : Fin 4) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    SumCase (.gateSelect (.extra k key)) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.extra_case k key)

/-- Every original RET row's side-gate child now belongs to the sum. -/
theorem ret_case (j s : Fin 4) (i : Nat) (p : Direction 3)
    (hp : Tile.Construction.Return.RetContact.predOf i = some p)
    (hmem : Tile.Construction.Return.RetNativeJ.fN j s
        (Tile.Construction.Return.Generated.inventoryTileAt i) ∈
      starInventory.stock) : SumCase (.raceRet (.ret j s i p hp hmem)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.RaceRet.ret_case j s i p hp hmem u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨outer,side,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.raceRet child,ht,hi⟩
  · exact Or.inr ⟨.gateSelect (.gate (.side side outer)),ht.symm,hi⟩


/-- FAN sources retain their precise external BF receiver boundary. -/
theorem fan_contact (s : Tile.Construction.Orientation.Fan.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.fan s)) u e) :
    e = input (.fan s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      Tile.Construction.Orientation.Fan.BFChild u e := by
  rcases Tile.Construction.Orientation.Fan.case s u e hu hpos with h | ⟨child,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.fan child,ht,hi⟩)
  · exact Or.inr (Or.inr h)

/-- Every original FUP source now has its FAN launch child in the sum. -/
theorem fup_case (s : Tile.Construction.Orientation.Fup.Src) : SumCase (.fup s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Fup.case s u e hu hpos with h | ⟨child,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr ⟨.fup child,ht,hi⟩
  · obtain ⟨child,ht,hi⟩ := Tile.Construction.Orientation.Fan.fanChild_src u e hu h
    exact Or.inr ⟨.fan child,ht,hi⟩

/-- All parity/key sources retain only the actual unresolved launch alternative;
FUP and even-occurrence children already lie inside the sum. -/
theorem keyed_contact (s : Tile.Construction.Orientation.Keyed.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.keyed s)) u e) :
    e = input (.keyed s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      Tile.Construction.Orientation.KeyedChildren.LaunchChild u e := by
  rcases Tile.Construction.Orientation.KeyedChildren.case s u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨child,ht,hi⟩ | ⟨k,o,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.keyed child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.fup child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.gateSelect (.station k o),ht.symm,hi⟩)
  · exact Or.inr (Or.inr h)

/-- Every nonterminal role at either parity closes, using the original typed
face and the already proved whole-U* nonlaunch receiver theorem. -/
theorem keyedNonterminal_all_case (k : Fin 4) (idx :
    Tile.Construction.Family.SelectKeyedRoute.Index)
    (hn : idx.role ≠ .head 50) : SumCase (.keyed (.keyed k idx)) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (Tile.Construction.Orientation.SelectKeyedFibre.renderKeyed k idx) u e at hpos
  obtain ⟨L,hs,hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  obtain ⟨d,rfl⟩ : ∃ d, Tile.Construction.Labels.SelExhaustion.σk k d = e :=
    ⟨perm.symm e,Equiv.apply_symm_apply perm e⟩
  obtain ⟨p,hp,hpl⟩ := Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k idx d L
      hs
  by_cases hi : d = Tile.Construction.Passes.Out.BtermLiftJ.inDir
      (Tile.Construction.Orientation.SelectKeyedRoles.inputPort idx.role)
  · exact Or.inl (by rw [hi]; rfl)
  have hnl : p ≠ .launch := fun heq => hn
    (Tile.Construction.Orientation.KeyedChildren.launch_role (heq ▸ hp))
  obtain ⟨r,-,ht,hd⟩ := Tile.Construction.Orientation.GateSelect.keyed_nonlaunch_receiver
    k idx d p hp hi hnl u hu (hr.trans (congrArg some hpl.symm))
  exact Or.inr ⟨.keyed (.keyed k ⟨idx.parity,idx.key,r⟩),ht.symm,hd⟩

/-- Either parity's FUP terminal is the actual existing FUP row on its input. -/
theorem keyedFup_all_terminal_case (k : Fin 4) (parity : Bool) :
    SumCase (.keyed (.keyed k ⟨parity,.fup,.head 50⟩)) := by
  intro u e hu hpos
  obtain ⟨L,-,hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact k parity u e hu hpos with
    ⟨hz,-⟩ | ⟨row,hrow,hpred,ht,hd⟩
  · exact Or.inl (hz.trans (Tile.Construction.Orientation.KeyedChildren.σk_zm k).symm)
  · have hmem : Tile.Construction.Passes.Fup.Contact.fupTile k row ∈ starInventory.stock := ht ▸ hu
    have hsome : (Tile.Construction.Passes.Fup.Contact.fupTile k row
        (Tile.Construction.Passes.Fup.Contact.R k zm)).isSome = true := by
      rw [← ht]
      change (u (Tile.Construction.Passes.Fup.Contact.R k
          Tile.Construction.Passes.Cbp.FupLaunch.zm)).isSome = true
      rw [← hd,hr]
      rfl
    exact Or.inr ⟨.fup (.fup k row hrow zm hpred hmem hsome),ht.symm,hd⟩

/-- Odd ALIGN and PACE terminal launches land at their actual even occurrence. -/
theorem keyedOddLaunch_case (k : Fin 4)
    (c : Tile.Construction.Orientation.SelectKeyedLaunch.LaunchKey) :
    SumCase (.keyed (.keyed k (Tile.Construction.Orientation.SelectKeyedLaunch.index c))) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k c u hu e hpos with
    h | ⟨o,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect (.station k o),ht.symm,hi⟩

/-! ## The four committed row blocks: TDN, TDM, the full DELAY block and LIFT/COPY -/

/-- **The first TDN station entry** of parity `p`, bit `b`: the annotated LU cell of pass `0`,
which receives on `zm` and carries the reader tile `readerTileL false .lu`. -/
theorem first_entry (p b : Bool) :
    ∃ en : Tile.Construction.Passes.Lift.Lift1J.Ent, en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b ∧
      en.ind = zm ∧ en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu := by
  obtain ⟨en, hh, hc, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  have member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b := by
    have hhead := hh
    rw [List.head?_eq_getElem?] at hhead
    obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp hhead
    exact chosen ▸ List.getElem_mem bound
  refine ⟨en, member, ?_, ht⟩
  cases station : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
  | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,
      List.head?_cons, Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1, 1, 1) at hc
    rw [hc]
    rfl

/-- **The TDM block's first-TDN child is a TDN source.**  The exact first LO3 tile
`Tile.Construction.Frames.Frozen.tile f (firstLO3 0 p)` is the station source of the first entry of
pass `0`, parity `p`, bit `false`; its designated input is `zm`. -/
theorem tdnChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Tdm.TdnChild u e) :
    ∃ s' : Tile.Construction.Orientation.Tdn.Src,
      Tile.Construction.Orientation.Tdn.tileRaw s' = u ∧ e.opposite =
          Tile.Construction.Orientation.Tdn.input s' := by
  obtain ⟨f, p, hu, hd⟩ := h
  obtain ⟨en, hen, hind, hent⟩ := first_entry p false
  have hsome : en.t zm = some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) := by
    rw [hent]
    exact Tile.Construction.Orientation.Tdn.readerTileL_lu_zm
  have hface : Tile.Construction.Passes.Tdn.StationOrient.strTile 0 p false en en.ind =
      some (Tile.Construction.Passes.Tdn.Core.lo 0 p 3) := by
    rw [hind]
    change (en.t zm).map (Tile.Construction.Passes.Tdn.StructJ.spellN 0 p false) =
      some (Tile.Construction.Passes.Tdn.Core.lo 0 p 3)
    rw [hsome]
    rfl
  have hstr : Tile.Construction.Passes.Tdn.StationOrient.strTile 0 p false en =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 0 p :=
    Tile.Construction.Passes.Tdn.RouteReceiving.station_lo3_same 0 p false en hen 0 p hface
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile 0 p false en) ∈
      starInventory.stock := by
    rw [hstr]
    exact Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3_mem_star 0 p f
  refine ⟨.station f 0 p false en hen hmem, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
      0 p false en) = u
    rw [hstr]
    exact hu.symm
  · show e.opposite = Tile.Construction.Travel.TrvStationOrient.rot f en.ind
    rw [hind, Tile.Construction.Orientation.Tdn.rot_zm]
    exact hd

/-- **TDN closes.**  Its three alternatives are the input, a TDN source and an ordinary
HEAD source. -/
theorem tdn_case (s : Tile.Construction.Orientation.Tdn.Src) : SumCase (.tdn s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Tdn.case s u e hu hpos with h | ⟨s', ht, hi⟩ | ⟨hh, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.tdn s', ht, hi⟩
  · exact Or.inr ⟨.head hh, ht, hi⟩

/-- **TDM closes.**  The first DELAY child is a source of the full DELAY block and the
first TDN LO3 child is a TDN station source. -/
theorem tdm_case (s : Tile.Construction.Orientation.Tdm.Src) : SumCase (.tdm s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Tdm.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hd | ht
  · exact Or.inl h
  · exact Or.inr ⟨.tdm s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := Tile.Construction.Orientation.Delay.delayChild_src u e hd
    exact Or.inr ⟨.delayFull s', ht, hi⟩
  · obtain ⟨s', hi', hi⟩ := tdnChild_src u e ht
    exact Or.inr ⟨.tdn s', hi', hi⟩

/-- Contact of a full DELAY source: the input, a source of the sum (the block's own sources
and the TDM sources), or one of the block's two remaining external child classes. -/
theorem delayFull_contact (s : Tile.Construction.Orientation.Delay.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.delayFull s)) u e) :
    e = input (.delayFull s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Delay.NChild u e ∨ Tile.Construction.Orientation.Delay.TRVChild
          u e := by
  rcases Tile.Construction.Orientation.Delay.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.delayFull s', ht, hi⟩)
  · exact Or.inr (Or.inr (Or.inl hN))
  · exact Or.inr (Or.inr (Or.inr hT))
  · exact Or.inr (Or.inl ⟨.tdm s', ht, hi⟩)

/-- Contact of a LIFT/COPY source: the input, a source of the block, or the block's external
TRAVEL reader child. -/
theorem lft_contact (s : Tile.Construction.Orientation.Lft.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.lft s)) u e) :
    e = input (.lft s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Lft.TRVChild u e := by
  rcases Tile.Construction.Orientation.Lft.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.lft s', ht, hi⟩)
  · exact Or.inr (Or.inr hT)

/-- The retained DELAY block's tiles are the full block's tiles. -/
theorem retained_tile (s : Tile.Construction.Orientation.DelayRetained.Src) :
    tileRaw (.delay s) = tileRaw (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)) :=
  (Tile.Construction.Orientation.Delay.ofRetained_tile s).symm

/-- The retained DELAY block's designated inputs are the full block's. -/
theorem retained_input (s : Tile.Construction.Orientation.DelayRetained.Src) :
    input (.delay s) = input (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)) :=
  (Tile.Construction.Orientation.Delay.ofRetained_input s).symm

/-! ### The remaining external child classes of the older constructors

Each of these is a conditional `SumCase` whose only hypothesis is the exact
child-membership statement of one closure-list class; none is a field and none is
dropped. -/

/-- Contact of an ORIGIN source: the input, an ORIGIN source, or the ORIGIN gate child. -/
theorem origin_contact (s : Tile.Construction.Orientation.Origin.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.origin s)) u e) :
    e = input (.origin s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Origin.GateChild u e := by
  rcases Tile.Construction.Orientation.Origin.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hG
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.origin s', ht, hi⟩)
  · exact Or.inr (Or.inr hG)

/-- Contact of an even HEAD: the input `zm`, or the actual even reader LN0 cell of the Q6E
station with its own predecessor. -/
theorem evenHead_contact (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.head (false, turn))) u e) :
    e = input (.head (false, turn)) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
        e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) := by
  rcases Tile.Construction.Head.ContactEven.positive_contact turn u e hu hpos with hz | ⟨ht, hp⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inr ⟨ht, hp.symm⟩)

end Tile.Construction.Orientation.OrientationCertificate

#print axioms Tile.Construction.Orientation.OrientationCertificate.hin
#print axioms Tile.Construction.Orientation.OrientationCertificate.tile_mem
#print axioms Tile.Construction.Orientation.OrientationCertificate.hinOK
#print axioms Tile.Construction.Orientation.OrientationCertificate.station_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.reset_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.return_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.oddHead_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.race_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.stitch_case

#check Tile.Construction.Orientation.OrientationCertificate.evenSeal_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.evenSeal_case

#check Tile.Construction.Orientation.Origin.case
#check Tile.Construction.Origin.Contact.core
#print axioms Tile.Construction.Orientation.Origin.case

#check @Tile.Construction.Orientation.OrientationCertificate.oddSeal_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.oddSeal_case
#check @Tile.Construction.Orientation.OrientationCertificate.probeStation_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.probeStation_case
#check @Tile.Construction.Orientation.OrientationCertificate.probeReset_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.probeReset_case

#check @Tile.Construction.Orientation.OrientationCertificate.of_gateSelect
#print axioms Tile.Construction.Orientation.OrientationCertificate.of_gateSelect
#check @Tile.Construction.Orientation.OrientationCertificate.gate_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.gate_case
#check @Tile.Construction.Orientation.OrientationCertificate.sideGate_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.sideGate_case
#check @Tile.Construction.Orientation.OrientationCertificate.selectHeader_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.selectHeader_case
#check @Tile.Construction.Orientation.OrientationCertificate.selectStation_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.selectStation_case
#check @Tile.Construction.Orientation.OrientationCertificate.selectExtra_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.selectExtra_case
#check @Tile.Construction.Orientation.OrientationCertificate.ret_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.ret_case

#check @Tile.Construction.Orientation.OrientationCertificate.fan_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.fan_contact
#check @Tile.Construction.Orientation.OrientationCertificate.fup_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.fup_case
#check @Tile.Construction.Orientation.OrientationCertificate.keyed_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.keyed_contact
#check @Tile.Construction.Orientation.OrientationCertificate.keyedNonterminal_all_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.keyedNonterminal_all_case
#check @Tile.Construction.Orientation.OrientationCertificate.keyedFup_all_terminal_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.keyedFup_all_terminal_case
#check @Tile.Construction.Orientation.OrientationCertificate.keyedOddLaunch_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.keyedOddLaunch_case

#check @Tile.Construction.Orientation.Tdn.case
#check @Tile.Construction.Orientation.Tdm.case
#check @Tile.Construction.Orientation.Delay.case
#check @Tile.Construction.Orientation.Lft.case
#check @Tile.Construction.Orientation.Tdn.hinOK
#check @Tile.Construction.Orientation.Tdm.hinOK
#check @Tile.Construction.Orientation.Delay.hinOK
#check @Tile.Construction.Orientation.Lft.hinOK

#check @Tile.Construction.Orientation.OrientationCertificate.first_entry
#print axioms Tile.Construction.Orientation.OrientationCertificate.first_entry
#check @Tile.Construction.Orientation.OrientationCertificate.tdnChild_src
#print axioms Tile.Construction.Orientation.OrientationCertificate.tdnChild_src
#check @Tile.Construction.Orientation.OrientationCertificate.tdn_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.tdn_case
#check @Tile.Construction.Orientation.OrientationCertificate.tdm_case
#print axioms Tile.Construction.Orientation.OrientationCertificate.tdm_case
#check @Tile.Construction.Orientation.OrientationCertificate.delayFull_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.delayFull_contact
#check @Tile.Construction.Orientation.OrientationCertificate.lft_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.lft_contact
#check @Tile.Construction.Orientation.OrientationCertificate.retained_tile
#check @Tile.Construction.Orientation.OrientationCertificate.retained_input
#check @Tile.Construction.Orientation.OrientationCertificate.origin_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.origin_contact
#check @Tile.Construction.Orientation.OrientationCertificate.evenHead_contact
#print axioms Tile.Construction.Orientation.OrientationCertificate.evenHead_contact
#check @Tile.Construction.Head.EvenHeadInstalled.receiver
#check @Tile.Construction.Head.EvenHeadInstalled.receiverPred
#check @Tile.Construction.Head.ContactEven.positive_contact

-- Lean 4.33's optional theorem-suggestion exporter exceeds its recursion limit on this
-- concrete sum. Omit only this namespace from that index; all proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "OrientationCertificate"
