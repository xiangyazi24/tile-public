/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.GateFaces
import Tile.Construction.Orientation.Oddsel
import Tile.Construction.Orientation.Trv
import Tile.Construction.Orientation.DepositBlock
import Tile.Construction.Orientation.OriginGate
import Tile.Construction.Orientation.FanBf
import Tile.Construction.Orientation.Prefixe

/-!
# The orientation closure: the certificate sum extended by the committed blocks

`Src` wraps the committed certificate sum (`.base`) and adds the committed row-14
odd SELECT block, the row-21 TRAVEL block, the inserted N deposit block, the
ORIGIN gate and the row-25 even Q6 block. The child discharges include DELAY's
N and TRAVEL children, LIFT/COPY's TRAVEL reader, the contextual FAN BF children,
and the children of the added blocks.

The even HEAD reader LN0 child is discharged by `headLN0Open`, using the
committed Q6E reader occurrence. Q6E's direct external children are existing
even-splice sources and are embedded through `.base`.

The only inputs of `existsCertificate_of_open` are the two exact classes:
* `LaunchOpen`: the keyed head-50 launch children, stated in the actual contact
  context (a positive non-input contact of a keyed source);
* `GateChildOpen`: the ORIGIN gate's odd H.sel LU child is an odd SELECT source on `zm`.

The downstream `Tile.Construction.Orientation.Certificate` module supplies the committed proofs
of both classes and exports the unconditional headline orientation theorem.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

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

/-- The extended cone sources. -/
inductive Src where
  | base (s : Tile.Construction.Orientation.OrientationCertificate.Src)
  | oddsel (s : Tile.Construction.Orientation.Oddsel.Src)
  | trv (s : Tile.Construction.Orientation.Trv.Src)
  | deposit (s : Tile.Construction.Orientation.DepositBlock.Src)
  | originGate (j : Fin 4)
  | q6e (s : Tile.Construction.Orientation.Prefixe.Src)

noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .base s => Tile.Construction.Orientation.OrientationCertificate.tileRaw s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.tileRaw s
  | .trv s => Tile.Construction.Orientation.Trv.tileRaw s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.tileRaw s
  | .originGate j => Tile.Construction.Orientation.OriginGate.tile j
  | .q6e s => Tile.Construction.Orientation.Prefixe.tileRaw s

noncomputable def input : Src → Direction 3
  | .base s => Tile.Construction.Orientation.OrientationCertificate.input s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.input s
  | .trv s => Tile.Construction.Orientation.Trv.input s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.input s
  | .originGate j => Tile.Construction.Orientation.OriginGate.input j
  | .q6e s => Tile.Construction.Orientation.Prefixe.input s

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hin s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hin s
  | .trv s => Tile.Construction.Orientation.Trv.hin s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hin s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hin j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hin s

theorem originGate_mem (j : Fin 4) : Tile.Construction.Orientation.OriginGate.tile j ∈
    nonblankStock :=
  (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff _).mpr
    ⟨Tile.Construction.Orientation.OriginGate.member_star j,
      Tile.Construction.Orientation.Projection.nonblank_of_face _
          (Tile.Construction.Orientation.OriginGate.input j) _
        (Tile.Construction.Orientation.OriginGate.input_face j)⟩

theorem tile_mem : ∀ s : Src, tileRaw s ∈ nonblankStock
  | .base s => Tile.Construction.Orientation.OrientationCertificate.tile_mem s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.tile_mem s
  | .trv s => Tile.Construction.Orientation.Trv.tile_mem s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.tile_mem s
  | .originGate j => originGate_mem j
  | .q6e s => Tile.Construction.Orientation.Prefixe.tile_mem s

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hinOK s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hinOK s
  | .trv s => Tile.Construction.Orientation.Trv.hinOK s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hinOK s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hinOK j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hinOK s

noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := by rw [tile]

theorem hhead (parity : Bool) (turn : Fin 4) :
    ∃ s : Src, (tile s).val = ordinaryHead parity turn ∧ input s = zm :=
  ⟨.base (.head (parity, turn)), rfl, rfl⟩

theorem zmClosed : Tile.Construction.Orientation.Cone.ZmClosed tile :=
  Tile.Construction.Orientation.Head.zmClosed tile (fun turn => ⟨.base (.head (true, turn)), rfl⟩)

/-- The `ConeLaw` clause of one extended source. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-! ## Exact closure classes -/

/-- Keyed head-50 launch children in their actual contact context. -/
def LaunchOpen : Prop :=
  ∀ (s : Tile.Construction.Orientation.Keyed.Src) (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (Tile.Construction.Orientation.Keyed.tileRaw s) u e →
    e ≠ Tile.Construction.Orientation.Keyed.input s →
    Tile.Construction.Orientation.KeyedChildren.LaunchChild u e →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- The ORIGIN gate's odd H.sel LU child is an odd SELECT source with input `zm`. -/
def GateChildOpen : Prop :=
  ∀ side : Fin 4, ∃ s : Tile.Construction.Orientation.Oddsel.Src,
    Tile.Construction.Orientation.Oddsel.tileRaw s = Tile.Construction.Orientation.OriginGate.child
        side ∧
      Tile.Construction.Orientation.Oddsel.input s = zm

/-- The even HEAD reader LN0 cell is a source with its predecessor as input. -/
def HeadLN0Open : Prop :=
  ∀ turn : Fin 4, ∃ s : Src, tileRaw s = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
    Tile.Construction.Head.EvenHeadInstalled.receiverPred turn = input s

/-- The even HEAD reader LN0 child is an original source of the Q6E block. -/
theorem headLN0Open : HeadLN0Open := by
  intro turn
  obtain ⟨s, ht, hi⟩ := Tile.Construction.Orientation.Prefixe.ln0_src turn
    (Tile.Construction.Head.EvenHeadInstalled.receiver turn)
    (Tile.Construction.Head.EvenHeadInstalled.receiverPred turn).opposite
    ⟨rfl, Direction.opposite_opposite _⟩
  refine ⟨.q6e s, ht, ?_⟩
  change Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
    Tile.Construction.Orientation.Prefixe.input s
  exact (Direction.opposite_opposite
    (Tile.Construction.Head.EvenHeadInstalled.receiverPred turn)).symm.trans hi

/-! ## Lifting closed clauses of the committed sum -/

theorem lift {s : Tile.Construction.Orientation.OrientationCertificate.Src}
    (h : Tile.Construction.Orientation.OrientationCertificate.SumCase s) : SumCase (.base s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩

/-! ## Child discharges -/

/-- DELAY's initial TRAVEL station entry is a TRAVEL station source. -/
theorem delayTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock) (h : Tile.Construction.Orientation.Delay.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨j, mu, p, b, en, hen, ht, hd⟩ := h
  have hmem : Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Travel.TrvStationOrient.strTile p
      (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) b en) ∈
      starInventory.stock := by
    rw [ht]
    exact hu
  exact ⟨.trv (.station j p _ b en ⟨hen⟩ ⟨hmem⟩), ht, hd⟩

/-- LIFT/COPY's first TRAVEL reader is the full DELAY block's TRAVEL LU source. -/
theorem lftTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Lft.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨f, p, mu, ht, hd⟩ := h
  cases mu
  · exact ⟨.base (.delayFull (.travelLU f .D p)), ht, hd⟩
  · exact ⟨.base (.delayFull (.travelLU f .T p)), ht, hd⟩

/-- DELAY's first repaired N tile is an N deposit source. -/
theorem nChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Delay.NChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := Tile.Construction.Orientation.DepositBlock.nChild_src u e h
  exact ⟨.deposit s, ht, hi⟩

/-- Every Q6E external child is already an even-splice source in the base sum. -/
theorem externalChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Prefixe.ExternalChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := h
  exact ⟨.base (.even s), ht, hi⟩

/-! ## The newly closed constructors -/

theorem delayFull_case (s : Tile.Construction.Orientation.Delay.Src) :
    SumCase (.base (.delayFull s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.delayFull_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (nChild_src u e hN)
  · exact Or.inr (delayTrvChild_src u e hu hT)

theorem retained_case (s : Tile.Construction.Orientation.DelayRetained.Src) :
    SumCase (.base (.delay s)) := by
  intro u e hu hpos
  have hpos' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (tileRaw (.base (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s)))) u e := by
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.OrientationCertificate.tileRaw
        (.delayFull (Tile.Construction.Orientation.Delay.ofRetained s))) u e
    rw [← Tile.Construction.Orientation.OrientationCertificate.retained_tile s]
    exact hpos
  rcases delayFull_case (Tile.Construction.Orientation.Delay.ofRetained s) u e hu hpos' with hd | h
  · refine Or.inl ?_
    change e = Tile.Construction.Orientation.OrientationCertificate.input (.delay s)
    rw [Tile.Construction.Orientation.OrientationCertificate.retained_input s]
    exact hd
  · exact Or.inr h

theorem lft_case (s : Tile.Construction.Orientation.Lft.Src) : SumCase (.base (.lft s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.lft_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (lftTrvChild_src u e hT)

theorem fan_case (s : Tile.Construction.Orientation.Fan.Src) : SumCase (.base (.fan s)) := by
  intro u e hu hpos
  by_cases he : e = Tile.Construction.Orientation.OrientationCertificate.input (.fan s)
  · exact Or.inl he
  rcases Tile.Construction.Orientation.OrientationCertificate.fan_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hB
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · rcases Tile.Construction.Orientation.FanBf.bfChild_source_ctx s u e hu hpos he hB with
      ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
    · exact Or.inr ⟨.base (.gateSelect s'), ht, hi⟩
    · exact Or.inr ⟨.oddsel s', ht, hi⟩

theorem oddsel_case (s : Tile.Construction.Orientation.Oddsel.Src) : SumCase (.oddsel s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Oddsel.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨c, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.oddsel s', ht, hi⟩
  · exact Or.inr ⟨.base (.keyed c), ht, hi⟩

theorem trv_case (s : Tile.Construction.Orientation.Trv.Src) : SumCase (.trv s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Trv.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hD | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.trv s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := Tile.Construction.Orientation.Delay.delayChild_src u e hD
    exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdm s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdn s'), ht, hi⟩

theorem deposit_case (s : Tile.Construction.Orientation.DepositBlock.Src) :
    SumCase (.deposit s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.DepositBlock.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.deposit s', ht, hi⟩
  · exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩

/-- The full Q6E contact law closes inside the extended source sum. -/
theorem sumCase_q6e (s : Tile.Construction.Orientation.Prefixe.Src) : SumCase (.q6e s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Prefixe.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hE
  · exact Or.inl h
  · exact Or.inr ⟨.q6e s', ht, hi⟩
  · exact Or.inr (externalChild_src u e hE)

/-! ## The remaining base and ORIGIN gate clauses -/

theorem originGate_case (hG : GateChildOpen) (j : Fin 4) : SumCase (.originGate j) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OriginGate.positive_contact j u e hu hpos with h | ⟨ht, hd⟩
  · exact Or.inl h
  · obtain ⟨s, hs, hi⟩ := hG (Tile.Construction.Seed.MacroSeedLane.sideIdx j)
    exact Or.inr ⟨.oddsel s, hs.trans ht.symm, hd.trans hi.symm⟩

theorem origin_case (s : Tile.Construction.Orientation.Origin.Src) :
    SumCase (.base (.origin s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.origin_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨j, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr ⟨.originGate j, ht.symm, hi⟩

theorem keyed_case (hL : LaunchOpen) (s : Tile.Construction.Orientation.Keyed.Src) :
    SumCase (.base (.keyed s)) := by
  intro u e hu hpos
  by_cases he : e = Tile.Construction.Orientation.OrientationCertificate.input (.keyed s)
  · exact Or.inl he
  rcases Tile.Construction.Orientation.OrientationCertificate.keyed_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hLc
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (hL s u e hu hpos he hLc)

/-- The even-keyed carrier inside `.gateSelect` is the corresponding parity-false keyed source. -/
theorem gateSelectKeyed_case (hL : LaunchOpen) (k : Fin 4)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    SumCase (.base (.gateSelect (.keyed k key r))) := by
  intro u e hu hpos
  exact keyed_case hL (.keyed k ⟨false, key, r⟩) u e hu hpos

theorem evenHead_case (turn : Fin 4) :
    SumCase (.base (.head (false, turn))) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.evenHead_contact turn u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨ht, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · obtain ⟨s, hs, hi⟩ := headLN0Open turn
    exact Or.inr ⟨s, hs.trans ht.symm, hp.trans hi⟩

/-! ## Every extended source -/

theorem gateSelect_case (hL : LaunchOpen) :
    ∀ s : Tile.Construction.Orientation.GateSelect.Src, SumCase (.base (.gateSelect s))
  | .gate (.gate turn) => lift (Tile.Construction.Orientation.OrientationCertificate.gate_case turn)
  | .gate (.side side outer) =>
      lift (Tile.Construction.Orientation.OrientationCertificate.sideGate_case side outer)
  | .header turn => lift (Tile.Construction.Orientation.OrientationCertificate.selectHeader_case
      turn)
  | .station k o => lift (Tile.Construction.Orientation.OrientationCertificate.selectStation_case k
      o)
  | .extra k key => lift (Tile.Construction.Orientation.OrientationCertificate.selectExtra_case k
      key)
  | .keyed k key r => gateSelectKeyed_case hL k key r

theorem odd_case : ∀ s : Tile.Construction.Orientation.OddCore.Src, SumCase (.base (.odd s))
  | .station turn s b k hk =>
      lift (Tile.Construction.Orientation.OrientationCertificate.station_case turn s b k hk)
  | .reset turn r => lift (Tile.Construction.Orientation.OrientationCertificate.reset_case turn r)
  | .ret turn r => lift (Tile.Construction.Orientation.OrientationCertificate.return_case turn r)
  | .«seal» turn r => lift (Tile.Construction.Orientation.OrientationCertificate.oddSeal_case turn
      r)

theorem raceRet_case : ∀ s : Tile.Construction.Orientation.RaceRet.Src, SumCase (.base (.raceRet s))
  | .race j s r hr hmem => lift (Tile.Construction.Orientation.OrientationCertificate.race_case j s
      r hr hmem)
  | .ret j s i p hp hmem => lift (Tile.Construction.Orientation.OrientationCertificate.ret_case j s
      i p hp hmem)

theorem even_case : ∀ s : Tile.Construction.Orientation.EvenSplice.Src, SumCase (.base (.even s))
  | .stitch turn r => lift (Tile.Construction.Orientation.OrientationCertificate.stitch_case turn r)
  | .eseal turn r => lift (Tile.Construction.Orientation.OrientationCertificate.evenSeal_case turn
      r)

theorem probe_case : ∀ s : Tile.Construction.Orientation.Probe.Src, SumCase (.base (.probe s))
  | .station j a ha => lift (Tile.Construction.Orientation.OrientationCertificate.probeStation_case
      j a ha)
  | .reset j r hk hg => lift (Tile.Construction.Orientation.OrientationCertificate.probeReset_case j
      r hk hg)

theorem head_case : ∀ s : Tile.Construction.Orientation.Head.Src, SumCase (.base (.head s))
  | (true, turn) => lift (Tile.Construction.Orientation.OrientationCertificate.oddHead_case turn)
  | (false, turn) => evenHead_case turn

theorem base_case (hL : LaunchOpen) :
    ∀ s : Tile.Construction.Orientation.OrientationCertificate.Src, SumCase (.base s)
  | .odd s => odd_case s
  | .raceRet s => raceRet_case s
  | .fup s => lift (Tile.Construction.Orientation.OrientationCertificate.fup_case s)
  | .head s => head_case s
  | .even s => even_case s
  | .delay s => retained_case s
  | .origin s => origin_case s
  | .probe s => probe_case s
  | .gateSelect s => gateSelect_case hL s
  | .fan s => fan_case s
  | .keyed s => keyed_case hL s
  | .tdn s => lift (Tile.Construction.Orientation.OrientationCertificate.tdn_case s)
  | .tdm s => lift (Tile.Construction.Orientation.OrientationCertificate.tdm_case s)
  | .delayFull s => delayFull_case s
  | .lft s => lft_case s

theorem sumCase_of_open (hL : LaunchOpen) (hG : GateChildOpen) :
    ∀ s : Src, SumCase s
  | .base s => base_case hL s
  | .oddsel s => oddsel_case s
  | .trv s => trv_case s
  | .deposit s => deposit_case s
  | .originGate j => originGate_case hG j
  | .q6e s => sumCase_q6e s

/-! ## The headline orientation proposition -/

theorem coneLaw_of_sumCase (hlaw : ∀ s : Src, SumCase s) :
    Tile.Construction.Orientation.Cone.ConeLaw tile input := by
  intro s u e hu hpos
  rw [tile_val] at hpos
  rcases hlaw s u e hu hpos with h | ⟨s', h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨s', by rw [tile_val]; exact h1, h2⟩

theorem existsCertificate_of_sumCase (hlaw : ∀ s : Src, SumCase s) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  ⟨Tile.Construction.Orientation.Cone.certificate tile input,
    Tile.Construction.Orientation.Cone.valid tile input (coneLaw_of_sumCase hlaw) zmClosed
      (fun s => hin s) (fun s => hinOK s) hhead Tile.Construction.Orientation.GateFaces.gateFaces⟩

theorem existsCertificate_of_open (hL : LaunchOpen) (hG : GateChildOpen) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  existsCertificate_of_sumCase (sumCase_of_open hL hG)

end Tile.Construction.Orientation.Closure

#check @Tile.Construction.Orientation.Closure.existsCertificate_of_open
#print axioms Tile.Construction.Orientation.Closure.hin
#print axioms Tile.Construction.Orientation.Closure.originGate_mem
#print axioms Tile.Construction.Orientation.Closure.tile_mem
#print axioms Tile.Construction.Orientation.Closure.hinOK
#print axioms Tile.Construction.Orientation.Closure.tile_val
#print axioms Tile.Construction.Orientation.Closure.hhead
#print axioms Tile.Construction.Orientation.Closure.zmClosed
#print axioms Tile.Construction.Orientation.Closure.headLN0Open
#print axioms Tile.Construction.Orientation.Closure.lift
#print axioms Tile.Construction.Orientation.Closure.delayTrvChild_src
#print axioms Tile.Construction.Orientation.Closure.lftTrvChild_src
#print axioms Tile.Construction.Orientation.Closure.nChild_src
#print axioms Tile.Construction.Orientation.Closure.externalChild_src
#print axioms Tile.Construction.Orientation.Closure.delayFull_case
#print axioms Tile.Construction.Orientation.Closure.retained_case
#print axioms Tile.Construction.Orientation.Closure.lft_case
#print axioms Tile.Construction.Orientation.Closure.fan_case
#print axioms Tile.Construction.Orientation.Closure.oddsel_case
#print axioms Tile.Construction.Orientation.Closure.trv_case
#print axioms Tile.Construction.Orientation.Closure.deposit_case
#print axioms Tile.Construction.Orientation.Closure.sumCase_q6e
#print axioms Tile.Construction.Orientation.Closure.originGate_case
#print axioms Tile.Construction.Orientation.Closure.origin_case
#print axioms Tile.Construction.Orientation.Closure.keyed_case
#print axioms Tile.Construction.Orientation.Closure.gateSelectKeyed_case
#print axioms Tile.Construction.Orientation.Closure.evenHead_case
#print axioms Tile.Construction.Orientation.Closure.gateSelect_case
#print axioms Tile.Construction.Orientation.Closure.odd_case
#print axioms Tile.Construction.Orientation.Closure.raceRet_case
#print axioms Tile.Construction.Orientation.Closure.even_case
#print axioms Tile.Construction.Orientation.Closure.probe_case
#print axioms Tile.Construction.Orientation.Closure.head_case
#print axioms Tile.Construction.Orientation.Closure.base_case
#print axioms Tile.Construction.Orientation.Closure.sumCase_of_open
#print axioms Tile.Construction.Orientation.Closure.coneLaw_of_sumCase
#print axioms Tile.Construction.Orientation.Closure.existsCertificate_of_sumCase
#print axioms Tile.Construction.Orientation.Closure.existsCertificate_of_open
