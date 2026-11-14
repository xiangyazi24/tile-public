/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationGateFaces
import Tile.Section4.Round3.R5StarOrientationOddsel
import Tile.Section4.Round3.R5StarOrientationTrv
import Tile.Section4.Round3.R5StarOrientationDepositBlock
import Tile.Section4.Round3.R5StarOrientationOriginGate
import Tile.Section4.Round3.R5StarOrientationFanBf
import Tile.Section4.Round3.R5StarOrientationQ6e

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

The downstream `R5StarOrientationFinal` module supplies the committed proofs
of both classes and exports the unconditional headline orientation theorem.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationClosure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The extended cone sources. -/
inductive Src where
  | base (s : R5StarOrientationCertificate.Src)
  | oddsel (s : R5StarOrientationOddsel.Src)
  | trv (s : R5StarOrientationTrv.Src)
  | deposit (s : R5StarOrientationDepositBlock.Src)
  | originGate (j : Fin 4)
  | q6e (s : R5StarOrientationQ6e.Src)

noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .base s => R5StarOrientationCertificate.tileRaw s
  | .oddsel s => R5StarOrientationOddsel.tileRaw s
  | .trv s => R5StarOrientationTrv.tileRaw s
  | .deposit s => R5StarOrientationDepositBlock.tileRaw s
  | .originGate j => R5StarOrientationOriginGate.tile j
  | .q6e s => R5StarOrientationQ6e.tileRaw s

noncomputable def input : Src → Direction 3
  | .base s => R5StarOrientationCertificate.input s
  | .oddsel s => R5StarOrientationOddsel.input s
  | .trv s => R5StarOrientationTrv.input s
  | .deposit s => R5StarOrientationDepositBlock.input s
  | .originGate j => R5StarOrientationOriginGate.input j
  | .q6e s => R5StarOrientationQ6e.input s

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .base s => R5StarOrientationCertificate.hin s
  | .oddsel s => R5StarOrientationOddsel.hin s
  | .trv s => R5StarOrientationTrv.hin s
  | .deposit s => R5StarOrientationDepositBlock.hin s
  | .originGate j => R5StarOrientationOriginGate.hin j
  | .q6e s => R5StarOrientationQ6e.hin s

theorem originGate_mem (j : Fin 4) : R5StarOrientationOriginGate.tile j ∈ nonblankStock :=
  (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨R5StarOrientationOriginGate.member_star j,
      R5StarOrientationProjection.nonblank_of_face _ (R5StarOrientationOriginGate.input j) _
        (R5StarOrientationOriginGate.input_face j)⟩

theorem tile_mem : ∀ s : Src, tileRaw s ∈ nonblankStock
  | .base s => R5StarOrientationCertificate.tile_mem s
  | .oddsel s => R5StarOrientationOddsel.tile_mem s
  | .trv s => R5StarOrientationTrv.tile_mem s
  | .deposit s => R5StarOrientationDepositBlock.tile_mem s
  | .originGate j => originGate_mem j
  | .q6e s => R5StarOrientationQ6e.tile_mem s

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .base s => R5StarOrientationCertificate.hinOK s
  | .oddsel s => R5StarOrientationOddsel.hinOK s
  | .trv s => R5StarOrientationTrv.hinOK s
  | .deposit s => R5StarOrientationDepositBlock.hinOK s
  | .originGate j => R5StarOrientationOriginGate.hinOK j
  | .q6e s => R5StarOrientationQ6e.hinOK s

noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

theorem hhead (parity : Bool) (turn : Fin 4) :
    ∃ s : Src, (tile s).val = ordinaryHead parity turn ∧ input s = zm :=
  ⟨.base (.head (parity, turn)), rfl, rfl⟩

theorem zmClosed : R5StarOrientationCone.ZmClosed tile :=
  R5StarOrientationHead.zmClosed tile (fun turn => ⟨.base (.head (true, turn)), rfl⟩)

/-- The `ConeLaw` clause of one extended source. -/
def SumCase (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-! ## Exact closure classes -/

/-- Keyed head-50 launch children in their actual contact context. -/
def LaunchOpen : Prop :=
  ∀ (s : R5StarOrientationKeyed.Src) (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (R5StarOrientationKeyed.tileRaw s) u e →
    e ≠ R5StarOrientationKeyed.input s →
    R5StarOrientationKeyedChildren.LaunchChild u e →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- The ORIGIN gate's odd H.sel LU child is an odd SELECT source with input `zm`. -/
def GateChildOpen : Prop :=
  ∀ side : Fin 4, ∃ s : R5StarOrientationOddsel.Src,
    R5StarOrientationOddsel.tileRaw s = R5StarOrientationOriginGate.child side ∧
      R5StarOrientationOddsel.input s = zm

/-- The even HEAD reader LN0 cell is a source with its predecessor as input. -/
def HeadLN0Open : Prop :=
  ∀ turn : Fin 4, ∃ s : Src, tileRaw s = R5StarEvenHeadInstalled.receiver turn ∧
    R5StarEvenHeadInstalled.receiverPred turn = input s

/-- The even HEAD reader LN0 child is an original source of the Q6E block. -/
theorem headLN0Open : HeadLN0Open := by
  intro turn
  obtain ⟨s, ht, hi⟩ := R5StarOrientationQ6e.ln0_src turn
    (R5StarEvenHeadInstalled.receiver turn)
    (R5StarEvenHeadInstalled.receiverPred turn).opposite
    ⟨rfl, Direction.opposite_opposite _⟩
  refine ⟨.q6e s, ht, ?_⟩
  change R5StarEvenHeadInstalled.receiverPred turn =
    R5StarOrientationQ6e.input s
  exact (Direction.opposite_opposite
    (R5StarEvenHeadInstalled.receiverPred turn)).symm.trans hi

/-! ## Lifting closed clauses of the committed sum -/

theorem lift {s : R5StarOrientationCertificate.Src}
    (h : R5StarOrientationCertificate.SumCase s) : SumCase (.base s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩

/-! ## Child discharges -/

/-- DELAY's initial TRAVEL station entry is a TRAVEL station source. -/
theorem delayTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock) (h : R5StarOrientationDelay.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨j, mu, p, b, en, hen, ht, hd⟩ := h
  have hmem : FrozenFrames.tile j (R5StarTrvStationOrient.strTile p
      (TravelTrvR5Control.initial (DelayDepositTravelBoundary.travelMode mu)) b en) ∈
      starInventory.stock := by
    rw [ht]
    exact hu
  exact ⟨.trv (.station j p _ b en ⟨hen⟩ ⟨hmem⟩), ht, hd⟩

/-- LIFT/COPY's first TRAVEL reader is the full DELAY block's TRAVEL LU source. -/
theorem lftTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : R5StarOrientationLft.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨f, p, mu, ht, hd⟩ := h
  cases mu
  · exact ⟨.base (.delayFull (.travelLU f .D p)), ht, hd⟩
  · exact ⟨.base (.delayFull (.travelLU f .T p)), ht, hd⟩

/-- DELAY's first repaired N tile is an N deposit source. -/
theorem nChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : R5StarOrientationDelay.NChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := R5StarOrientationDepositBlock.nChild_src u e h
  exact ⟨.deposit s, ht, hi⟩

/-- Every Q6E external child is already an even-splice source in the base sum. -/
theorem externalChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : R5StarOrientationQ6e.ExternalChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := h
  exact ⟨.base (.even s), ht, hi⟩

/-! ## The newly closed constructors -/

theorem delayFull_case (s : R5StarOrientationDelay.Src) : SumCase (.base (.delayFull s)) := by
  intro u e hu hpos
  rcases R5StarOrientationCertificate.delayFull_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hN | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (nChild_src u e hN)
  · exact Or.inr (delayTrvChild_src u e hu hT)

theorem retained_case (s : R5StarOrientationDelayRetained.Src) : SumCase (.base (.delay s)) := by
  intro u e hu hpos
  have hpos' : 0 < bondStrength R5Platform.glue.interactionLaw
      (tileRaw (.base (.delayFull (R5StarOrientationDelay.ofRetained s)))) u e := by
    change 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationCertificate.tileRaw
        (.delayFull (R5StarOrientationDelay.ofRetained s))) u e
    rw [← R5StarOrientationCertificate.retained_tile s]
    exact hpos
  rcases delayFull_case (R5StarOrientationDelay.ofRetained s) u e hu hpos' with hd | h
  · refine Or.inl ?_
    change e = R5StarOrientationCertificate.input (.delay s)
    rw [R5StarOrientationCertificate.retained_input s]
    exact hd
  · exact Or.inr h

theorem lft_case (s : R5StarOrientationLft.Src) : SumCase (.base (.lft s)) := by
  intro u e hu hpos
  rcases R5StarOrientationCertificate.lft_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (lftTrvChild_src u e hT)

theorem fan_case (s : R5StarOrientationFan.Src) : SumCase (.base (.fan s)) := by
  intro u e hu hpos
  by_cases he : e = R5StarOrientationCertificate.input (.fan s)
  · exact Or.inl he
  rcases R5StarOrientationCertificate.fan_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hB
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · rcases R5StarOrientationFanBf.bfChild_source_ctx s u e hu hpos he hB with
      ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
    · exact Or.inr ⟨.base (.gateSelect s'), ht, hi⟩
    · exact Or.inr ⟨.oddsel s', ht, hi⟩

theorem oddsel_case (s : R5StarOrientationOddsel.Src) : SumCase (.oddsel s) := by
  intro u e hu hpos
  rcases R5StarOrientationOddsel.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨c, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.oddsel s', ht, hi⟩
  · exact Or.inr ⟨.base (.keyed c), ht, hi⟩

theorem trv_case (s : R5StarOrientationTrv.Src) : SumCase (.trv s) := by
  intro u e hu hpos
  rcases R5StarOrientationTrv.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hD | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.trv s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := R5StarOrientationDelay.delayChild_src u e hD
    exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdm s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdn s'), ht, hi⟩

theorem deposit_case (s : R5StarOrientationDepositBlock.Src) : SumCase (.deposit s) := by
  intro u e hu hpos
  rcases R5StarOrientationDepositBlock.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.deposit s', ht, hi⟩
  · exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩

/-- The full Q6E contact law closes inside the extended source sum. -/
theorem sumCase_q6e (s : R5StarOrientationQ6e.Src) : SumCase (.q6e s) := by
  intro u e hu hpos
  rcases R5StarOrientationQ6e.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hE
  · exact Or.inl h
  · exact Or.inr ⟨.q6e s', ht, hi⟩
  · exact Or.inr (externalChild_src u e hE)

/-! ## The remaining base and ORIGIN gate clauses -/

theorem originGate_case (hG : GateChildOpen) (j : Fin 4) : SumCase (.originGate j) := by
  intro u e hu hpos
  rcases R5StarOrientationOriginGate.positive_contact j u e hu hpos with h | ⟨ht, hd⟩
  · exact Or.inl h
  · obtain ⟨s, hs, hi⟩ := hG (MacroSeedR5Lane.sideIdx j)
    exact Or.inr ⟨.oddsel s, hs.trans ht.symm, hd.trans hi.symm⟩

theorem origin_case (s : R5StarOrientationOrigin.Src) : SumCase (.base (.origin s)) := by
  intro u e hu hpos
  rcases R5StarOrientationCertificate.origin_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨j, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr ⟨.originGate j, ht.symm, hi⟩

theorem keyed_case (hL : LaunchOpen) (s : R5StarOrientationKeyed.Src) :
    SumCase (.base (.keyed s)) := by
  intro u e hu hpos
  by_cases he : e = R5StarOrientationCertificate.input (.keyed s)
  · exact Or.inl he
  rcases R5StarOrientationCertificate.keyed_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hLc
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (hL s u e hu hpos he hLc)

/-- The even-keyed carrier inside `.gateSelect` is the corresponding parity-false keyed source. -/
theorem gateSelectKeyed_case (hL : LaunchOpen) (k : Fin 4)
    (key : FamilySelectKeyedRouteStructural.Key) (r : FamilySelectKeyedRouteStructural.Role) :
    SumCase (.base (.gateSelect (.keyed k key r))) := by
  intro u e hu hpos
  exact keyed_case hL (.keyed k ⟨false, key, r⟩) u e hu hpos

theorem evenHead_case (turn : Fin 4) :
    SumCase (.base (.head (false, turn))) := by
  intro u e hu hpos
  rcases R5StarOrientationCertificate.evenHead_contact turn u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨ht, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · obtain ⟨s, hs, hi⟩ := headLN0Open turn
    exact Or.inr ⟨s, hs.trans ht.symm, hp.trans hi⟩

/-! ## Every extended source -/

theorem gateSelect_case (hL : LaunchOpen) :
    ∀ s : R5StarOrientationGateSelect.Src, SumCase (.base (.gateSelect s))
  | .gate (.gate turn) => lift (R5StarOrientationCertificate.gate_case turn)
  | .gate (.side side outer) => lift (R5StarOrientationCertificate.sideGate_case side outer)
  | .header turn => lift (R5StarOrientationCertificate.selectHeader_case turn)
  | .station k o => lift (R5StarOrientationCertificate.selectStation_case k o)
  | .extra k key => lift (R5StarOrientationCertificate.selectExtra_case k key)
  | .keyed k key r => gateSelectKeyed_case hL k key r

theorem odd_case : ∀ s : R5StarOrientationOddCore.Src, SumCase (.base (.odd s))
  | .station turn s b k hk => lift (R5StarOrientationCertificate.station_case turn s b k hk)
  | .reset turn r => lift (R5StarOrientationCertificate.reset_case turn r)
  | .ret turn r => lift (R5StarOrientationCertificate.return_case turn r)
  | .«seal» turn r => lift (R5StarOrientationCertificate.oddSeal_case turn r)

theorem raceRet_case : ∀ s : R5StarOrientationRaceRet.Src, SumCase (.base (.raceRet s))
  | .race j s r hr hmem => lift (R5StarOrientationCertificate.race_case j s r hr hmem)
  | .ret j s i p hp hmem => lift (R5StarOrientationCertificate.ret_case j s i p hp hmem)

theorem even_case : ∀ s : R5StarOrientationEvenSplice.Src, SumCase (.base (.even s))
  | .stitch turn r => lift (R5StarOrientationCertificate.stitch_case turn r)
  | .eseal turn r => lift (R5StarOrientationCertificate.evenSeal_case turn r)

theorem probe_case : ∀ s : R5StarOrientationProbe.Src, SumCase (.base (.probe s))
  | .station j a ha => lift (R5StarOrientationCertificate.probeStation_case j a ha)
  | .reset j r hk hg => lift (R5StarOrientationCertificate.probeReset_case j r hk hg)

theorem head_case : ∀ s : R5StarOrientationHead.Src, SumCase (.base (.head s))
  | (true, turn) => lift (R5StarOrientationCertificate.oddHead_case turn)
  | (false, turn) => evenHead_case turn

theorem base_case (hL : LaunchOpen) :
    ∀ s : R5StarOrientationCertificate.Src, SumCase (.base s)
  | .odd s => odd_case s
  | .raceRet s => raceRet_case s
  | .fup s => lift (R5StarOrientationCertificate.fup_case s)
  | .head s => head_case s
  | .even s => even_case s
  | .delay s => retained_case s
  | .origin s => origin_case s
  | .probe s => probe_case s
  | .gateSelect s => gateSelect_case hL s
  | .fan s => fan_case s
  | .keyed s => keyed_case hL s
  | .tdn s => lift (R5StarOrientationCertificate.tdn_case s)
  | .tdm s => lift (R5StarOrientationCertificate.tdm_case s)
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
    R5StarOrientationCone.ConeLaw tile input := by
  intro s u e hu hpos
  rw [tile_val] at hpos
  rcases hlaw s u e hu hpos with h | ⟨s', h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨s', by rw [tile_val]; exact h1, h2⟩

theorem existsCertificate_of_sumCase (hlaw : ∀ s : Src, SumCase s) :
    R5StarOutgoingSource.PaperStatic.ExistsCertificate :=
  ⟨R5StarOrientationCone.certificate tile input,
    R5StarOrientationCone.valid tile input (coneLaw_of_sumCase hlaw) zmClosed
      (fun s => hin s) (fun s => hinOK s) hhead R5StarOrientationGateFaces.gateFaces⟩

theorem existsCertificate_of_open (hL : LaunchOpen) (hG : GateChildOpen) :
    R5StarOutgoingSource.PaperStatic.ExistsCertificate :=
  existsCertificate_of_sumCase (sumCase_of_open hL hG)

end Tile.Section4.Round3.R5StarOrientationClosure

#check @Tile.Section4.Round3.R5StarOrientationClosure.existsCertificate_of_open
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.hin
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.originGate_mem
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.tile_val
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.hhead
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.zmClosed
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.headLN0Open
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.lift
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.delayTrvChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.lftTrvChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.nChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.externalChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.delayFull_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.retained_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.lft_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.fan_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.oddsel_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.trv_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.deposit_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.sumCase_q6e
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.originGate_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.origin_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.keyed_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.gateSelectKeyed_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.evenHead_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.gateSelect_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.odd_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.raceRet_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.even_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.probe_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.head_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.base_case
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.sumCase_of_open
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.coneLaw_of_sumCase
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.existsCertificate_of_sumCase
#print axioms Tile.Section4.Round3.R5StarOrientationClosure.existsCertificate_of_open
