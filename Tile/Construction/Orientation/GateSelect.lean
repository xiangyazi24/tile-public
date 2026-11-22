/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.GateContacts
import Tile.Construction.Orientation.SelectExtras
import Tile.Construction.Orientation.SelectHeadBoundary
import Tile.Construction.Orientation.SelectKeyedClassifier
import Tile.Construction.Orientation.SelectKeyedOrientation
import Tile.Construction.Orientation.SelectKeyedContact
import Tile.Construction.Return.KeyedFibre
import Tile.Construction.Orientation.SelectKeyedRoles
import Tile.Construction.Orientation.Fup
import Tile.Construction.Passes.Cbp.FupLaunch

/-! Source-backed gate and even SELECT cone block from the source analysis.
All original occurrences and full physical tiles are retained. Gate, side
 gate, header, station, extra and nonterminal keyed cases close here. Only
 the FUP terminal keyed head has a supplied external block child; terminal
 ALIGN/PACE/BTERM contacts remain explicit LaunchQuery alternatives. -/
set_option autoImplicit false

namespace Tile.Construction.Orientation.GateSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Select.Select (Slot Label)
open Tile.Construction.Labels.SelExhaustion (tab σk σk_opp σk_symm)
open Tile.Construction.Family.SelectKeyedRoute
  (Index Role Port Key sourceFaces incoming outgoing serial_elim xp xm yp ym zp zm)
open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence Occurrence)
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)
open Tile.Construction.Return.KeyedFibre (keyedLabel)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-! A. The actual header child occurrence: rowOf, index 1, original LN slot. -/

def nextOccurrence (k : Fin 4) : EvenOccurrence k where
  row := (tab k).base.data.rowOf (tab k).selS false false
  row_mem := (tab k).base.wf.rowOf_mem
    (tab k).selS (tab k).selS.isLt false false
  index := 1
  slot := (pos 0 1 1, Tile.Construction.Orientation.SelectHeader.lnKind,
    Tile.Construction.Select.Select.Mode.plain)
  slot_at := by
    change ((tab k).base.data.slots false
      ((tab k).base.data.pick (tab k).selS false false).1)[1]? = _
    obtain ⟨rest, hs⟩ := Tile.Construction.Orientation.SelectHeader.slots_prefix k
      ((tab k).base.data.pick (tab k).selS false false).1
    rw [hs]
    rfl

theorem nextOccurrence_tile (k : Fin 4) :
    (nextOccurrence k).tile = Tile.Construction.Orientation.SelectHeader.nextTile k := rfl

theorem nextOccurrence_pred (k : Fin 4) :
    (nextOccurrence k).pred = Tile.Construction.Orientation.SelectHeader.nextPred k := by
  let first : Slot :=
    (pos (-1) 1 1, (tab k).base.data.luKind, Tile.Construction.Select.Select.Mode.plain)
  have hfirst : ((tab k).base.data.slots
      (nextOccurrence k).row.b (nextOccurrence k).row.bp)[0]? = some first := by
    change ((tab k).base.data.slots false
      ((tab k).base.data.pick (tab k).selS false false).1)[0]? = some first
    obtain ⟨rest, hs⟩ := Tile.Construction.Orientation.SelectHeader.slots_prefix k
      ((tab k).base.data.pick (tab k).selS false false).1
    rw [hs]
    rfl
  have hp := (nextOccurrence k).sourcePred_succ 0 first rfl hfirst
  have hd : Tile.Construction.Select.Select.routeDirection (pos (-1) 1 1) (pos 0 1 1) = xp :=
    Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      (pos (-1) 1 1) (pos 0 1 1) xp
      (Tile.Construction.Orientation.SelectHeader.source_first_step k).position
  change σk k (nextOccurrence k).sourcePred = (σk k xp).opposite
  rw [hp]
  change σk k (Tile.Construction.Select.Select.routeDirection
      (pos (-1) 1 1) (pos 0 1 1)).opposite = (σk k xp).opposite
  rw [hd, σk_opp]

/-! B. Exact EXTRAhead receiver; no new classification of odd stock. -/

private theorem sigma_inv (k : Fin 4) (d : Direction 3) :
    (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d) = d := by
  change (Tile.Construction.Return.KeyedFibre.σ k).symm
      ((Tile.Construction.Return.KeyedFibre.σ k) d) = d
  exact Equiv.symm_apply_apply _ _

theorem extra_receiver (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hm : u (Tile.Construction.Orientation.SelectExtras.output k).opposite =
      some (Tile.Construction.Orientation.SelectExtras.outputLabel k key)) :
    u = renderKeyed k ⟨false, key, .tailRest 0⟩ := by
  have hf : u (σk k zm) = some (keyedLabel k false key (.tailEdge 0)) := by
    have houtput : (Tile.Construction.Orientation.SelectExtras.output k).opposite = σk k zm := by
      rw [Tile.Construction.Orientation.SelectExtras.output, σk_opp]
      rfl
    rw [houtput,Tile.Construction.Orientation.SelectHeadBoundary.output_label] at hm
    exact hm
  have h := Tile.Construction.Return.KeyedFibre.star_fibre k false key (.tailEdge 0)
    (by intro h; cases h) u hu (σk k zm) hf
  simp only [Tile.Construction.Return.KeyedFibre.Concl, sigma_inv] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨_, hbad⟩
  · have he : r = .tailRest 0 :=
      Tile.Construction.Orientation.SelectKeyedTail.tail_zero_role r hr
    subst r
    exact ht
  · cases hbad

theorem tail_zero_pred (k : Fin 4) (key : Key) :
    Tile.Construction.Orientation.SelectKeyedRoles.pred k ⟨false, key, .tailRest 0⟩ =
      (Tile.Construction.Orientation.SelectExtras.output k).opposite := by
  change σk k zm = (σk k zp).opposite
  exact (σk_opp k zp).symm

/-! C. Any actual nonlaunch keyed output: exact key/parity/role/tile/input. -/

private theorem inputPort_of_recv (p : Port) (r : Role)
    (h : Tile.Construction.Passes.Out.BtermLiftJ.recvR p = .role r) : inputPort r = p :=
  Tile.Construction.Orientation.SelectKeyedOrientation.inputPort_of_recvR p r h

private theorem source_outgoing (r : Role) (d : Direction 3) (p : Port)
    (hf : sourceFaces r d = some p)
    (hne : d ≠ Tile.Construction.Passes.Out.BtermLiftJ.inDir (inputPort r)) :
    d = (Tile.Construction.Passes.Out.BtermLiftJ.inDir p).opposite :=
  Tile.Construction.Orientation.SelectKeyedOrientation.source_outgoing r d p hf hne

theorem keyed_nonlaunch_receiver
    (k : Fin 4) (idx : Index) (d : Direction 3) (p : Port)
    (hf : sourceFaces idx.role d = some p)
    (hne : d ≠ Tile.Construction.Passes.Out.BtermLiftJ.inDir (inputPort idx.role))
    (hp : p ≠ .launch)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hm : u (σk k d).opposite = some (keyedLabel k idx.parity idx.key p)) :
    ∃ r : Role, Tile.Construction.Passes.Out.BtermLiftJ.recvR p = .role r ∧
      u = renderKeyed k ⟨idx.parity, idx.key, r⟩ ∧
      (σk k d).opposite =
        Tile.Construction.Orientation.SelectKeyedRoles.pred k ⟨idx.parity, idx.key, r⟩ := by
  have hd := source_outgoing idx.role d p hf hne
  have hdopp : d.opposite = Tile.Construction.Passes.Out.BtermLiftJ.inDir p := by
    rw [hd, Direction.opposite_opposite]
  have hinv : (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d).opposite = d.opposite := by
    rw [σk_opp]
    exact sigma_inv k d.opposite
  have h := Tile.Construction.Return.KeyedFibre.star_fibre k idx.parity idx.key p hp
    u hu (σk k d).opposite hm
  simp only [Tile.Construction.Return.KeyedFibre.Concl, hinv] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨hp0, hdz⟩
  · rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) d.opposite p hr with
      ⟨hrole, _⟩ | hout
    · have hi := inputPort_of_recv p r hrole.symm
      refine ⟨r, hrole.symm, ht, ?_⟩
      change (σk k d).opposite = σk k (Tile.Construction.Passes.Out.BtermLiftJ.inDir (inputPort r))
      rw [σk_opp, hi, hdopp]
    · exact False.elim
        (Direction.opposite_ne_self (Tile.Construction.Passes.Out.BtermLiftJ.inDir p)
          (hout.symm.trans hdopp))
  · exact False.elim
      (Tile.Construction.Orientation.SelectKeyedContact.outgoing_ne_tail_zero idx.role d p hf hne
          hp0)

/-! D. Carrier base: every actual even occurrence is a nonblank U* tile. -/

private theorem even_label_BF (k : Fin 4) (t : Tile.Construction.Select.Select.PTile)
    (ht : t ∈ (tab k).base.data.stock) (d : Direction 3) (l : Label)
    (hl : t d = some l) : Tile.Construction.Labels.SelExhaustion.DigitBF k
        (Tile.Construction.Select.Fibres.rlab k l) := by
  have hs : Tile.Construction.Select.Fibres.StockLabel k l := by
    refine ⟨t, ?_, d, hl⟩
    rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
    exact ht
  change Tile.Construction.Labels.SelExhaustion.DigitBF k
    (Tile.Construction.Family.SelectSpelling.spell k (false, l) ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k))
  exact (Tile.Construction.Select.StaticProved.h0 k l hs).append _

theorem occurrence_member_star {k : Fin 4} (o : EvenOccurrence k) :
    o.tile ∈ starInventory.stock := by
  obtain ⟨l, hl⟩ := Tile.Construction.Orientation.SelectInput.source_input_exists o
  have hf : o.tile o.pred = some (Tile.Construction.Select.Fibres.rlab k l) :=
      o.input_of_source l hl
  have hbf := even_label_BF k o.sourceTile o.source_mem o.sourcePred l hl
  have hU0 : o.tile ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, o.owning⟩
  have hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 o.tile := by
    intro hdel
    obtain ⟨j, parity, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [he] at hf
    have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+:
        (Tile.Construction.Select.Fibres.rlab k l).toList := by
      change Tile.Construction.Labels.SelExhaustion.BFNs (Tile.Construction.Select.Fibres.rlab k l)
      exact hbf.BFNs
    exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j parity _ _ hf hb
  have hU5 : o.tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
    (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
        (Or.inl ⟨hU0, hkeep⟩)
  exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ hU5
    (Tile.Construction.Orientation.SelectHeader.cbp_not_E k o.tile o.owning)

private theorem not_portFace_of_input {t : PhysicalTile 3 String}
    {d : Direction 3} {l : String} (hl : t d = some l)
    (hn : ¬ Tile.Construction.Seed.RootedNative.portP l) :
    ¬ Tile.Construction.Orientation.Cone.PortFace t d := by
  rintro ⟨he, l', hl', hp⟩
  rw [← he, hl] at hl'
  have hh : l = l' := Option.some.inj hl'
  rw [← hh] at hp
  exact hn hp

/-- The added block includes all even occurrences, not merely reachable ones.
    Its keyed subcarrier is even, exactly as emitted by these extras. -/
inductive Src where
  | gate (s : Tile.Construction.Orientation.Retention.Source)
  | header (turn : Fin 4)
  | station (k : Fin 4) (o : EvenOccurrence k)
  | extra (k : Fin 4) (key : Key)
  | keyed (k : Fin 4) (key : Key) (r : Role)

def tileRaw : Src → PhysicalTile 3 String
  | .gate s => Tile.Construction.Orientation.Retention.sourcePhysical s
  | .header turn => Tile.Construction.Orientation.GateContacts.header turn
  | .station _ o => o.tile
  | .extra k key => Tile.Construction.Orientation.SelectExtras.tile k key
  | .keyed k key r => renderKeyed k ⟨false, key, r⟩

def input : Src → Direction 3
  | .gate s => Tile.Construction.Orientation.Retention.sourcePred s
  | .header _ => zm
  | .station _ o => o.pred
  | .extra k _ => Tile.Construction.Orientation.SelectExtras.pred k
  | .keyed k key r => Tile.Construction.Orientation.SelectKeyedRoles.pred k ⟨false, key, r⟩

theorem input_exists : ∀ s : Src, ∃ l, tileRaw s (input s) = some l
  | .gate s => Tile.Construction.Orientation.Retention.source_input s
  | .header turn => ⟨_, Tile.Construction.Orientation.GateContacts.header_input turn⟩
  | .station _ o => Tile.Construction.Orientation.SelectInput.input_exists o
  | .extra k key => ⟨_, Tile.Construction.Orientation.SelectExtras.input_face k key⟩
  | .keyed k key r => ⟨_, Tile.Construction.Orientation.SelectKeyedRoles.input_face k
      ⟨false, key, r⟩⟩

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨l, hl⟩ := input_exists s
  rw [hl]
  rfl

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .gate s => Tile.Construction.Orientation.Retention.source_member_star s
  | .header turn => Tile.Construction.Orientation.GateContacts.header_member_star turn
  | .station _ o => occurrence_member_star o
  | .extra k key => Tile.Construction.Orientation.SelectExtras.member_star k key
  | .keyed k key r => Tile.Construction.Orientation.SelectKeyedRoles.member_star k ⟨false, key, r⟩

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := input_exists s
  exact (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff _).mpr
    ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .gate (.gate turn) => by
      rintro ⟨hz, _⟩
      exact Tile.Construction.Orientation.Gates.input_ne_zp turn hz
  | .gate (.side side outer) => by
      rintro ⟨hz, _⟩
      exact Tile.Construction.Frames.FrozenBgateSides.inputDir_ne_zp side outer hz
  | .header turn => by
      rintro ⟨hz, _⟩
      cases hz
  | .station k o => by
      obtain ⟨l, hl⟩ := Tile.Construction.Orientation.SelectInput.source_input_exists o
      exact not_portFace_of_input (o.input_of_source l hl)
        (Tile.Construction.Orientation.SelectSeed.digitBF_not_port
          (even_label_BF k o.sourceTile o.source_mem o.sourcePred l hl))
  | .extra k key => by
      rintro ⟨hz, _⟩
      exact Tile.Construction.Orientation.SelectExtras.pred_ne_zp k hz
  | .keyed k key r =>
      not_portFace_of_input
        (Tile.Construction.Orientation.SelectKeyedRoles.input_face k ⟨false, key, r⟩)
        (Tile.Construction.Orientation.SelectSeed.digitBF_not_port
          (Tile.Construction.Orientation.SelectKeyedRoles.input_digitBF k ⟨false, key, r⟩))

/-- Genuine local closure, with a source child of this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ child : Src, tileRaw child = u ∧ e.opposite = input child

theorem gate_case (turn : Fin 4) : Case (.gate (.gate turn)) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.GateContacts.bgate_positive_contact turn u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header turn, ht.symm, hd⟩

theorem side_case (side outer : Fin 4) : Case (.gate (.side side outer)) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.GateContacts.bgate_side_positive_contact side outer u e hu hp
      with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer),
      ht.symm, hd⟩

theorem header_case (turn : Fin 4) : Case (.header turn) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.SelectHeader.header_positive_contact turn u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · refine Or.inr ⟨.station (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)
      (nextOccurrence (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)), ?_, ?_⟩
    · exact (nextOccurrence_tile _).trans ht.symm
    · exact hd.trans (nextOccurrence_pred _).symm

theorem station_case (k : Fin 4) (o : EvenOccurrence k) : Case (.station k o) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.SelectExtras.station_contact o u e hu hp with
    h | ⟨o', ht, hd⟩ | ⟨key, ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.station k o', ht.symm, hd⟩
  · exact Or.inr ⟨.extra k key, ht.symm, hd⟩

theorem extra_case (k : Fin 4) (key : Key) : Case (.extra k key) := by
  intro u e hu hp
  obtain ⟨label, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  change Tile.Construction.Orientation.SelectExtras.tile k key e = some label at hs
  have hn : Tile.Construction.Orientation.SelectExtras.tile k key e ≠ none := by
    rw [hs]
    exact Option.some_ne_none label
  rcases Tile.Construction.Orientation.SelectExtras.support k key e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = Tile.Construction.Orientation.SelectExtras.outputLabel k key :=
      Option.some.inj (hs.symm.trans (Tile.Construction.Orientation.SelectExtras.output_face k key))
    have ht := extra_receiver k key u hu (by simpa only [hl] using hr)
    exact Or.inr ⟨.keyed k key (.tailRest 0), ht.symm, (tail_zero_pred k key).symm⟩

/-! E. Keyed closure is explicitly split at the real launch. -/

end
end Tile.Construction.Orientation.GateSelect

#print axioms Tile.Construction.Orientation.GateSelect.nextOccurrence_tile
#print axioms Tile.Construction.Orientation.GateSelect.nextOccurrence_pred
#print axioms Tile.Construction.Orientation.GateSelect.extra_receiver
#print axioms Tile.Construction.Orientation.GateSelect.tail_zero_pred
#check @Tile.Construction.Orientation.GateSelect.keyed_nonlaunch_receiver
#print axioms Tile.Construction.Orientation.GateSelect.keyed_nonlaunch_receiver
#print axioms Tile.Construction.Orientation.GateSelect.occurrence_member_star
#print axioms Tile.Construction.Orientation.GateSelect.input_exists
#print axioms Tile.Construction.Orientation.GateSelect.hin
#print axioms Tile.Construction.Orientation.GateSelect.star_mem
#print axioms Tile.Construction.Orientation.GateSelect.tile_mem
#print axioms Tile.Construction.Orientation.GateSelect.hinOK
#check @Tile.Construction.Orientation.GateSelect.gate_case
#print axioms Tile.Construction.Orientation.GateSelect.gate_case
#check @Tile.Construction.Orientation.GateSelect.side_case
#print axioms Tile.Construction.Orientation.GateSelect.side_case
#check @Tile.Construction.Orientation.GateSelect.header_case
#print axioms Tile.Construction.Orientation.GateSelect.header_case
#check @Tile.Construction.Orientation.GateSelect.station_case
#print axioms Tile.Construction.Orientation.GateSelect.station_case
#check @Tile.Construction.Orientation.GateSelect.extra_case
#print axioms Tile.Construction.Orientation.GateSelect.extra_case
