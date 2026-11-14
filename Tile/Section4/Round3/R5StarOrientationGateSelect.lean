/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationGateContacts
import Tile.Section4.Round3.R5StarOrientationSelectExtras
import Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary
import Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier
import Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation
import Tile.Section4.Round3.R5StarOrientationSelectKeyedContact
import Tile.Section4.Round3.R5StarKeyedFibre
import Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles
import Tile.Section4.Round3.R5StarOrientationFup
import Tile.Section4.Round3.R5StarCbpFupLaunch

/-! Source-backed gate and even SELECT cone block from the source analysis.
All original occurrences and full physical tiles are retained. Gate, side
 gate, header, station, extra and nonterminal keyed cases close here. Only
 the FUP terminal keyed head has a supplied external block child; terminal
 ALIGN/PACE/BTERM contacts remain explicit LaunchQuery alternatives. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationGateSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open PassDriverSelect (Slot Label)
open R5SelExhaustion (tab σk σk_opp σk_symm)
open FamilySelectKeyedRouteStructural
  (Index Role Port Key sourceFaces incoming outgoing serial_elim xp xm yp ym zp zm)
open R5StarOrientationSelectOccurrence (EvenOccurrence Occurrence)
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationSelectKeyedRoles (inputPort)
open R5StarKeyedFibre (keyedLabel)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)

noncomputable section

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

/-! A. The actual header child occurrence: rowOf, index 1, original LN slot. -/

def nextOccurrence (k : Fin 4) : EvenOccurrence k where
  row := (tab k).base.data.rowOf (tab k).selS false false
  row_mem := (tab k).base.wf.rowOf_mem
    (tab k).selS (tab k).selS.isLt false false
  index := 1
  slot := (pos 0 1 1, R5StarOrientationSelectHeader.lnKind,
    PassDriverSelect.Mode.plain)
  slot_at := by
    change ((tab k).base.data.slots false
      ((tab k).base.data.pick (tab k).selS false false).1)[1]? = _
    obtain ⟨rest, hs⟩ := R5StarOrientationSelectHeader.slots_prefix k
      ((tab k).base.data.pick (tab k).selS false false).1
    rw [hs]
    rfl

theorem nextOccurrence_tile (k : Fin 4) :
    (nextOccurrence k).tile = R5StarOrientationSelectHeader.nextTile k := rfl

theorem nextOccurrence_pred (k : Fin 4) :
    (nextOccurrence k).pred = R5StarOrientationSelectHeader.nextPred k := by
  let first : Slot :=
    (pos (-1) 1 1, (tab k).base.data.luKind, PassDriverSelect.Mode.plain)
  have hfirst : ((tab k).base.data.slots
      (nextOccurrence k).row.b (nextOccurrence k).row.bp)[0]? = some first := by
    change ((tab k).base.data.slots false
      ((tab k).base.data.pick (tab k).selS false false).1)[0]? = some first
    obtain ⟨rest, hs⟩ := R5StarOrientationSelectHeader.slots_prefix k
      ((tab k).base.data.pick (tab k).selS false false).1
    rw [hs]
    rfl
  have hp := (nextOccurrence k).sourcePred_succ 0 first rfl hfirst
  have hd : PassDriverSelect.routeDirection (pos (-1) 1 1) (pos 0 1 1) = xp :=
    R5StarOrientationSelectInput.routeDirection_eq_of_nbr
      (pos (-1) 1 1) (pos 0 1 1) xp
      (R5StarOrientationSelectHeader.source_first_step k).position
  change σk k (nextOccurrence k).sourcePred = (σk k xp).opposite
  rw [hp]
  change σk k (PassDriverSelect.routeDirection
      (pos (-1) 1 1) (pos 0 1 1)).opposite = (σk k xp).opposite
  rw [hd, σk_opp]

/-! B. Exact EXTRAhead receiver; no new classification of odd stock. -/

private theorem sigma_inv (k : Fin 4) (d : Direction 3) :
    (R5StarKeyedFibre.σ k).symm (σk k d) = d := by
  change (R5StarKeyedFibre.σ k).symm ((R5StarKeyedFibre.σ k) d) = d
  exact Equiv.symm_apply_apply _ _

private theorem sigma_zp (k : Fin 4) : σk k zp = zp :=
  R5StarOrientationGates.rotation_zp (CBPElbow.cbpFrameIndex k)

theorem extra_receiver (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hm : u (R5StarOrientationSelectExtras.output k).opposite =
      some (R5StarOrientationSelectExtras.outputLabel k key)) :
    u = renderKeyed k ⟨false, key, .tailRest 0⟩ := by
  have hf : u (σk k zm) = some (keyedLabel k false key (.tailEdge 0)) := by
    have houtput : (R5StarOrientationSelectExtras.output k).opposite = σk k zm := by
      rw [R5StarOrientationSelectExtras.output, σk_opp]
      rfl
    rw [houtput,R5StarOrientationSelectHeadBoundary.output_label] at hm
    exact hm
  have h := R5StarKeyedFibre.star_fibre k false key (.tailEdge 0)
    (by intro h; cases h) u hu (σk k zm) hf
  simp only [R5StarKeyedFibre.Concl, sigma_inv] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨_, hbad⟩
  · have he : r = .tailRest 0 :=
      R5StarOrientationSelectKeyedTail.tail_zero_role r hr
    subst r
    exact ht
  · cases hbad

theorem tail_zero_pred (k : Fin 4) (key : Key) :
    R5StarOrientationSelectKeyedRoles.pred k ⟨false, key, .tailRest 0⟩ =
      (R5StarOrientationSelectExtras.output k).opposite := by
  change σk k zm = (σk k zp).opposite
  exact (σk_opp k zp).symm

theorem extra_output_fibre (k : Fin 4) (key : Key) :
    starInventory.fibre (R5StarOrientationSelectExtras.output k).opposite
      (some (R5StarOrientationSelectExtras.outputLabel k key)) =
      {renderKeyed k ⟨false, key, .tailRest 0⟩} := by
  ext u
  constructor
  · intro h
    obtain ⟨hu, hm⟩ := Inventory.mem_fibre.mp h
    exact Finset.mem_singleton.mpr (extra_receiver k key u hu hm)
  · intro h
    have he := Finset.mem_singleton.mp h
    subst u
    refine Inventory.mem_fibre.mpr
      ⟨R5StarOrientationSelectKeyedRoles.member_star k
        ⟨false, key, .tailRest 0⟩, ?_⟩
    rw [R5StarOrientationSelectExtras.output, σk_opp,
      R5StarOrientationSelectHeadBoundary.output_label]
    exact R5StarOrientationSelectKeyedTail.tail_zero_input k false key

/-! C. Any actual nonlaunch keyed output: exact key/parity/role/tile/input. -/

private theorem inputPort_of_recv (p : Port) (r : Role)
    (h : R5OutBtermLiftJ.recvR p = .role r) : inputPort r = p :=
  R5StarOrientationSelectKeyedOrientation.inputPort_of_recvR p r h

private theorem source_outgoing (r : Role) (d : Direction 3) (p : Port)
    (hf : sourceFaces r d = some p)
    (hne : d ≠ R5OutBtermLiftJ.inDir (inputPort r)) :
    d = (R5OutBtermLiftJ.inDir p).opposite :=
  R5StarOrientationSelectKeyedOrientation.source_outgoing r d p hf hne

theorem keyed_nonlaunch_receiver
    (k : Fin 4) (idx : Index) (d : Direction 3) (p : Port)
    (hf : sourceFaces idx.role d = some p)
    (hne : d ≠ R5OutBtermLiftJ.inDir (inputPort idx.role))
    (hp : p ≠ .launch)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hm : u (σk k d).opposite = some (keyedLabel k idx.parity idx.key p)) :
    ∃ r : Role, R5OutBtermLiftJ.recvR p = .role r ∧
      u = renderKeyed k ⟨idx.parity, idx.key, r⟩ ∧
      (σk k d).opposite =
        R5StarOrientationSelectKeyedRoles.pred k ⟨idx.parity, idx.key, r⟩ := by
  have hd := source_outgoing idx.role d p hf hne
  have hdopp : d.opposite = R5OutBtermLiftJ.inDir p := by
    rw [hd, Direction.opposite_opposite]
  have hinv : (R5StarKeyedFibre.σ k).symm (σk k d).opposite = d.opposite := by
    rw [σk_opp]
    exact sigma_inv k d.opposite
  have h := R5StarKeyedFibre.star_fibre k idx.parity idx.key p hp
    u hu (σk k d).opposite hm
  simp only [R5StarKeyedFibre.Concl, hinv] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨hp0, hdz⟩
  · rcases R5OutBtermLiftJ.face_spec (.role r) d.opposite p hr with
      ⟨hrole, _⟩ | hout
    · have hi := inputPort_of_recv p r hrole.symm
      refine ⟨r, hrole.symm, ht, ?_⟩
      change (σk k d).opposite = σk k (R5OutBtermLiftJ.inDir (inputPort r))
      rw [σk_opp, hi, hdopp]
    · exact False.elim
        (Direction.opposite_ne_self (R5OutBtermLiftJ.inDir p)
          (hout.symm.trans hdopp))
  · exact False.elim
      (R5StarOrientationSelectKeyedContact.outgoing_ne_tail_zero idx.role d p hf hne hp0)

private theorem keyed_face_port (k : Fin 4) (idx : Index)
    (e : Direction 3) (label : String)
    (h : renderKeyed k idx e = some label) :
    ∃ p, sourceFaces idx.role ((R5StarKeyedFibre.σ k).symm e) = some p ∧
      keyedLabel k idx.parity idx.key p = label := by
  rw [R5StarOrientationSelectKeyedFibre.renderKeyed, FrozenFrames.tile_apply] at h
  change ((sourceFaces idx.role ((R5StarKeyedFibre.σ k).symm e)).map
    (FamilySelectKeyedRouteStructural.spell k idx.parity idx.key)).map
    (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) = some label at h
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨p, hp, hlabel⟩

/-- Only the real final head has a launch face. Fin indices stay symbolic. -/
theorem source_launch (r : Role) (d : Direction 3)
    (h : sourceFaces r d = some .launch) : r = .head 50 ∧ d = zp := by
  have hd : d = zp := FamilySelectKeyedRouteStructural.sourceFaces_portFace r d .launch h
  subst d
  cases r with
  | tailFork => simp [sourceFaces] at h
  | middleFork => simp [sourceFaces] at h
  | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨_, hp⟩ | ⟨_, hp⟩
      · cases hp
      · unfold outgoing at hp
        split_ifs at hp <;> cases hp
  | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨_, hp⟩ | ⟨_, hp⟩
      · unfold incoming at hp
        split_ifs at hp <;> cases hp
      · unfold outgoing at hp
        split_ifs at hp <;> cases hp
  | west i =>
      rcases serial_elim _ _ _ _ h with ⟨_, hp⟩ | ⟨_, hp⟩
      · unfold incoming at hp
        split_ifs at hp <;> cases hp
      · unfold outgoing at hp
        split_ifs at hp <;> cases hp
  | head i =>
      rcases serial_elim _ _ _ _ h with ⟨_, hp⟩ | ⟨_, hp⟩
      · unfold incoming at hp
        split_ifs at hp <;> cases hp
      · unfold outgoing at hp
        split_ifs at hp with hi
        have he : i = 50 := by
          apply Fin.ext
          have hil := i.isLt
          omega
        subst i
        exact ⟨rfl, rfl⟩

/-! D. Carrier base: every actual even occurrence is a nonblank U* tile. -/

private theorem even_label_BF (k : Fin 4) (t : PassDriverSelect.PTile)
    (ht : t ∈ (tab k).base.data.stock) (d : Direction 3) (l : Label)
    (hl : t d = some l) : R5SelExhaustion.DigitBF k (R5SelectFibres.rlab k l) := by
  have hs : R5SelectFibres.StockLabel k l := by
    refine ⟨t, ?_, d, hl⟩
    rw [← R5CertSelNativeProved.tab_data k]
    exact ht
  change R5SelExhaustion.DigitBF k
    (FamilySelectSpelling.spell k (false, l) ++
      FrozenFrames.suffix (CBPElbow.cbpFrameIndex k))
  exact (R5SelectStaticProved.h0 k l hs).append _

theorem occurrence_member_star {k : Fin 4} (o : EvenOccurrence k) :
    o.tile ∈ starInventory.stock := by
  obtain ⟨l, hl⟩ := R5StarOrientationSelectInput.source_input_exists o
  have hf : o.tile o.pred = some (R5SelectFibres.rlab k l) := o.input_of_source l hl
  have hbf := even_label_BF k o.sourceTile o.source_mem o.sourcePred l hl
  have hU0 : o.tile ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨.cbp k, o.owning⟩
  have hkeep : ¬ P5ForkReplacementDesign.Delete6 o.tile := by
    intro hdel
    obtain ⟨j, parity, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hdel
    rw [he] at hf
    have hb : P5SeamRepair.bfChars <+: (R5SelectFibres.rlab k l).toList := by
      change R5SelExhaustion.BFNs (R5SelectFibres.rlab k l)
      exact hbf.BFNs
    exact P5SeamRepair.oldFork_face_not_BF j parity _ _ hf hb
  have hU5 : o.tile ∈ P5SeamRepair.r5InventorySeam.stock :=
    (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr (Or.inl ⟨hU0, hkeep⟩)
  exact DelayDepositRepairStock.old_mem_star _ hU5
    (R5StarOrientationSelectHeader.cbp_not_E k o.tile o.owning)

private theorem not_portFace_of_input {t : PhysicalTile 3 String}
    {d : Direction 3} {l : String} (hl : t d = some l)
    (hn : ¬ R5SeedRootedNative.portP l) :
    ¬ R5StarOrientationCone.PortFace t d := by
  rintro ⟨he, l', hl', hp⟩
  rw [← he, hl] at hl'
  have hh : l = l' := Option.some.inj hl'
  rw [← hh] at hp
  exact hn hp

/-- The added block includes all even occurrences, not merely reachable ones.
    Its keyed subcarrier is even, exactly as emitted by these extras. -/
inductive Src where
  | gate (s : R5StarOrientationRetention.Source)
  | header (turn : Fin 4)
  | station (k : Fin 4) (o : EvenOccurrence k)
  | extra (k : Fin 4) (key : Key)
  | keyed (k : Fin 4) (key : Key) (r : Role)

def tileRaw : Src → PhysicalTile 3 String
  | .gate s => R5StarOrientationRetention.sourcePhysical s
  | .header turn => R5StarOrientationGateContacts.header turn
  | .station _ o => o.tile
  | .extra k key => R5StarOrientationSelectExtras.tile k key
  | .keyed k key r => renderKeyed k ⟨false, key, r⟩

def input : Src → Direction 3
  | .gate s => R5StarOrientationRetention.sourcePred s
  | .header _ => zm
  | .station _ o => o.pred
  | .extra k _ => R5StarOrientationSelectExtras.pred k
  | .keyed k key r => R5StarOrientationSelectKeyedRoles.pred k ⟨false, key, r⟩

theorem input_exists : ∀ s : Src, ∃ l, tileRaw s (input s) = some l
  | .gate s => R5StarOrientationRetention.source_input s
  | .header turn => ⟨_, R5StarOrientationGateContacts.header_input turn⟩
  | .station _ o => R5StarOrientationSelectInput.input_exists o
  | .extra k key => ⟨_, R5StarOrientationSelectExtras.input_face k key⟩
  | .keyed k key r => ⟨_, R5StarOrientationSelectKeyedRoles.input_face k ⟨false, key, r⟩⟩

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨l, hl⟩ := input_exists s
  rw [hl]
  rfl

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .gate s => R5StarOrientationRetention.source_member_star s
  | .header turn => R5StarOrientationGateContacts.header_member_star turn
  | .station _ o => occurrence_member_star o
  | .extra k key => R5StarOrientationSelectExtras.member_star k key
  | .keyed k key r => R5StarOrientationSelectKeyedRoles.member_star k ⟨false, key, r⟩

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := input_exists s
  exact (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .gate (.gate turn) => by
      rintro ⟨hz, _⟩
      exact R5StarOrientationGates.input_ne_zp turn hz
  | .gate (.side side outer) => by
      rintro ⟨hz, _⟩
      exact FrozenBgateSideFrames.inputDir_ne_zp side outer hz
  | .header turn => by
      rintro ⟨hz, _⟩
      cases hz
  | .station k o => by
      obtain ⟨l, hl⟩ := R5StarOrientationSelectInput.source_input_exists o
      exact not_portFace_of_input (o.input_of_source l hl)
        (R5StarOrientationSelectSeed.digitBF_not_port
          (even_label_BF k o.sourceTile o.source_mem o.sourcePred l hl))
  | .extra k key => by
      rintro ⟨hz, _⟩
      exact R5StarOrientationSelectExtras.pred_ne_zp k hz
  | .keyed k key r =>
      not_portFace_of_input
        (R5StarOrientationSelectKeyedRoles.input_face k ⟨false, key, r⟩)
        (R5StarOrientationSelectSeed.digitBF_not_port
          (R5StarOrientationSelectKeyedRoles.input_digitBF k ⟨false, key, r⟩))

/-- Genuine local closure, with a source child of this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ child : Src, tileRaw child = u ∧ e.opposite = input child

theorem gate_case (turn : Fin 4) : Case (.gate (.gate turn)) := by
  intro u e hu hp
  rcases R5StarOrientationGateContacts.bgate_positive_contact turn u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header turn, ht.symm, hd⟩

theorem side_case (side outer : Fin 4) : Case (.gate (.side side outer)) := by
  intro u e hu hp
  rcases R5StarOrientationGateContacts.bgate_side_positive_contact side outer u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header (FrozenBgateSideFrames.totalFrame side outer), ht.symm, hd⟩

theorem header_case (turn : Fin 4) : Case (.header turn) := by
  intro u e hu hp
  rcases R5StarOrientationSelectHeader.header_positive_contact turn u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · refine Or.inr ⟨.station (MacroSeedR5Lane.sideIdx turn)
      (nextOccurrence (MacroSeedR5Lane.sideIdx turn)), ?_, ?_⟩
    · exact (nextOccurrence_tile _).trans ht.symm
    · exact hd.trans (nextOccurrence_pred _).symm

theorem station_case (k : Fin 4) (o : EvenOccurrence k) : Case (.station k o) := by
  intro u e hu hp
  rcases R5StarOrientationSelectExtras.station_contact o u e hu hp with
    h | ⟨o', ht, hd⟩ | ⟨key, ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.station k o', ht.symm, hd⟩
  · exact Or.inr ⟨.extra k key, ht.symm, hd⟩

theorem extra_case (k : Fin 4) (key : Key) : Case (.extra k key) := by
  intro u e hu hp
  obtain ⟨label, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  change R5StarOrientationSelectExtras.tile k key e = some label at hs
  have hn : R5StarOrientationSelectExtras.tile k key e ≠ none := by
    rw [hs]
    exact Option.some_ne_none label
  rcases R5StarOrientationSelectExtras.support k key e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = R5StarOrientationSelectExtras.outputLabel k key :=
      Option.some.inj (hs.symm.trans (R5StarOrientationSelectExtras.output_face k key))
    have ht := extra_receiver k key u hu (by simpa only [hl] using hr)
    exact Or.inr ⟨.keyed k key (.tailRest 0), ht.symm, (tail_zero_pred k key).symm⟩

/-! E. Keyed closure is explicitly split at the real launch. -/

/-- A query at the unresolved terminal boundary. This is NOT an actual
    external carrier child and is NOT accepted as a SumCase conclusion. -/
def LaunchQuery (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  e = zp ∧ u zm = some (keyedLabel k false key .launch)

theorem keyed_contact (k : Fin 4) (key : Key) (r : Role)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (tileRaw (.keyed k key r)) u e) :
    e = input (.keyed k key r) ∨
    (∃ r', u = renderKeyed k ⟨false, key, r'⟩ ∧
      e.opposite = input (.keyed k key r')) ∨
    (r = .head 50 ∧ LaunchQuery k key u e) := by
  obtain ⟨label, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  obtain ⟨p, hf, hl⟩ := keyed_face_port k ⟨false, key, r⟩ e label hs
  let d : Direction 3 := (R5StarKeyedFibre.σ k).symm e
  have he : σk k d = e := by
    change (R5StarKeyedFibre.σ k) ((R5StarKeyedFibre.σ k).symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hf' : sourceFaces r d = some p := hf
  by_cases hi : d = R5OutBtermLiftJ.inDir (inputPort r)
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · by_cases hlaunch : p = .launch
    · subst p
      obtain ⟨hrole, hd⟩ := source_launch r d hf'
      have hez : e = zp := by
        rw [hd, sigma_zp] at he
        exact he.symm
      refine Or.inr (Or.inr ⟨hrole, hez, ?_⟩)
      have hm : u e.opposite = some (keyedLabel k false key .launch) := by
        rw [hl]
        exact hr
      simpa [hez,FamilySelectKeyedRouteStructural.zp,FamilySelectKeyedRouteStructural.zm,
        Direction.opposite,AxisSign.opposite] using hm
    · have hm : u (σk k d).opposite = some (keyedLabel k false key p) := by
        rw [he, hl]
        exact hr
      obtain ⟨r', _, ht, hpred⟩ := keyed_nonlaunch_receiver k ⟨false, key, r⟩
        d p hf' hi hlaunch u hu hm
      exact Or.inr (Or.inl ⟨r', ht, by simpa only [he,input] using hpred⟩)

theorem keyed_nonterminal_case (k : Fin 4) (key : Key) (r : Role)
    (hn : r ≠ .head 50) : Case (.keyed k key r) := by
  intro u e hu hp
  rcases keyed_contact k key r u e hu hp with hi | ⟨r', ht, hd⟩ | ⟨hr, _⟩
  · exact Or.inl hi
  · exact Or.inr ⟨.keyed k key r', ht.symm, hd⟩
  · exact False.elim (hn hr)

private theorem head50_pred (k : Fin 4) (key : Key) :
    input (.keyed k key (.head 50)) = zm := by
  change σk k zm = zm
  exact R5StarOrientationSelectHeader.frame_zm k

/-- A terminal FUP child is already a typed source of the existing FUP block. -/
theorem keyed_fup_terminal (k : Fin 4)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (tileRaw (.keyed k .fup (.head 50))) u e) :
    e = input (.keyed k .fup (.head 50)) ∨
      ∃ child : R5StarOrientationFup.Src,
        R5StarOrientationFup.tileRaw child = u ∧
        e.opposite = R5StarOrientationFup.input child := by
  obtain ⟨label, _, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  rcases R5StarCbpFupLaunch.launch_positive_contact k false u e hu hp with
    hi | ⟨row, hrow, hpred, ht, hd⟩
  · exact Or.inl (hi.1.trans (head50_pred k .fup).symm)
  · have hmem : R5StarFupContact.fupTile k row ∈ starInventory.stock := by
      rw [← ht]
      exact hu
    have hin : (R5StarFupContact.fupTile k row (R5StarFupContact.R k zm)).isSome = true := by
      rw [← ht, ← hd, hr]
      rfl
    exact Or.inr ⟨.fup k row hrow zm hpred hmem hin, ht.symm, hd⟩

end
end Tile.Section4.Round3.R5StarOrientationGateSelect

#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.nextOccurrence_tile
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.nextOccurrence_pred
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.extra_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.tail_zero_pred
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.extra_output_fibre
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.extra_output_fibre
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_nonlaunch_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_nonlaunch_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.source_launch
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.occurrence_member_star
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.input_exists
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.hin
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.star_mem
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.hinOK
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.gate_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.gate_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.side_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.side_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.header_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.header_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.station_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.station_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.extra_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.extra_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_contact
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_contact
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_nonterminal_case
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_nonterminal_case
#check @Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_fup_terminal
#print axioms Tile.Section4.Round3.R5StarOrientationGateSelect.keyed_fup_terminal
