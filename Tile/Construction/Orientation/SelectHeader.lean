/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.GateContacts
import Tile.Construction.Orientation.CertSelNativeProved

/-!
# The installed even SELECT LU header's all-stock outgoing contact

This closes the actual child introduced by GateContacts.

Only the first two symbolic slots of each of the four source recipes are
identified. The receiver equation is extracted from the existing source
driver obligations, then transported by the existing certSel_installed.
Their existing source-table certificate dependencies are recorded separately.
No new slot/row/catalogue check or stock evaluation is introduced here.

The reference system below has exactly U5 as its stock. Its arbitrary
nonempty seed is used only to instantiate the seed-independent receiver
certificate. Actual initialized-alias occupancy is proved separately for
the real Tile.Construction.Platform.Construction seed.

The next LN source role has membership, input and actual-seed occupancy.
Its own outgoing contacts, the rest of SELECT, and global coverage are
not asserted by this module.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.CertNative
open Tile.Construction.Orientation.Projection
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

/-- The second symbolic slot in every installed even SELECT source recipe. -/
def lnKind : Kind :=
  ⟨some (4, [.s]), some (6, [.s]), none, none, none, none⟩

def sourceHeader (k : Fin 4) : PTile :=
  (tab k).base.data.luTile (tab k).selS

/-- An actual source row, obtained from WF rather than enumerated rows. -/
def sourceNext (k : Fin 4) : PTile :=
  (tab k).base.data.tile lnKind
    ((tab k).base.data.rowOf (tab k).selS false false)

def renderHeader (k : Fin 4) : PhysicalTile 3 String :=
  renderSelect k false (sourceHeader k)

def nextTile (k : Fin 4) : PhysicalTile 3 String :=
  renderSelect k false (sourceNext k)

def output (k : Fin 4) : Direction 3 := σk k xp
def nextPred (k : Fin 4) : Direction 3 := (output k).opposite

def edgeLabel (k : Fin 4) : String :=
  Tile.Construction.Select.Fibres.rlab k (4, [(tab k).selS.val])

/-- A fixed two-entry source prefix, not a computation over a stock. -/
theorem slots_prefix (k : Fin 4) (bp : Bool) :
    ∃ rest : List Slot, (tab k).base.data.slots false bp =
      (pos (-1) 1 1, (tab k).base.data.luKind, Tile.Construction.Select.Select.Mode.plain) ::
      (pos 0 1 1, lnKind, Tile.Construction.Select.Select.Mode.plain) :: rest := by
  refine ⟨((tab k).base.data.slots false bp).drop 2, ?_⟩
  fin_cases k <;> cases bp <;> rfl

theorem source_header_kind (k : Fin 4) :
    (tab k).base.data.luKind =
      ⟨none, some (4, [.s]), none, none, some (5, [.s]), none⟩ := by
  fin_cases k <;> rfl

theorem source_header_output (k : Fin 4) :
    sourceHeader k xp = some (4, [(tab k).selS.val]) := by
  change ((tab k).base.data.tile (tab k).base.data.luKind
    ⟨(tab k).selS.val, false, false, 0⟩) xp = _
  rw [source_header_kind]
  rfl

theorem source_header_support (k : Fin 4) (e : Direction 3)
    (hn : sourceHeader k e ≠ none) : e = zm ∨ e = xp := by
  change (((tab k).base.data.luKind.face e).map
    (fun f => (f.1, f.2.map
      (evalSel (tab k).base.data.keyOf ⟨(tab k).selS.val, false, false, 0⟩)))) ≠ none at hn
  rw [source_header_kind] at hn
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Kind.face, xm, xp, ym, yp, zm, zp]

theorem source_next_mem (k : Fin 4) :
    sourceNext k ∈ (tab k).base.data.stock := by
  obtain ⟨rest, hs⟩ := slots_prefix k
    ((tab k).base.data.pick (tab k).selS false false).1
  apply (tab k).base.wf.slot_mem_stock (tab k).selS (tab k).selS.isLt
    false false (pos 0 1 1, lnKind, Tile.Construction.Select.Select.Mode.plain)
  rw [hs]
  exact List.mem_cons_of_mem _ (List.mem_cons_self)

/-- Evaluation of the fixed prefix retains the entire unevaluated suffix. -/
theorem template_prefix (k : Fin 4) :
    ∃ rest : List (Entry 3 Label),
      (tab k).base.data.driver.template (tab k).selS (false, false) =
        ((pos (-1) 1 1, sourceHeader k), none) ::
        ((pos 0 1 1, sourceNext k), none) :: rest := by
  obtain ⟨rest, hs⟩ := slots_prefix k
    ((tab k).base.data.pick (tab k).selS false false).1
  refine ⟨rest.map ((tab k).base.data.slotEntry
    ((tab k).base.data.rowOf (tab k).selS false false)
    ((tab k).base.data.altOf (tab k).selS false false)), ?_⟩
  change ((tab k).base.data.slots false _).map _ = _
  rw [hs]
  change ((pos (-1) 1 1, (tab k).base.data.tile (tab k).base.data.luKind
      ((tab k).base.data.rowOf (tab k).selS false false)), none) ::
    ((pos 0 1 1, sourceNext k), none) :: _ = _
  rw [(tab k).base.wf.tile_lu]
  rfl

/-- The existing certified source route supplies the first local step. -/
theorem source_first_step (k : Fin 4) :
    LocalStepC (srcSys (tab k)) (selIndex (srcSys (tab k)))
      ((tab k).base.data.driver.carried (tab k).selS (false, false) false ∪
        (tab k).base.data.driver.parent (tab k).selS (false, false) false)
      (pos (-1) 1 1, sourceHeader k) xp
      ((pos 0 1 1, sourceNext k), none) := by
  have hroute := (srcSys_obligations (tab k)).route
    (tab k).selS (false, false) false (by intro h; cases h)
  obtain ⟨rest, hs⟩ := template_prefix k
  rw [hs] at hroute
  change (∃ out, LocalStepC (srcSys (tab k)) (selIndex (srcSys (tab k)))
      _ (pos (-1) 1 1, sourceHeader k) out
      ((pos 0 1 1, sourceNext k), none)) ∧ _ at hroute
  obtain ⟨out, hstep⟩ := hroute.1
  have hgeom : nbr (pos (-1) 1 1) xp = pos 0 1 1 := by
    funext axis
    fin_cases axis <;> rfl
  have hout : out = xp := by
    apply Direction.step_injective
    funext axis
    have h₁ := congrFun hstep.position axis
    have h₂ := congrFun hgeom axis
    simp only [nbr, Position.translate_apply] at h₁ h₂
    omega
  simpa only [hout] using hstep

/-- The real header output belongs to the certificate's checked domain. -/
theorem header_checked (k : Fin 4) : Checked (tab k) (sourceHeader k) xp := by
  obtain ⟨rest, hs⟩ := template_prefix k
  refine ⟨(tab k).selS, (false, false), false,
    ((pos (-1) 1 1, sourceHeader k), none), ?_, rfl, ?_⟩
  · rw [hs]
    exact List.mem_cons_self
  · rw [(source_first_step k).position]
    exact (source_first_step k).fresh

theorem source_receivers (k : Fin 4) :
    incomingTiles (srcSys (tab k)) (sourceHeader k) xp = {sourceNext k} := by
  rw [← exactAt_selIndex (srcSys (tab k)) rfl (sourceHeader k) xp]
  exact (source_first_step k).receivers

theorem header_eq (turn : Fin 4) :
    Tile.Construction.Orientation.GateContacts.header turn =
        renderHeader (Tile.Construction.Seed.MacroSeedLane.sideIdx turn) := by
  rfl

theorem output_face (k : Fin 4) : renderHeader k (output k) = some (edgeLabel k) := by
  rw [renderHeader, output, render_face, source_header_output]
  rfl

theorem frame_zm (k : Fin 4) : σk k zm = zm := by
  fin_cases k <;> rfl

theorem header_support (k : Fin 4) (e : Direction 3)
    (hn : renderHeader k e ≠ none) : e = zm ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hs : sourceHeader k d ≠ none := by
    intro hblank
    apply hn
    rw [← he, renderHeader, render_face, hblank]
    rfl
  rcases source_header_support k d hs with hi | ho
  · left
    rw [← he, hi, frame_zm]
  · right
    rw [← he, ho]
    rfl

/-- The stock is exactly U5; this seed is irrelevant to incomingTiles. -/
private def reference : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
    (Tile.Construction.Orientation.GateContacts.header 0)
        (Tile.Construction.Orientation.GateContacts.header_member_U5 0)

/-- Unconditional installed receiver fibre, with no checked-domain premise
left to its caller. -/
theorem U5_fibre (k : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre (nextPred k)
        (some (edgeLabel k)) =
      {nextTile k} := by
  have hc := Tile.Construction.Orientation.CertSelNativeProved.certSel_installed k reference rfl rfl
    (fun _ => Nat.one_pos)
  have hrecv := (exhaustion_of_certSel _ _ _ _ _ hc)
    (sourceHeader k) xp (header_checked k)
  rw [source_receivers, Finset.image_singleton] at hrecv
  have hf := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    reference rfl (fun _ => Nat.one_pos) (renderHeader k) (output k)
    (edgeLabel k) (output_face k)
  exact hf.symm.trans hrecv

theorem next_owning (k : Fin 4) :
    nextTile k ∈ (Tile.Construction.Family.Select.physicalFamily k).stock := by
  have hm := render_mem k (tab k).base.data (oddD k) (cbp_tab k)
    (sourceNext k) (source_next_mem k)
  exact hm

theorem next_input (k : Fin 4) : nextTile k (nextPred k) = some (edgeLabel k) := by
  have hm : nextTile k ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
      (nextPred k)
      (some (edgeLabel k)) := by
    rw [U5_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Inventory.mem_fibre.mp hm).2

theorem next_member_U5 (k : Fin 4) :
    nextTile k ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hm : nextTile k ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
      (nextPred k)
      (some (edgeLabel k)) := by
    rw [U5_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Inventory.mem_fibre.mp hm).1

/-- No face of an actual CBP source is a DELAY boundary query. -/
theorem cbp_query_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
        frame) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q frame)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).1 q frame e]
      at hm
  exact Finset.notMem_empty _ hm

theorem cbp_gate_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (mode : Tile.Construction.Passes.Delay.Control.Mode) (parity : Parity) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame)) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame))) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).2
    mode parity frame e] at hm
  exact Finset.notMem_empty _ hm

theorem cbp_not_E (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) : tile ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx tile hE
  exact cbp_query_ne k tile ht e
    (.excursion mode parity phase bit first final index) frame hface

/-- A generic source-face transfer helper: the witness remains an actual
old CBP tile, and every newly inserted face is classified by its constructor. -/
theorem new_fibre_empty_of_cbp_face (k : Fin 4) (witness : PhysicalTile 3 String)
    (hown : witness ∈ (Tile.Construction.Family.Select.physicalFamily k).stock)
    (hU5 : witness ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (face : Direction 3) (label : String) (hface : witness face = some label)
    (e : Direction 3) : newFibre e (some label) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hnew⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  rcases newTile_boundary_or_fresh a frame i e label hnew with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, boundary, hfinal, _, hboundary⟩
  · rw [hreset, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hface
    exact cbp_query_ne k witness hown face
      (.reset a.1 a.2.1 (.live (key a))) frame hface
  · have hold : witness ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hU5
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (fields a n) frame witness hold face label hface hfresh.symm
  · obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
    rw [hkey] at hfinal
    cases final with
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
          at hface
      exact cbp_query_ne k witness hown face
        (.tail a.1 a.2.1 (.deposit phase bit first false)) frame hface
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
          at hface
      exact cbp_gate_ne k witness hown face a.1
        (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) hface

theorem star_fibre (k : Fin 4) :
    starInventory.fibre (nextPred k) (some (edgeLabel k)) = {nextTile k} :=
  Tile.Construction.Passes.Delay.DepositRepairFibres.star_singleton_retained _ _ _ (U5_fibre k)
    (cbp_not_E k _ (next_owning k))
    (new_fibre_empty_of_cbp_face k _ (next_owning k) (next_member_U5 k)
      (nextPred k) _ (next_input k) (nextPred k))

theorem next_member_star (k : Fin 4) : nextTile k ∈ starInventory.stock :=
  old_mem_star _ (next_member_U5 k) (cbp_not_E k _ (next_owning k))

theorem next_nonblank (k : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (nextTile k) = true :=
  nonblank_of_face _ _ _ (next_input k)

noncomputable def nextRole (k : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨nextTile k, (mem_nonblankStock_iff _).mpr
    ⟨next_member_star k, next_nonblank k⟩⟩

/-- The actual GateContacts child has unconditional outgoing closure over
the entire U* stock. Every receiver alias is retained. -/
theorem header_positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3) (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.GateContacts.childRole turn).val tile e) :
    (e = Tile.Construction.Orientation.GateContacts.childPred turn ∧ ∃ label : String,
      (Tile.Construction.Orientation.GateContacts.childRole turn).val
          (Tile.Construction.Orientation.GateContacts.childPred turn) = some label ∧
        tile (Tile.Construction.Orientation.GateContacts.childPred turn).opposite = some label) ∨
    (tile = (nextRole (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)).val ∧
      e.opposite = nextPred (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)) := by
  obtain ⟨label, hsource, hother⟩ := positive_faces _ _ _ hpositive
  change Tile.Construction.Orientation.GateContacts.header turn e = some label at hsource
  rw [header_eq] at hsource
  have hn : renderHeader (Tile.Construction.Seed.MacroSeedLane.sideIdx turn) e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases header_support (Tile.Construction.Seed.MacroSeedLane.sideIdx turn) e hn with hi | ho
  · have hzm : (zm : Direction 3) = Tile.Checker.TreeStock.zm := rfl
    have hinput : e = Tile.Construction.Orientation.GateContacts.childPred turn := by
      change e = Tile.Checker.TreeStock.zm
      exact hi.trans hzm
    refine Or.inl ⟨hinput, label, ?_, ?_⟩
    · change Tile.Construction.Orientation.GateContacts.header turn
        (Tile.Construction.Orientation.GateContacts.childPred turn) = some label
      rw [header_eq, ← hinput]
      exact hsource
    · rw [← hinput]
      exact hother
  · subst e
    have hlabel : label = edgeLabel (Tile.Construction.Seed.MacroSeedLane.sideIdx turn) :=
      Option.some.inj (hsource.symm.trans (output_face _))
    have hm : tile ∈ starInventory.fibre (nextPred (Tile.Construction.Seed.MacroSeedLane.sideIdx
        turn))
        (some (edgeLabel (Tile.Construction.Seed.MacroSeedLane.sideIdx turn))) :=
      Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hstock, by
          simpa only [nextPred, hlabel] using hother⟩
    rw [star_fibre] at hm
    exact Or.inr ⟨Finset.mem_singleton.mp hm, rfl⟩

end Tile.Construction.Orientation.SelectHeader

#check Tile.Construction.Orientation.SelectHeader.U5_fibre
#check Tile.Construction.Orientation.SelectHeader.star_fibre
#check Tile.Construction.Orientation.SelectHeader.header_positive_contact
#print axioms Tile.Construction.Orientation.SelectHeader.star_fibre
#print axioms Tile.Construction.Orientation.SelectHeader.header_positive_contact
