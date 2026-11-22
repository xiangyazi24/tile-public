/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.TrvRouteRegistration
import Tile.Construction.Travel.TrvRouteInverse
import Tile.Construction.Passes.Lift.LftCopyReceiver
import Tile.Construction.Passes.Delay.TailRegistration
import Tile.Construction.Dispatch.ReturnRegistration
import Tile.Construction.Travel.HandoffSeams
import Tile.Construction.Passes.Cbp.FupLaunch
import Tile.Construction.Passes.Delay.StemClash

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)
open Tile.Construction.Travel.TrvControl (State written)
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)
open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)
open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq rst_c7)
open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort role_in
  recvDir_fs frame_eq)
open Tile.Construction.Travel.TrvStationInverse (inPort_ne_launch)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Family.OwnedCore

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev Key := Tile.Construction.Travel.TrvKey.Key
abbrev Port := Tile.Construction.Family.SelectKeyedRoute.Port
abbrev Role := Tile.Construction.Family.SelectKeyedRoute.Role

/-! ## The actual keyed port query -/

/-- The keyed-role port is received on its own role input face. -/
theorem port_recv (p : Parity) (k : Key) (role : Role) :
    RecvDir (Tile.Construction.Travel.J.portSpell p k (inPort role)) (inR role) :=
  Or.inr (Or.inl ⟨p, k, inPort role, rfl, rfl⟩)

/-- Every original nonlaunch port spelling carries the key marker `V`. -/
theorem trv_port_hasV (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    'V' ∈ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k pi hpi
  rw [hb]
  exact Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k base

abbrev NoV (s : String) : Prop := 'V' ∉ s.toList

/-- A physical frame suffix preserves V-freeness. -/
theorem frameNoV (a : String) (h : NoV a) (f : Fin 4) :
    NoV (Tile.Construction.Frames.Frozen.label f a) := by
  unfold NoV at h ⊢
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- A V-free label is never the actual keyed port query. -/
theorem noV_ne (a : String) (h : NoV a) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)) := by
  intro equal
  have has : 'V' ∈
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _
      (trv_port_hasV p k (inPort role) (inPort_ne_launch role))
  exact frameNoV a h j (equal.symm ▸ has)

/-! ## TDM and TDN component exclusion at the keyed port query -/

/-- The TDM/TRV receiving union keeps genuine launch aliases; its
functionality is the existing source-based cross-family agreement. -/
def TdmTrv (L : String) (d : Direction 3) : Prop :=
  Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L d ∨ RecvDir L d

theorem tdmTrv_functional : Tile.Construction.Family.FOrientCore.Functional TdmTrv := by
  intro L d e h h'
  rcases h with hm | ht <;> rcases h' with hm' | ht'
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional L d e hm hm'
  · exact Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm ht'
  · exact (Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm' ht).symm
  · exact Tile.Construction.Family.FOrientCore.trv_functional L d e ht ht'

theorem tdmTrv_safe : Tile.Construction.Family.FOrientCore.Safe TdmTrv := by
  intro L d h
  rcases h with hm | ht
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe L d hm
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht

/-- No TDM component face carries a nonlaunch keyed TRAVEL port label. -/
theorem tdm_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : Tile.Construction.Family.FOrientCore.OrientedBy TdmTrv t i :=
    Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    tdmTrv_functional tdmTrv_safe ho _ (inR role) (Or.inr (port_recv p k role)) f j face
  exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
      (inPort_ne_launch role)
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (hi.1 _ input))

/-- No TDN component face carries a nonlaunch keyed TRAVEL port label: every
TDN label lacks the key marker `V` which the query carries. -/
theorem tdn_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ (inR role)
    (Or.inl (port_recv p k role)) f j face
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids (hi.1 _ input)).2
    (trv_port_hasV p k (inPort role) (inPort_ne_launch role))

/-- The actual DELAY gate base spelling ends in the closing bracket, unlike
every nonlaunch keyed port label. -/
theorem gateBase_endsBr (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Family.F0DelayTagged.gateBase mu q) := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_brbr

/-! ## The literal head grammar of the nine nonlaunch port spellings -/

/-- Literal heads of the original keyed route ports (`tagsQ` without the
north launch head, which is a prefix of TDN/CBP launch stems). -/
def portHeads : List String :=
  ["c43-r1-edge[tail,", "c43-r1-reset-tail-fork[", "c43-r1-reset-lower[",
   "c43-r1-edge[lower,", "c43-r1-reset-west-in[", "c43-r1-edge[west,",
   "c43-r1-reset-arrive[", "c43-r1-reset-upper[", "c43-r1-edge[head,"]

open Lean Elab Tactic Meta in
elab "port_stem_step" : tactic => do
  let t ← getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply StemIn.append)
    else if let .lit (.strVal _) := s.consumeMData then
      `(tactic| exact StemIn.lit (by decide))
    else throwError "not an original literal port head: {s}"
  evalTactic tac

/-- Every nonlaunch keyed port spelling starts with one of the literal heads. -/
theorem port_stem (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    StemIn portHeads (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi with
  | launch => exact (hpi rfl).elim
  | tailEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | tailFork =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailFork,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetLower ph =>
    cases ph
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerStart,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerStart,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
  | lowerEdge ph i =>
    cases ph
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerEdge,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerEdge,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
  | resetWestIn =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westIn,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | westEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetArrive =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westArrive,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetUpper =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.upperStart,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | headEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.headEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step

/-- The keyed port query carries a literal port head in every source frame. -/
theorem query_head (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    HeadIn portHeads (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) :=
  HeadIn.of_stemIn
    (StemIn.append (port_stem p k (inPort role) (inPort_ne_launch role))
      (Tile.Construction.Frames.Frozen.suffix f))

/-! ## The DELAY deposit boundary spellings -/

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
theorem boundary_non_gate (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  have tagged : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

private theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

private theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every genuine DELAY label except the two literal gate/excursion cases
carries the mode marker. -/
private theorem mode_marker (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

private theorem gate_receiving (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

private theorem tildeFrame (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- No DELAY deposit boundary label is the nonlaunch keyed port query. -/
theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu, q, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_receiving mu q))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (port_recv p k role)) equal).2
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (bases ▸ gateBase_endsBr mu q)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu,q,same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q key i, g = .excursion mu q key i
  · obtain ⟨mu,q,key,i,rfl⟩ := excursion
    exact noV_ne "UNUSED-EXCURSION-LABEL" (by decide) j p k role f equal
  have nonexcursion : ∀ mu q key i, g ≠ .excursion mu q key i := by
    intro mu q key i same; exact excursion ⟨mu,q,key,i,same⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  exact tildeFrame _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
    (inPort_ne_launch role)) f (equal ▸ has)

/-- No DELAY component face is the nonlaunch keyed port query. -/
theorem dly_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g j p k role f labels

/-! ## The original LIFT/COPY receiving faces -/

private theorem noV_append {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem lift_renderFinalKey_noV (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  cases k <;> decide

private theorem lift_renderStateName_noV (n : Tile.Construction.Passes.Lift.Lft1Control.StateName) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.renderStateName n) := by
  cases n with
  | q n =>
    change NoV ("LFT1.q" ++ toString n)
    exact noV_append (by decide) (Tile.Construction.Family.FReceivingCompat.nat_avoidsLV n).2
  | header => decide
  | final k =>
    change NoV ("LFT1.END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
    exact noV_append (by decide) (lift_renderFinalKey_noV k)

private theorem lift_sourceName_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  change NoV (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s))
  exact lift_renderStateName_noV (Tile.Construction.Passes.Lift.Lft1Control.stateName s)

private theorem lift_resetToken_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
  cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    rw [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h]
    exact noV_append (by decide) (lift_sourceName_noV s)
  | some k =>
    cases k <;> simp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h] <;> decide

private theorem lift_resetStart_noV (p : Parity) (s :
    Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  change NoV ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p ++
      "," ++
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]")
  exact noV_append (noV_append (noV_append (noV_append (by decide)
    (by cases p <;> decide)) (by decide)) (lift_resetToken_noV s)) (by decide)

/-- The sheared LFT-facing labels end in the closing bracket. -/
private theorem shearLabel_endsBr (c : String) (n : Nat) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
        (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c n) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_br

/-- No LIFT1 component face is the nonlaunch keyed port query. -/
theorem lift1_port_face_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock)
    (e : Direction 3) :
    t e ≠ some (Tile.Construction.Travel.J.portSpell p k (inPort role)) := by
  intro ha
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented t ht
  have hrec : ∃ d, Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLift
      (Tile.Construction.Travel.J.portSpell p k (inPort role)) d := by
    by_cases hie : e = i
    · exact ⟨i, hOrt.1 _ (hie ▸ ha)⟩
    · exact ⟨e.opposite, hOrt.2 e _ ha hie⟩
  obtain ⟨d, hrec⟩ := hrec
  rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
  · obtain ⟨q0, s0, b0, en0, hen0, e0, he0⟩ := hStat
    have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon q0 s0 b0 en0 hen0 e0 gamma he0
    rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker gamma hcanon with
        hL | ⟨-, q, s, hreset⟩
    · exact Tile.Construction.Family.FReceivingCompat.trv_port_noL p k (inPort role)
        (inPort_ne_launch role)
        (heq ▸ hL)
    · apply lift_resetStart_noV q s
      rw [← hreset, heq]
      exact trv_port_hasV p k (inPort role) (inPort_ne_launch role)
  · exact Tile.Construction.Family.FReceivingCompat.trv_port_noL p k (inPort role)
      (inPort_ne_launch role)
      (heq ▸ Tile.Construction.Family.FReceivingCompat.lft_route_hasL q c l
        (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hRt))

/-- No COPY component face at the role input is the nonlaunch keyed port query. -/
private theorem copy_port_face_ne (p : Parity) (k : Key) (role : Role)
    (q : Parity) (j0 : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (bits : List Bool) (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu bits) :
    m.2 (inR role) ≠ some (Tile.Construction.Travel.J.portSpell p k (inPort role)) := by
  intro hface
  have hgood := Tile.Construction.Passes.Lift.LftTravelReceiver.shearMoves_faceGood
    (Tile.Construction.Passes.Lift.CopyFamily.orderedPass q j0 mu bits) m hm
  rcases hgood (inR role) (Tile.Construction.Travel.J.portSpell p k (inPort role)) hface with
    ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (hshear ▸ shearLabel_endsBr c n)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  · rw [← hTx] at hface0
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.orderedPass_labels q j0 mu bits x.1 x.2
        hx
      (inR role) (Tile.Construction.Travel.J.portSpell p k (inPort role)) hface0 with
          htilde | ⟨hezp, hnext⟩
    · exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
        (inPort_ne_launch role) htilde
    · by_cases hz : j0.val = 0
      · have ht : '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch q j0 mu).toList := by
          unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
          rw [if_pos hz]
          unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
          exact marker_bare _ _
        exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
          (inPort_ne_launch role) (hnext.symm ▸ ht)
      · have hn : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch q j0 mu =
            Tile.Construction.Travel.TrvRoute.trvLaunch q.flip (if mu then .T else .D) := by
          unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
          rw [if_neg hz]
        exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr
          (hnext.symm ▸ hn ▸ Tile.Construction.Travel.TrvStationOrient.northPort_endsBr
              (.lo q.flip _ 3))
          (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role)
              (inPort_ne_launch role))

/-- Exact original LFT/COPY keyed-port receiving-face exclusion; both frames
are arbitrary. -/
theorem lft_travel_port_receiver_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  have hRecv : RecvDir (Tile.Construction.Travel.J.portSpell p k (inPort role)) (inR role) :=
    port_recv p k role
  have hFS : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Travel.J.portSpell p k (inPort role)) := recvDir_fs hRecv
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R :=
        Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft)
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_port_face_ne p k role t ht (inR role) ha
  · obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    obtain ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).length := idx.isLt
    have hm : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi) ∈
        Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v) :=
      List.getElem_mem hi
    have htile : (((Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_port_face_ne p k role q j0 mu (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n
        u v) _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T (inR role)) htile).trans ha)

/-! ## The family-local inverse on the whole frame-zero stock -/

/-- Original membership, orientation and spelling determine the complete
actual role tile in the queried frame. -/
theorem native (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    Tile.Construction.Frames.Frozen.tile j t = Tile.Construction.Frames.Frozen.tile f
        (roleTile p k role) :=
  Tile.Construction.Travel.TrvRouteInverse.travel_role_inverse p k role t ht f j face

/-- The whole frame-`j` F component: the query tile is the actual role tile. -/
theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4)
    (face : t (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    t = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact native p k role u hu f j face
  · exact (dly_ne j t ht p k role f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_travel_port_receiver_ne p k role u hu f j face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne p k role u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_ne p k role u hu f j face).elim

#check @port_recv
#print axioms port_recv
#check @trv_port_hasV
#print axioms trv_port_hasV
#check @frameNoV
#print axioms frameNoV
#check @noV_ne
#print axioms noV_ne
#check @tdm_ne
#print axioms tdm_ne
#check @tdn_ne
#print axioms tdn_ne
#check @gateBase_endsBr
#print axioms gateBase_endsBr
#check @port_stem
#print axioms port_stem
#check @query_head
#print axioms query_head
#check @boundary_ne
#print axioms boundary_ne
#check @dly_ne
#print axioms dly_ne
#check @lift1_port_face_ne
#print axioms lift1_port_face_ne
#check @lft_travel_port_receiver_ne
#print axioms lft_travel_port_receiver_ne
#check @native
#print axioms native
#check @f_receiver
#print axioms f_receiver

/-! ## The remaining old-inventory families -/

open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

/-- Every fresh deposit spelling starts with a literal bang block. -/
private theorem fresh_head (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    StemIn ["!"] (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame, ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply StemIn.append
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') := by
    unfold Tile.Construction.Passes.Delay.DepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList
        (['!'] ++ List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

/-- Every non-F, non-Q6D/Q6E/Z10B old family has a literal stem grammar whose
stems are prefix-incomparable with the nine keyed port heads. -/
theorem regular_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  have grammar : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a portHeads := by
    cases family with
    | bgate j => exact ⟨_, bgate_grammar j, by stem_sep⟩
    | bgateSide side j => exact ⟨_, bgateSide_grammar side j, by stem_sep⟩
    | cbp side => exact ⟨_, cbp_grammar side, by stem_sep⟩
    | cdprime j => exact ⟨_, cdprime_grammar j, by stem_sep⟩
    | drp j => exact ⟨_, Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j, by stem_sep⟩
    | f j => exact (nonF j rfl).elim
    | fan side => exact ⟨_, fan_grammar side, by stem_sep⟩
    | fup side => exact ⟨_, fup_grammar side, by stem_sep⟩
    | leg j => exact ⟨_, leg_grammar j, by stem_sep⟩
    | originGate j => exact ⟨_, originGate_grammar j, by stem_sep⟩
    | originProbeRace j => exact ⟨_, originProbeRace_grammar j, by stem_sep⟩
    | originRetCd j => exact ⟨_, originRetCd_grammar j, by stem_sep⟩
    | originSeal j => exact ⟨_, originSeal_grammar j, by stem_sep⟩
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact ⟨_, q6eStitch_grammar j, by stem_sep⟩
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact ⟨_, race55_grammar j, by stem_sep⟩
    | ret j => exact ⟨_, ret_grammar j, by stem_sep⟩
    | retSide side j => exact ⟨_, retSide_grammar side j, by stem_sep⟩
    | seed => exact ⟨_, seed_grammar, by stem_sep⟩
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal)
    (query_head p k role f)

/-- Nothing in the Q6D landing family is the nonlaunch keyed port query. -/
theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ equal
  obtain ⟨q,source⟩ := source
  rcases source with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    exact noV_ne _ (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_label_noV _)
      j p k role f render.symm

/-- Nothing in the Q6E family is the nonlaunch keyed port query. -/
theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨u,hu,d,a,source,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _
      equal
  obtain ⟨index,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  exact noV_ne a (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6e_base_noV index d
      a source)
    j p k role f render.symm

/-- Nothing in the Z10B family is the nonlaunch keyed port query. -/
theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i
      e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
          (by stem_sep)
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.seed_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Seed.family i) _
            a hi).append
        (Tile.Construction.Frames.Frozen.suffix j)) query
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
          (by stem_sep)
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.drop_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Drop.family i) _
            a hi).append
        (Tile.Construction.Frames.Frozen.suffix j)) query
  · exact noV_ne a (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_core_noV i _ a
      hi)
      j p k role f render

/-- Every non-F old family face is excluded at the nonlaunch keyed port query. -/
theorem nonF_ne (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  by_cases hd : ∃ j, family = .q6d j
  · obtain ⟨j,rfl⟩ := hd
    exact q6d_ne j t owned e p k role f
  by_cases he : ∃ j, family = .q6e j
  · obtain ⟨j,rfl⟩ := he
    exact q6e_ne j t owned e p k role f
  by_cases hz : ∃ j, family = .z10b j
  · obtain ⟨j,rfl⟩ := hz
    exact z10_ne j t owned e p k role f
  exact regular_ne family nonF (fun j h => hd ⟨j,h⟩) (fun j h => he ⟨j,h⟩)
    (fun j h => hz ⟨j,h⟩) t owned e p k role f

/-- No fresh deposit tile is the nonlaunch keyed port query. -/
theorem new_ne (t : PhysicalTile 3 String) (owned : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro equal
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    reset | fresh | final
  · exact boundary_ne _ j p k role f reset.2.2.symm
  · obtain ⟨n,spelling⟩ := fresh
    have query := query_head p k role f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by stem_sep) (fresh_head _ j) query
  · obtain ⟨d,label,final,direction,spelling⟩ := final
    exact boundary_ne label j p k role f spelling.symm

/-- No seam fork tile is the nonlaunch keyed port query. -/
theorem seam_ne (j : Fin 4) (q : Bool) (p : Parity) (k : Key) (role : Role)
    (f : Fin 4) : Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  by_cases output : rot f (inR role) =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := query_head p k role f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by stem_sep)
      (seam_grammar (j+2) q) query
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact nonF_ne (.z10b j) (by intro j h; cases h) _ old _ p k role f face

/-- **The whole-star keyed-role inverse.**  A whole-stock tile that carries the
actual nonlaunch port spelling on the role input face *is* the actual role tile
in the queried frame. -/
theorem star_role (p : Parity) (k : Key) (role : Role) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    u = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old,surviving⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,surviving⟩ | ⟨j,q,side,rfl⟩
    · obtain ⟨family,source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j,rfl⟩ := isF
        exact f_receiver j u source p k role f face
      · exact (nonF_ne family (fun j equal => isF ⟨j,equal⟩) u source _ p k role f face).elim
    · exact (seam_ne j q p k role f face).elim
  · exact (new_ne u fresh p k role f face).elim

#check @regular_ne
#print axioms regular_ne
#check @q6d_ne
#print axioms q6d_ne
#check @q6e_ne
#print axioms q6e_ne
#check @z10_ne
#print axioms z10_ne
#check @nonF_ne
#print axioms nonF_ne
#check @new_ne
#print axioms new_ne
#check @seam_ne
#print axioms seam_ne
#check @star_role
#print axioms star_role

/-! ## Whole-stock first-station receivers at the actual terminal launch -/

/-- The literal DELAY North-LO3 boundary spelling is the framed launch label. -/
theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f =
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

/-- Whole-stock first TRAVEL reader at the actual TRAVEL launch label. -/
theorem star_first_trv (f : Fin 4) (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu))) :
    u = Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.initial
          mu) false .lu) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.trvLaunch p
          mu))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  cases mu with
  | D =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 false =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .D := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip false]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [Bool.false_eq_true, if_false]
    cases p <;> rfl
  | T =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 true =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .T := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip true]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [if_true]
    cases p <;> rfl

/-- Whole-stock first DELAY reader at the actual DELAY launch label. -/
theorem star_first_dly (f : Fin 4) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  rw [← boundary_lo3_frame mu p Tile.Construction.Passes.Delay.Control.initial f] at mem
  rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre mu p
      Tile.Construction.Passes.Delay.Control.initial f] at mem
  exact Finset.mem_singleton.mp mem

/-- Whole-stock first TDM station tile at the actual TDM LO3 launch label. -/
theorem star_first_tdm (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (member : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (input : en.ind = zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
        mu p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    rw [input]
    exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
      en)) =
      Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [input]
    fin_cases f <;> rfl
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station u stock j mu p
      b en member f
  rw [direction, query]
  exact face

/-- Whole-stock first TDN station tile at the actual TDN LO3 label. -/
theorem star_first_tdn (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j q 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3
        j q) :=
  Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 j q f u hu face


/-! ## The reference route's actual last tile -/

/-- The actual terminal tile of the original keyed route: the `head 50`
source face, relabelled by the actual port spelling. -/
theorem trvRoute_last (p : Parity) (k : Key) (m : Nat) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a ∧
      a.1 = pos (-1) 18 0 ∧ a.2 = roleTile p k (.head 50) := by
  obtain ⟨front, hbody⟩ := Tile.Construction.Dispatch.ReturnRegistration.phase_body_suffix m
  have hlastBody : (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast? =
      some (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)) := by
    rw [hbody, List.getLast?_append]
    simp
  have hneBody : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m ≠ [] := by
    intro hz
    rw [hz] at hlastBody
    cases hlastBody
  have hmap : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
          Tile.Construction.Travel.J.portRL)).getLast? =
      some (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
        (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) := by
    rw [List.getLast?_map, hlastBody]
    rfl
  have hout : (Tile.Construction.Travel.J.outRouteRL m).getLast? =
      some (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
        (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) := by
    unfold Tile.Construction.Travel.J.outRouteRL
    rw [← List.singleton_append, List.getLast?_append, hmap]
    rfl
  refine ⟨(pos (-1) 18 0, roleTile p k (.head 50)), ?_, rfl, rfl⟩
  unfold Tile.Construction.Travel.J.trvRoute
  rw [List.getLast?_map, hout]
  apply congrArg some
  apply Prod.ext
  · rfl
  · show Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Travel.J.portRL
          (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))) =
      Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.portSpell p k)
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50))
    rw [Tile.Construction.Passes.Lift.Lift1J.relabel_relabel]
    rfl

private theorem rot_zm' (f : Fin 4) : rot f zm = zm := by fin_cases f <;> rfl

private theorem rot_zp' (f : Fin 4) : rot f zp = zp := by fin_cases f <;> rfl

/-- Every labelled face of the actual terminal route tile is its input `zm`
or its launch `zp`; the reference route omits the reference LU. -/
theorem route_last_faces (p : Parity) (k : Key) (turn : Fin 4)
    (e : Direction 3) (L : String)
    (face : Tile.Construction.Frames.Frozen.tile turn (roleTile p k (.head 50)) e = some L) :
    e = zm ∨ e = zp := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨pi, hpi, -⟩ := Option.map_eq_some_iff.mp face
  change (Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        turn.val)).symm e)).map (Tile.Construction.Travel.J.portSpell p k) =
      some pi at hpi
  obtain ⟨pi0, hpi0, -⟩ := Option.map_eq_some_iff.mp hpi
  rw [Tile.Construction.Passes.Cbp.FupLaunch.head50_faces] at hpi0
  by_cases h1 : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm e =
      Tile.Construction.Passes.Cbp.FupLaunch.zm
  · left
    have h2 := congrArg (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow turn.val)) h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2.trans (rot_zm' turn)
  · rw [if_neg h1] at hpi0
    by_cases h2 : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow turn.val)).symm e =
        Tile.Construction.Passes.Cbp.FupLaunch.zp
    · right
      have h3 := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) h2
      rw [Equiv.apply_symm_apply] at h3
      exact h3.trans (rot_zp' turn)
    · rw [if_neg h2] at hpi0
      exact absurd hpi0 (by simp)

#check @boundary_lo3_frame
#print axioms boundary_lo3_frame
#check @star_first_trv
#print axioms star_first_trv
#check @star_first_dly
#print axioms star_first_dly
#check @star_first_tdm
#print axioms star_first_tdm
#check @star_first_tdn
#print axioms star_first_tdn
/-! ## The original first-station constructions -/

/-- Source-side last-index data of the original route occurrence. -/
theorem source_last (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).getLast? = some a ∧
      r.position = r.frame.place a.1 ∧
      r.tile = Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn a.2 := by
  have hget : (r.source.moves r.frame.turn).getLast? = some r.localMove := by
    rw [List.getLast?_eq_getElem?,
      show (r.source.moves r.frame.turn).length - 1 = r.index.val from by omega,
      List.getElem?_eq_getElem r.index.isLt]
    rfl
  have hmoves : r.source.moves r.frame.turn =
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn
                    m.2)) := by
    rw [source]
    rfl
  rw [hmoves, List.getLast?_map] at hget
  cases hraw : (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).getLast? with
  | none => rw [hraw] at hget; cases hget
  | some a =>
    rw [hraw, Option.map_some, Option.some.injEq] at hget
    refine ⟨a, rfl, ?_, ?_⟩
    · change r.frame.place r.localMove.1 = r.frame.place a.1
      rw [← hget]
    · change r.localMove.2 = Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn a.2
      rw [← hget]

/-- The actual first TRAVEL station of the keyed handoff. -/
theorem first_trv_target (word : WordVersion) (p : Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .travel p mu⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
              (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.travelStation word p mu column
  have head : (piece.moves f.turn).head? = some
      (pos (-1) 1 1, Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map,
      Tile.Construction.Arm.Parents.Travel.station_head, Option.map_some]
    change some (Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 1),
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
        (Engine.stateAt (.travel mu) word.bits 0) (word.bits[0]'positive) .lu)) = _
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
    have zero : pos (32 * ((0 : ℕ) : ℤ)) 0 0 = (0 : Position 3) := by
      funext axis
      fin_cases axis <;> rfl
    rw [zero]
    simp only [Position.translate, zero_add]
    rfl
  have length : 0 < (piece.moves f.turn).length := by
    cases shape : piece.moves f.turn with
    | nil => rw [shape] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref, parent, piece, f, trivial,
    List.ne_nil_of_length_pos positive, ⟨0,length⟩, none, rfl⟩
  have move : after.localMove = (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    change (piece.moves f.turn)[0]'length = _
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, move, ?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0) = pos (-1) 1 0
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
  have zero : pos (32 * ((0 : ℕ) : ℤ)) 0 0 = (0 : Position 3) := by
    funext axis
    fin_cases axis <;> rfl
  rw [zero]
  funext axis
  fin_cases axis <;> rfl

/-- The reference route's last two cells are the two head cells. -/
theorem trvRoute_suffix (p : Parity) (k : Key) (m : Nat) :
    ∃ front : List (Position 3 × PhysicalTile 3 String),
      Tile.Construction.Travel.J.trvRoute p k m = front ++
        [Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
            (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
           (pos (-1) 18 (-1), Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 49))),
         Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
             (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
           (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)))] := by
  obtain ⟨front0, hbody⟩ := Tile.Construction.Dispatch.ReturnRegistration.phase_body_suffix m
  refine ⟨Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m), Tile.Construction.Travel.J.tail0RL) ::
    front0.map (fun x => Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Travel.J.spellRL p k)
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL x)), ?_⟩
  unfold Tile.Construction.Travel.J.trvRoute Tile.Construction.Travel.J.outRouteRL
  rw [hbody, List.map_cons, List.map_map, List.map_append]
  rw [List.cons_append]
  rfl

/-- The last two entries of a suffix-shaped list, at any last index. -/
private theorem last_two {α : Type} (xs pre : List α) (a b : α)
    (shape : xs = pre ++ [a, b]) (i : Fin xs.length)
    (last : i.val + 1 = xs.length) :
    0 < i.val ∧ xs.get i = b ∧
      xs.get ⟨i.val - 1, by have := i.isLt; omega⟩ = a := by
  have hlen : xs.length = pre.length + 2 := by
    simp only [shape, List.length_append, List.length_cons, List.length_nil]
  have read (j : Nat) : xs[j]? = (pre ++ [a, b])[j]? :=
    congrArg (fun ys : List α => ys[j]?) shape
  have first : xs[i.val - 1]? = some a := by
    rw [read (i.val - 1), List.getElem?_append_right (by omega)]
    rw [show i.val - 1 - pre.length = 0 by omega]
    rfl
  have second : xs[i.val]? = some b := by
    rw [read i.val, List.getElem?_append_right (by omega)]
    rw [show i.val - pre.length = 1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at second
  rw [List.getElem?_eq_getElem (by omega)] at first
  exact ⟨by omega, Option.some.inj second, Option.some.inj first⟩

/-- The actual occurrence's move list ends in the two head cells. -/
theorem source_suffix (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live) :
    ∃ (front : List (Position 3 × PhysicalTile 3 String))
      (tx ty : PhysicalTile 3 String),
      r.source.moves r.frame.turn = front ++ [(pos (-1) 18 (-1), tx), (pos (-1) 18 0, ty)] := by
  obtain ⟨front0, hfront⟩ := trvRoute_suffix p k (word.bits.length-1)
  let ex : Position 3 × PhysicalTile 3 String :=
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
      (pos (-1) 18 (-1), Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 49)))
  let ey : Position 3 × PhysicalTile 3 String :=
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (Tile.Construction.Travel.J.spellRL p k)
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove Tile.Construction.Travel.J.portRL
      (pos (-1) 18 0, Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50)))
  refine ⟨front0.map (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile
                                  r.frame.turn m.2)),
    Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn ex.2,
    Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn ey.2, ?_⟩
  have hmoves : r.source.moves r.frame.turn =
      (Tile.Construction.Travel.J.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, Tile.Construction.Passes.Out.OutgoingSource.plainTile r.frame.turn
                    m.2)) := by
    rw [source]
    rfl
  rw [hmoves, hfront, List.map_append, List.map_cons]
  simp only [List.map_cons, List.map_nil, ex, ey, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The actual terminal route occurrence sits on the second head cell and its
declared predecessor is the first one. -/
theorem source_last_positions (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove.1 = pos (-1) 18 0 ∧
      r.predecessorPosition = r.frame.place (pos (-1) 18 (-1)) := by
  obtain ⟨front, tx, ty, hsuffix⟩ := source_suffix r word p mode k live source
  obtain ⟨hnonzero, hlastMove, hpredMove⟩ := last_two (r.source.moves r.frame.turn) front
    ((pos (-1) 18 (-1)), tx) ((pos (-1) 18 0), ty) hsuffix r.index last
  constructor
  · rw [show r.localMove = (r.source.moves r.frame.turn).get r.index from rfl, hlastMove]
  · change r.frame.place r.predecessorLocal = r.frame.place (pos (-1) 18 (-1))
    rw [Occurrence.predecessorLocal, dif_neg (by omega)]
    rw [show (r.source.moves r.frame.turn)[r.index.val - 1]'_
        = (r.source.moves r.frame.turn).get
          ⟨r.index.val - 1, by have := r.index.isLt; omega⟩ from rfl, hpredMove]

/-! ## The original terminal receiver -/

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Shared successor assembly for the actual first station of the next
component: only its frame, index, parent, first move and received face enter. -/
private theorem terminal_successor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode) (k : Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (after : Occurrence)
    (hframe : after.frame = r.frame.shift (pos 0 17 0))
    (hindex : after.index.val = 0) (hchoice : after.choice = none)
    (hparent : after.parent = r.ref)
    (hmove : after.localMove.1 = pos (-1) 1 1)
    (hpred : after.predecessorLocal = pos (-1) 1 0)
    (hand : r.source.handoff r.frame = some (.outgoing after.source.context after.frame))
    (rpos : r.position = r.frame.place (pos (-1) 18 0))
    (lab : String) (hchild : after.tile zm = some lab)
    (hparentface : r.tile zm.opposite = some lab) :
    SourceSuccessor r after ∧ after.position = nbr r.position zp := by
  have hturn : after.frame.turn = r.frame.turn := by rw [hframe]; rfl
  have afterPos : after.position = nbr r.position zp := by
    change after.frame.place after.localMove.1 = _
    rw [hmove, hframe, Tile.Construction.Tower.PredSeams.frame_shift_place, rpos,
      ← Tile.Construction.Travel.HandoffSeams.turn_zp r.frame.turn,
          Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterPred : after.predecessorPosition = r.position := by
    change after.frame.place after.predecessorLocal = _
    rw [hpred, hframe, Tile.Construction.Tower.PredSeams.frame_shift_place, rpos]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterInput : after.inputFace = zm := by
    change after.frame.direction
      (Tile.Construction.Select.Select.routeDirection after.localMove.1 after.predecessorLocal) = _
    rw [hmove, hpred]
    have hdir : Tile.Construction.Select.Select.routeDirection (pos (-1) 1 1) (pos (-1) 1 0) =
        zm := by
      decide +kernel
    rw [hdir, hframe]
    exact Tile.Construction.Travel.HandoffSeams.turn_zm r.frame.turn
  refine ⟨⟨?_, hparent, afterPred.symm, ?_, ?_⟩, afterPos⟩
  · exact SourceGraph.handoff r after hand last hindex hchoice
  · rw [afterInput, afterPos]
    exact nbr_nbr_opposite _ _
  · refine ⟨lab, ?_, ?_⟩
    · rw [afterInput]; exact hchild
    · rw [afterInput]; exact hparentface

/-- The TDN station LU tile is the receiver's `firstLO3` tile, for every read bit. -/
theorem tdn_lu_first (j : Tile.Construction.Passes.Tdn.Core.Pass) (q b : Bool) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN j q b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q := by
  funext e
  simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,
      Tile.Construction.Passes.Lift.Lift1J.readerTileL, Tile.Construction.Passes.Tdm.North.tile2,
    Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3]
  split_ifs <;> rfl

attribute [local irreducible] SourcePiece.moves

/-- The actual first TDN station of the keyed handoff. -/
theorem first_tdn_target' (word : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .tdn j q⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
            (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.tdnStation word j q column
  have origin : columnOrigin word.bits.length 0 = pos 0 0 0 := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive]
    funext axis
    fin_cases axis <;> rfl
  have head : (piece.moves f.turn).head? = some (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map, List.map_map]
    rw [show (word.bits[column.val]'column.isLt) = (word.bits[0]'positive) from rfl,
      Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head]
    simp only [Option.map_some, Function.comp_apply, column, origin,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, tdn_lu_first]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  have length : 0 < (piece.moves f.turn).length := by
    cases shape : piece.moves f.turn with
    | nil => rw [shape] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref, parent, piece, f, trivial,
    List.ne_nil_of_length_pos positive, ⟨0,length⟩, none, rfl⟩
  have move : after.localMove = (pos (-1) 1 1,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile f.turn
          (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q)) := by
    change (piece.moves f.turn)[0]'length = _
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, move, ?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0) = pos (-1) 1 0
  rw [origin]
  funext axis
  fin_cases axis <;> rfl

#check @first_tdn_target'
#print axioms first_tdn_target'

/-- **The original terminal receiver of the TRAVEL route.**  The last route
move hands to the first station of the next component chosen by the actual
terminal key, with its full word, parity, frame and reader tile. -/
theorem raw_trv_route_terminal {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits ≠ [] := by
    simpa only [source, SourcePiece.context] using r.nonemptyWord
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  let f' : NativeFrame := r.frame.shift (pos 0 17 0)
  let w' : WordVersion := word.write (SourcePiece.travelRoute word p mode k live).output
  have hbits : w'.bits.length = word.bits.length := by
    change (Engine.output (.travel mode) word.bits).length = word.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  obtain ⟨hhand, -, hhead, hlink⟩ :=
    Tile.Construction.Travel.HandoffSeams.travel_next_seam_fixed word p mode k live r.frame hL
  obtain ⟨aRaw, haRaw, rposA, rtileA⟩ := source_last r word p mode k live source last
  obtain ⟨aRaw', haRaw', hposA, htileA⟩ := trvRoute_last p k (word.bits.length-1)
  have hsame : aRaw = aRaw' := Option.some.inj (haRaw.symm.trans haRaw')
  rw [hsame] at rposA rtileA
  have rpos : r.position = r.frame.place (pos (-1) 18 0) := by rw [rposA, hposA]
  have rtileEq : r.tile = Tile.Construction.Frames.Frozen.tile r.frame.turn
      (roleTile p k (.head 50)) := by
    rw [rtileA, htileA, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  have launchFace : r.tile zp = some (Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    rw [rtileA, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
        Tile.Construction.Frames.Frozen.tile_apply,
      show (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm zp = zp from by
        generalize r.frame.turn = t
        fin_cases t <;> rfl,
      (Tile.Construction.Travel.HandoffSeams.reference_forces_zp p k (word.bits.length-1) aRaw'
          haRaw').2,
      Option.map_some]
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile e at positive
  obtain ⟨lab, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have eCase : e = zm ∨ e = zp := by
    refine route_last_faces p k r.frame.turn e lab ?_
    rw [← rtileEq]
    exact parentFace
  have eZp : e = zp := by
    rcases eCase with h | h
    · exfalso
      obtain ⟨-, hpredPos⟩ := source_last_positions r word p mode k live source last
      apply fresh
      rw [position, h]
      have hpc : nbr r.position zm = r.predecessorPosition := by
        rw [hpredPos, rpos, ← Tile.Construction.Travel.HandoffSeams.turn_zm r.frame.turn,
          Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        funext axis
        fin_cases axis <;> rfl
      rw [hpc]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    · exact h
  have positionZp : (history.placement c).position = nbr r.position zp := by
    rw [position, eZp]
  have labEq : lab = Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
    rw [eZp] at parentFace
    exact Option.some.inj (parentFace.symm.trans launchFace)
  have childFaceZm : (history.placement c).tile zm =
      some (Tile.Construction.Frames.Frozen.label r.frame.turn
          (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    show (history.placement c).tile zp.opposite = _
    rw [eZp] at childFace
    rw [childFace, labEq]
  have parentFaceZp : r.tile zm.opposite = some (Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
    show r.tile zp = _
    exact launchFace
  cases k with
  | contD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.contD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.nextD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | contT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.contT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.nextT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayD =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
        (⟨w', f', Tile.Construction.Travel.TrvRoute.delayMode .D, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.delayD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile =
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .D) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      refine star_first_dly f'.turn p.flip (Tile.Construction.Travel.TrvRoute.delayMode .D)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .D) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.delayD live source last after hframe hidx hchoice
          hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayT =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
        (⟨w', f', Tile.Construction.Travel.TrvRoute.delayMode .T, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.delayT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile =
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .T) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      refine star_first_dly f'.turn p.flip (Tile.Construction.Travel.TrvRoute.delayMode .T)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        f'.turn
        (Tile.Construction.Passes.Delay.Driver.luTile
            (Tile.Construction.Travel.TrvRoute.delayMode .T) p.flip
          Tile.Construction.Passes.Delay.Control.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.delayT live source last after hframe hidx hchoice
          hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmD =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target w' 0
        (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool f' (.birth (history.rank c))
            r.ref hL'
    have hbool : Tile.Construction.Travel.TrvRoute.boolParity p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.tdmD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
          Tile.Construction.Travel.TrvKey.Mode.D = _
      unfold Tile.Construction.Travel.TrvRoute.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : Tile.Construction.Passes.Tdm.Core.Pass =>
        Tile.Construction.Passes.Tdm.North.lo q (Tile.Construction.Travel.TrvRoute.tdmMode
            Tile.Construction.Travel.TrvKey.Mode.D)
          (Tile.Construction.Passes.Delay.Control.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdmD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmT =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target w' 0
        (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool f' (.birth (history.rank c))
            r.ref hL'
    have hbool : Tile.Construction.Travel.TrvRoute.boolParity p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hctx : after.source.context =
        Tile.Construction.Travel.HandoffSeams.actualNextCtx w' p
            Tile.Construction.Travel.TrvKey.Key.tdmT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
          Tile.Construction.Travel.TrvKey.Mode.T = _
      unfold Tile.Construction.Travel.TrvRoute.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : Tile.Construction.Passes.Tdm.Core.Pass =>
        Tile.Construction.Passes.Tdm.North.lo q (Tile.Construction.Travel.TrvRoute.tdmMode
            Tile.Construction.Travel.TrvKey.Mode.T)
          (Tile.Construction.Passes.Delay.Control.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdm.StationRef.strTileM 0
            (Tile.Construction.Travel.TrvRoute.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdmT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn0 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 0 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 0 p.flip.toBool) := by
      refine star_first_tdn 0 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 1 =
          Tile.Construction.Passes.Tdn.Core.lo 0 p.flip.toBool 3
      rw [show (1 : Nat) = (0 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (0 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 0 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn0 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn1 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 3 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 3 p.flip.toBool) := by
      refine star_first_tdn 3 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 4 =
          Tile.Construction.Passes.Tdn.Core.lo 3 p.flip.toBool 3
      rw [show (4 : Nat) = (3 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (3 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 3 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn1 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn3 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 9 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
        cases p <;> rfl
    have hrecv : (history.placement c).tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 9 p.flip.toBool) := by
      refine star_first_tdn 9 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (Tile.Construction.Frames.Frozen.label r.frame.turn)
      show Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 10 =
          Tile.Construction.Passes.Tdn.Core.lo 9 p.flip.toBool 3
      rw [show (10 : Nat) = (9 : Tile.Construction.Passes.Tdn.Core.Pass).val + 1 from rfl,
        Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip
            (9 : Tile.Construction.Passes.Tdn.Core.Pass), hparB]
    have hafterTile : after.tile = Tile.Construction.Frames.Frozen.tile f'.turn
        (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 9 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode Tile.Construction.Travel.TrvKey.Key.tdn3 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩

#check @raw_trv_route_terminal
#print axioms raw_trv_route_terminal

#check @tdn_lu_first
#print axioms tdn_lu_first

#check @trvRoute_suffix
#print axioms trvRoute_suffix
#check @source_suffix
#print axioms source_suffix

#check @source_last
#print axioms source_last
#check @first_trv_target
#print axioms first_trv_target

#check @trvRoute_last
#print axioms trvRoute_last
#check @route_last_faces
#print axioms route_last_faces

/-! ## The requested endpoint -/

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Travel.TrvRouteRegistration (raw_serial_receiver)

/-- Complete original TRAVEL-route source registration: every serial move
retains its actual registered source and every terminal move retains its
actual full first station of the key-selected next component. -/
theorem raw_trv_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (k : Key) (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live) :
    Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c hc) := by
  have finish (after : Occurrence) (successor : SourceSuccessor r after)
      (ref : after.ref=.birth (history.rank c)) (parentEq : after.parent=r.ref)
      (none : after.choice=none)
      (node : ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile)) : Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
            hc) := by
    have binding := (Tile.Construction.Tower.BirthStep.prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (Tile.Construction.Tower.BirthStep.prevOf T c hc) parent
        (.outgoing after)
      node.symm (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_
          ?_ ?_
    · change after.parent=.birth (history.rank a)
      exact parentEq.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.outgoing r after successor
    · intro d hd
      cases hd
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · obtain ⟨after, role, successor, ref, parentEq, none, position, tile, stock, face⟩ :=
      Tile.Construction.Travel.TrvRouteRegistration.raw_serial_receiver T c hc a ha parent r
          registered
        word p mode k live source more
    have received := star_role p k role (history.placement c).tile stock r.frame.turn face
    exact finish after successor ref parentEq none
      (Prod.ext position (received.trans tile.symm))
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have bound := r.index.isLt
      omega
    obtain ⟨after, successor, ref, parentEq, none, node⟩ :=
      raw_trv_route_terminal T c hc a ha parent r registered word p mode k live source last
    exact finish after successor ref parentEq none node

#check @raw_trv_route_admitted
#print axioms raw_trv_route_admitted

end Tile.Construction.Travel.TrvRouteAdmitted
