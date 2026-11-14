/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTrvRouteRegistration
import Tile.Section4.Round3.R5StarTrvRouteInverse
import Tile.Section4.Round3.R5StarLftCopyReceiver
import Tile.Section4.Round3.R5StarDelayTailRegistration
import Tile.Section4.Round3.R5StarDispatchReturnRegistration
import Tile.Section4.Round3.R5StarTravelHandoffSeams
import Tile.Section4.Round3.R5StarCbpFupLaunch

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)
open Tile.Section4.U4
open Tile.Section4.U4.TravelTrvR5Control (State written)
open Tile.Section4.Round3.R5TravelJ (GLab entsT tag dirG spellG allShapesT)
open Tile.Section4.Round3.R5Lift1J (Ent relabel inLab inOK inFace_some)
open Tile.Section4.Round3.R5StarTrvStationOrient (strTile strTile_eq face_canon rot)
open Tile.Section4.Round3.R5StarTrvLabelDir (RecvDir station_class station_endsBr char7_eq rst_c7)
open Tile.Section4.Round3.R5StarTrvComponentOrient (roleTile tail0Tile inR inPort role_in
  recvDir_fs frame_eq)
open Tile.Section4.Round3.R5StarTrvStationInverse (inPort_ne_launch)
open R5StarOutgoingSource
open OwnedCore

abbrev Parity := DelayStructuralControl.Parity
abbrev Key := TravelTrvR5Key.Key
abbrev Port := FamilySelectKeyedRouteStructural.Port
abbrev Role := FamilySelectKeyedRouteStructural.Role

/-- Every original nonlaunch TRAVEL route port spelling is its literal route base
followed by the actual `TravelTrvR5Key.keyName`. -/
theorem trv_port_keyed (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    ∃ base : String, R5TravelJ.portSpell p k pi = base ++ TravelTrvR5Key.keyName k := by
  cases pi with
  | launch => exact (hpi rfl).elim
  | tailEdge i =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.tailEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | tailFork =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.tailFork, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | resetLower ph =>
    cases ph
    · dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
        TravelTrvR5Route.lowerStart, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
      exact ⟨_, rfl⟩
    · dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
        TravelTrvR5Route.lowerStart, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
      exact ⟨_, rfl⟩
  | lowerEdge ph i =>
    cases ph
    · dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
        TravelTrvR5Route.lowerEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
      exact ⟨_, rfl⟩
    · dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
        TravelTrvR5Route.lowerEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
      exact ⟨_, rfl⟩
  | resetWestIn =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.westIn, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | westEdge i =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.westEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | resetArrive =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.westArrive, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | resetUpper =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.upperStart, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩
  | headEdge i =>
    dsimp only [R5TravelJ.portSpell, R5TravelJ.portRL, R5TravelJ.spellRL,
      TravelTrvR5Route.headEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
    exact ⟨_, rfl⟩

/-- The actual TRAVEL key name never ends in the Q6E closing bracket. -/
theorem trv_keyName_last (k : Key) :
    (TravelTrvR5Key.keyName k).toList.getLast? ≠ some ']' := by
  cases k <;> decide

/-- The actual TRAVEL key name's second-to-last character is not `e`, so it is
separated from a `#side0`-tagged Q6E label. -/
theorem trv_keyName_second (k : Key) :
    (TravelTrvR5Key.keyName k).toList.reverse[1]? ≠ some 'e' := by
  cases k <;> decide

/-! ## The actual keyed port query -/

/-- The keyed-role port is received on its own role input face. -/
theorem port_recv (p : Parity) (k : Key) (role : Role) :
    RecvDir (R5TravelJ.portSpell p k (inPort role)) (inR role) :=
  Or.inr (Or.inl ⟨p, k, inPort role, rfl, rfl⟩)

/-- Every original nonlaunch port spelling carries the key marker `V`. -/
theorem trv_port_hasV (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    'V' ∈ (R5TravelJ.portSpell p k pi).toList := by
  obtain ⟨base, hb⟩ := R5StarTrvLabelDir.port_keyed p k pi hpi
  rw [hb]
  exact R5StarFReceivingCompat.trv_keyed_hasV k base

abbrev NoV (s : String) : Prop := 'V' ∉ s.toList

/-- A physical frame suffix preserves V-freeness. -/
theorem frameNoV (a : String) (h : NoV a) (f : Fin 4) : NoV (FrozenFrames.label f a) := by
  unfold NoV at h ⊢
  fin_cases f <;>
    simp [FrozenFrames.label, FrozenFrames.suffix, String.toList_append, h] <;> decide

/-- A V-free label is never the actual keyed port query. -/
theorem noV_ne (a : String) (h : NoV a) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    FrozenFrames.label j a ≠
      FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role)) := by
  intro equal
  have has : 'V' ∈
      (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))).toList := by
    unfold FrozenFrames.label
    rw [String.toList_append]
    exact List.mem_append_left _
      (trv_port_hasV p k (inPort role) (inPort_ne_launch role))
  exact frameNoV a h j (equal.symm ▸ has)

/-! ## TDM and TDN component exclusion at the keyed port query -/

/-- The TDM/TRV receiving union keeps genuine launch aliases; its
functionality is the existing source-based cross-family agreement. -/
def TdmTrv (L : String) (d : Direction 3) : Prop :=
  R5StarTdmComponentOrient.RecvTdm L d ∨ RecvDir L d

theorem tdmTrv_functional : R5StarFOrientCore.Functional TdmTrv := by
  intro L d e h h'
  rcases h with hm | ht <;> rcases h' with hm' | ht'
  · exact R5StarTdmComponentOrient.recvTdm_functional L d e hm hm'
  · exact R5StarTdmCrossOrient.tdm_trv_agree hm ht'
  · exact (R5StarTdmCrossOrient.tdm_trv_agree hm' ht).symm
  · exact R5StarFOrientCore.trv_functional L d e ht ht'

theorem tdmTrv_safe : R5StarFOrientCore.Safe TdmTrv := by
  intro L d h
  rcases h with hm | ht
  · exact R5StarTdmComponentOrient.recvTdm_safe L d hm
  · exact R5StarFOrientCore.trv_safe L d ht

/-- No TDM component face carries a nonlaunch keyed TRAVEL port label. -/
theorem tdm_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) (f j : Fin 4) :
    FrozenFrames.tile j t (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := R5StarTdmComponentOrient.tdm_oriented t ht
  have ho : R5StarFOrientCore.OrientedBy TdmTrv t i :=
    R5StarFOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨_, _, input⟩ := R5StarTrvStationInverse.input_from_query
    tdmTrv_functional tdmTrv_safe ho _ (inR role) (Or.inr (port_recv p k role)) f j face
  exact R5StarTdmCrossOrient.trv_port_avoids p k (inPort role) (inPort_ne_launch role)
    (R5StarTdmCrossOrient.tdm_has_tilde (hi.1 _ input))

/-- No TDN component face carries a nonlaunch keyed TRAVEL port label: every
TDN label lacks the key marker `V` which the query carries. -/
theorem tdn_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) (f j : Fin 4) :
    FrozenFrames.tile j t (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  obtain ⟨_, _, input⟩ := R5StarTrvStationInverse.input_from_query
    R5StarFReceivingCompat.functional R5StarFReceivingCompat.safe
    (R5StarFReceivingCompat.tdn_mono hi) _ (inR role)
    (Or.inl (port_recv p k role)) f j face
  exact (R5StarFReceivingCompat.recvTdn_avoids (hi.1 _ input)).2
    (trv_port_hasV p k (inPort role) (inPort_ne_launch role))

/-- The actual DELAY gate base spelling ends in the closing bracket, unlike
every nonlaunch keyed port label. -/
theorem gateBase_endsBr (mu : DelayStructuralControl.Mode) (q : Parity) :
    Tile.Section4.Round3.R5StarTrvStationOrient.EndsBr
      (FamilyF0DelayTagged.gateBase mu q) := by
  unfold FamilyF0DelayTagged.gateBase
  apply R5StarTrvStationOrient.endsBr_append
  exact R5StarTrvStationOrient.endsBr_brbr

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
    StemIn portHeads (R5TravelJ.portSpell p k pi) := by
  cases pi with
  | launch => exact (hpi rfl).elim
  | tailEdge i =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.tailEdge, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | tailFork =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.tailFork, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetLower ph =>
    cases ph
    · dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
        R5TravelJ.spellRL, TravelTrvR5Route.lowerStart, TravelTrvR5Route.routeLabel,
        TravelTrvR5Route.keyed]
      simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
    · dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
        R5TravelJ.spellRL, TravelTrvR5Route.lowerStart, TravelTrvR5Route.routeLabel,
        TravelTrvR5Route.keyed]
      simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
  | lowerEdge ph i =>
    cases ph
    · dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
        R5TravelJ.spellRL, TravelTrvR5Route.lowerEdge, TravelTrvR5Route.routeLabel,
        TravelTrvR5Route.keyed]
      simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
    · dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
        R5TravelJ.spellRL, TravelTrvR5Route.lowerEdge, TravelTrvR5Route.routeLabel,
        TravelTrvR5Route.keyed]
      simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat port_stem_step
  | resetWestIn =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.westIn, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | westEdge i =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.westEdge, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetArrive =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.westArrive, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | resetUpper =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.upperStart, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step
  | headEdge i =>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.headEdge, TravelTrvR5Route.routeLabel,
      TravelTrvR5Route.keyed]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat port_stem_step

/-- The keyed port query carries a literal port head in every source frame. -/
theorem query_head (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    HeadIn portHeads (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) :=
  HeadIn.of_stemIn
    (StemIn.append (port_stem p k (inPort role) (inPort_ne_launch role))
      (FrozenFrames.suffix f))

/-! ## The DELAY deposit boundary spellings -/

open Tile.Section4.U4.DelayDepositP5Boundary in
theorem boundary_non_gate (g : DelayStructuralCore.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g j =
      FrozenFrames.label j (DelayStructuralSpelling.spell g) := by
  have tagged : FamilyF0DelayTagged.taggedSpell g =
      (DelayStructuralSpelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change FamilyF0DelayTagged.render
    ((FamilyF0DelayTagged.taggedSpell g).1,(FamilyF0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change FamilyF0DelayTagged.render (DelayStructuralSpelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, DelayDepositP5Boundary.render_eq_frame,
    DelayDepositP5Boundary.frozen_eq_frame]

private theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

private theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every genuine DELAY label except the two literal gate/excursion cases
carries the mode marker. -/
private theorem mode_marker (g : DelayStructuralCore.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (DelayStructuralSpelling.spell g).toList := by
  cases g with
  | north mu port => exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,
      DelayStructuralNorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

private theorem gate_receiving (mu : DelayStructuralControl.Mode) (q : Parity) :
    RecvDir (FamilyF0DelayTagged.gateBase mu q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (TravelTrvR5Control.initial (DelayDepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact DelayDepositTravelBoundary.initial_lo3 mu q

private theorem tildeFrame (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (FrozenFrames.label f a).toList := by
  fin_cases f <;>
    simp [FrozenFrames.label, FrozenFrames.suffix, String.toList_append, h] <;> decide

/-- No DELAY deposit boundary label is the nonlaunch keyed port query. -/
theorem boundary_ne (g : DelayStructuralCore.Label) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g j ≠
      FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role)) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu, q, rfl⟩ := gate
    rw [DelayDepositRepairLabels.boundary_gate, DelayDepositP5Boundary.render_eq_frame,
      ← DelayDepositP5Boundary.frozen_eq_frame] at equal
    have bases := (R5StarTrvComponentOrient.frame_eq
      (R5StarTrvComponentOrient.recvDir_fs (gate_receiving mu q))
      (R5StarTrvComponentOrient.recvDir_fs (port_recv p k role)) equal).2
    exact R5StarTrvLabelDir.not_endsBr_notBr (bases ▸ gateBase_endsBr mu q)
      (R5StarTrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu,q,same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q key i, g = .excursion mu q key i
  · obtain ⟨mu,q,key,i,rfl⟩ := excursion
    exact noV_ne "UNUSED-EXCURSION-LABEL" (by decide) j p k role f equal
  have nonexcursion : ∀ mu q key i, g ≠ .excursion mu q key i := by
    intro mu q key i same; exact excursion ⟨mu,q,key,i,same⟩
  have has : '~' ∈ (FrozenFrames.label j (DelayStructuralSpelling.spell g)).toList := by
    unfold FrozenFrames.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  exact tildeFrame _ (R5StarTdmCrossOrient.trv_port_avoids p k (inPort role)
    (inPort_ne_launch role)) f (equal ▸ has)

/-- No DELAY component face is the nonlaunch keyed port query. -/
theorem dly_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (DelayDepositFBoundary.dlyComponent j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem j t).mp ht
  rw [DelayDepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g j p k role f labels

/-! ## The original LIFT/COPY receiving faces -/

private theorem noV_append {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem lift_renderFinalKey_noV (k : LiftLft1R5Control.FinalKey) :
    NoV (LiftLft1R5Control.renderFinalKey k) := by
  cases k <;> decide

private theorem lift_renderStateName_noV (n : LiftLft1R5Control.StateName) :
    NoV (LiftLft1R5Control.renderStateName n) := by
  cases n with
  | q n =>
    change NoV ("LFT1.q" ++ toString n)
    exact noV_append (by decide) (R5StarFReceivingCompat.nat_avoidsLV n).2
  | header => decide
  | final k =>
    change NoV ("LFT1.END." ++ LiftLft1R5Control.renderFinalKey k)
    exact noV_append (by decide) (lift_renderFinalKey_noV k)

private theorem lift_sourceName_noV (s : LiftLft1R5Control.State) :
    NoV (LiftLft1R5Control.sourceStateName s) := by
  change NoV (LiftLft1R5Control.renderStateName (LiftLft1R5Control.stateName s))
  exact lift_renderStateName_noV (LiftLft1R5Control.stateName s)

private theorem lift_resetToken_noV (s : LiftLft1R5Control.State) :
    NoV (LiftLft1R5Spelling.resetTokenSpell s) := by
  cases h : LiftLft1R5Control.finalKey s with
  | none =>
    rw [LiftLft1R5Spelling.resetTokenSpell, h]
    exact noV_append (by decide) (lift_sourceName_noV s)
  | some k =>
    cases k <;> simp only [LiftLft1R5Spelling.resetTokenSpell, h] <;> decide

private theorem lift_resetStart_noV (p : Parity) (s : LiftLft1R5Control.State) :
    NoV (LiftLft1R5Spelling.resetStartSpell p s) := by
  change NoV ("c43-r1-reset-start[" ++ LiftLft1R5Spelling.paritySpell p ++ "," ++
    LiftLft1R5Spelling.resetTokenSpell s ++ "]")
  exact noV_append (noV_append (noV_append (noV_append (by decide)
    (by cases p <;> decide)) (by decide)) (lift_resetToken_noV s)) (by decide)

/-- The sheared LFT-facing labels end in the closing bracket. -/
private theorem shearLabel_endsBr (c : String) (n : Nat) :
    R5StarTrvStationOrient.EndsBr (LiftLft1R5Shear.shearLabel c n) := by
  unfold LiftLft1R5Shear.shearLabel
  apply R5StarTrvStationOrient.endsBr_append
  exact R5StarTrvStationOrient.endsBr_br

/-- No LIFT1 component face is the nonlaunch keyed port query. -/
theorem lift1_port_face_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftLft1R5Shear.lift1Family.stock)
    (e : Direction 3) :
    t e ≠ some (R5TravelJ.portSpell p k (inPort role)) := by
  intro ha
  obtain ⟨i, hOrt, -⟩ := R5StarLftCopyGrammar.lift1_source_oriented t ht
  have hrec : ∃ d, R5StarLftCopyGrammar.RecvLift
      (R5TravelJ.portSpell p k (inPort role)) d := by
    by_cases hie : e = i
    · exact ⟨i, hOrt.1 _ (hie ▸ ha)⟩
    · exact ⟨e.opposite, hOrt.2 e _ ha hie⟩
  obtain ⟨d, hrec⟩ := hrec
  rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
  · obtain ⟨q0, s0, b0, en0, hen0, e0, he0⟩ := hStat
    have hcanon : R5SpellFaithful2.CanonB gamma = true :=
      R5StarLft1StationOrient.face_canon q0 s0 b0 en0 hen0 e0 gamma he0
    rcases R5StarFReceivingCompat.lft_station_marker gamma hcanon with hL | ⟨-, q, s, hreset⟩
    · exact R5StarFReceivingCompat.trv_port_noL p k (inPort role) (inPort_ne_launch role)
        (heq ▸ hL)
    · apply lift_resetStart_noV q s
      rw [← hreset, heq]
      exact trv_port_hasV p k (inPort role) (inPort_ne_launch role)
  · exact R5StarFReceivingCompat.trv_port_noL p k (inPort role) (inPort_ne_launch role)
      (heq ▸ R5StarFReceivingCompat.lft_route_hasL q c l
        (R5StarLftCopyGrammar.RouteFace_shallow hRt))

/-- No COPY component face at the role input is the nonlaunch keyed port query. -/
private theorem copy_port_face_ne (p : Parity) (k : Key) (role : Role)
    (q : Parity) (j0 : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (bits : List Bool) (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ LiftCopyR5Family.shearedPass q j0 mu bits) :
    m.2 (inR role) ≠ some (R5TravelJ.portSpell p k (inPort role)) := by
  intro hface
  have hgood := R5StarLftTravelReceiver.shearMoves_faceGood
    (LiftCopyR5Family.orderedPass q j0 mu bits) m hm
  rcases hgood (inR role) (R5TravelJ.portSpell p k (inPort role)) hface with
    ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · exact R5StarTrvLabelDir.not_endsBr_notBr (hshear ▸ shearLabel_endsBr c n)
      (R5StarTrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  · rw [← hTx] at hface0
    rcases R5StarLftTravelReceiver.orderedPass_labels q j0 mu bits x.1 x.2 hx
      (inR role) (R5TravelJ.portSpell p k (inPort role)) hface0 with htilde | ⟨hezp, hnext⟩
    · exact R5StarTdmCrossOrient.trv_port_avoids p k (inPort role)
        (inPort_ne_launch role) htilde
    · by_cases hz : j0.val = 0
      · have ht : '~' ∈ (LiftCopyR5Family.nextLaunch q j0 mu).toList := by
          unfold LiftCopyR5Family.nextLaunch
          rw [if_pos hz]
          unfold LiftCopyR5Family.modeSpell
          simp only [String.toList_append, List.mem_append]
          exact Or.inl (Or.inr (by decide))
        exact R5StarTdmCrossOrient.trv_port_avoids p k (inPort role)
          (inPort_ne_launch role) (hnext.symm ▸ ht)
      · have hn : LiftCopyR5Family.nextLaunch q j0 mu =
            TravelTrvR5Route.trvLaunch q.flip (if mu then .T else .D) := by
          unfold LiftCopyR5Family.nextLaunch
          rw [if_neg hz]
        exact R5StarTrvLabelDir.not_endsBr_notBr
          (hnext.symm ▸ hn ▸ R5StarTrvStationOrient.northPort_endsBr (.lo q.flip _ 3))
          (R5StarTrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))

/-- Exact original LFT/COPY keyed-port receiving-face exclusion; both frames
are arbitrary. -/
theorem lft_travel_port_receiver_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (f j : Fin 4) :
    FrozenFrames.tile j t (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro face
  have hRecv : RecvDir (R5TravelJ.portSpell p k (inPort role)) (inR role) :=
    port_recv p k role
  have hFS : R5StarTrvComponentOrient.FrameSafe
      (R5TravelJ.portSpell p k (inPort role)) := recvDir_fs hRecv
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarFOrientCore.oriented_fs (R := R5StarLftCopyGrammar.RecvLft)
      R5StarLftCopyGrammar.recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  rw [show LiftCopyR5Family.lftFamily = Family.union LiftLft1R5Shear.lift1Family
      LiftCopyR5Family.copyFamily from rfl, Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_port_face_ne p k role t ht (inR role) ha
  · obtain ⟨ix, hix⟩ := Family.mem_stock.mp ht
    obtain ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (LiftCopyR5Family.shearedPass q j0 mu
        (LiftCopyR5Family.sourceBits n u v)).length := idx.isLt
    have hm : ((LiftCopyR5Family.shearedPass q j0 mu
        (LiftCopyR5Family.sourceBits n u v))[idx.val]'hi) ∈
        LiftCopyR5Family.shearedPass q j0 mu (LiftCopyR5Family.sourceBits n u v) :=
      List.getElem_mem hi
    have htile : (((LiftCopyR5Family.shearedPass q j0 mu
        (LiftCopyR5Family.sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      rw [show LiftCopyR5Family.copyFamily.gen ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ =
          ((LiftCopyR5Family.shearedPass q j0 mu
            (LiftCopyR5Family.sourceBits n u v)).getD idx.val
            (Tile.Checker.TreeStock.pos 0 0 0, fun _ => none)).2 from rfl] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_port_face_ne p k role q j0 mu (LiftCopyR5Family.sourceBits n u v) _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T (inR role)) htile).trans ha)

/-! ## The family-local inverse on the whole frame-zero stock -/

/-- Original membership, orientation and spelling determine the complete
actual role tile in the queried frame. -/
theorem native (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f j : Fin 4)
    (face : FrozenFrames.tile j t (rot f (inR role)) =
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role)))) :
    FrozenFrames.tile j t = FrozenFrames.tile f (roleTile p k role) :=
  R5StarTrvRouteInverse.travel_role_inverse p k role t ht f j face

/-- The whole frame-`j` F component: the query tile is the actual role tile. -/
theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilyF0Structural.family j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4)
    (face : t (rot f (inR role)) =
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role)))) :
    t = FrozenFrames.tile f (roleTile p k role) := by
  rw [DelayDepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact native p k role u hu f j face
  · exact (dly_ne j t ht p k role f face).elim
  · change t ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_travel_port_receiver_ne p k role u hu f j face).elim
  · change t ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne p k role u hu f j face).elim
  · change t ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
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

open OwnedFamHeads
open OwnedFamGroupA OwnedFamGroupB OwnedFamRet OwnedFamCbp

attribute [local irreducible] DelayDepositRepairStock.starInventory
attribute [local irreducible] DelayDepositRepairLabels.M
  P5SeamRepair.r5InventorySeam Inventory.stock Family.stock

/-- Every fresh deposit spelling starts with a literal bang block. -/
private theorem fresh_head (a : DelayDepositRepairLabels.Fields) (j : Fin 4) :
    StemIn ["!"] (DelayDepositRepairLabels.freshRendered a j) := by
  unfold DelayDepositRepairLabels.freshRendered
  rw [DelayDepositP5Boundary.render_eq_frame, ← DelayDepositP5Boundary.frozen_eq_frame]
  apply StemIn.append
  unfold DelayDepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : DelayDepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate DelayDepositRepairLabels.M '!') := by
    unfold DelayDepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList (['!'] ++ List.replicate DelayDepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

/-- Every non-F, non-Q6D/Q6E/Z10B old family has a literal stem grammar whose
stems are prefix-incomparable with the nine keyed port heads. -/
theorem regular_ne (family : R5Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (R5Inventory.r5Inventory.family family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  have grammar : ∃ P, StemGrammar P (R5Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a portHeads := by
    cases family with
    | bgate j => exact ⟨_, bgate_grammar j, by decide⟩
    | bgateSide side j => exact ⟨_, bgateSide_grammar side j, by decide⟩
    | cbp side => exact ⟨_, cbp_grammar side, by decide⟩
    | cdprime j => exact ⟨_, cdprime_grammar j, by decide⟩
    | drp j => exact ⟨_, P5TOwnForeign.drp_grammar j, by decide⟩
    | f j => exact (nonF j rfl).elim
    | fan side => exact ⟨_, fan_grammar side, by decide⟩
    | fup side => exact ⟨_, fup_grammar side, by decide⟩
    | leg j => exact ⟨_, leg_grammar j, by decide⟩
    | originGate j => exact ⟨_, originGate_grammar j, by decide⟩
    | originProbeRace j => exact ⟨_, originProbeRace_grammar j, by decide⟩
    | originRetCd j => exact ⟨_, originRetCd_grammar j, by decide⟩
    | originSeal j => exact ⟨_, originSeal_grammar j, by decide⟩
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact ⟨_, q6eStitch_grammar j, by decide⟩
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact ⟨_, race55_grammar j, by decide⟩
    | ret j => exact ⟨_, ret_grammar j, by decide⟩
    | retSide side j => exact ⟨_, retSide_grammar side j, by decide⟩
    | seed => exact ⟨_, seed_grammar, by decide⟩
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal)
    (query_head p k role f)

/-- Nothing in the Q6D landing family is the nonlaunch keyed port query. -/
theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i e _ equal
  obtain ⟨q,source⟩ := source
  rcases source with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    exact noV_ne _ (R5StarTrvStationRegistration.SourceGrammar.q6_label_noV _)
      j p k role f render.symm

/-- Nothing in the Q6E family is the nonlaunch keyed port query. -/
theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp owned
  obtain ⟨u,hu,d,a,source,render⟩ := Q6ESourceLabels.family_face j i e _ equal
  obtain ⟨index,rfl⟩ := Family.mem_stock.mp hu
  exact noV_ne a (R5StarTrvStationRegistration.SourceGrammar.q6e_base_noV index d a source)
    j p k role f render.symm

/-- Nothing in the Z10B family is the nonlaunch keyed port query. -/
theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := R5StarTrvStationRegistration.QueryHeads.Z10Source.zheads) (by decide)
      ((R5StarTrvStationRegistration.QueryHeads.Z10Source.seed_stem _
        (Family.gen_mem_stock Z10BStructuralSeed.family i) _ a hi).append
        (FrozenFrames.suffix j)) query
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := R5StarTrvStationRegistration.QueryHeads.Z10Source.zheads) (by decide)
      ((R5StarTrvStationRegistration.QueryHeads.Z10Source.drop_stem _
        (Family.gen_mem_stock Z10BStructuralDrop.family i) _ a hi).append
        (FrozenFrames.suffix j)) query
  · exact noV_ne a (R5StarTrvStationRegistration.SourceGrammar.q6_core_noV i _ a hi)
      j p k role f render

/-- Every non-F old family face is excluded at the nonlaunch keyed port query. -/
theorem nonF_ne (family : R5Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (R5Inventory.r5Inventory.family family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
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
theorem new_ne (t : PhysicalTile 3 String) (owned : t ∈ DelayDepositRepairStock.N)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff t).mp owned
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i _ _ equal with
    reset | fresh | final
  · exact boundary_ne _ j p k role f reset.2.2.symm
  · obtain ⟨n,spelling⟩ := fresh
    have query := query_head p k role f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by decide) (fresh_head _ j) query
  · obtain ⟨d,label,final,direction,spelling⟩ := final
    exact boundary_ne label j p k role f spelling.symm

/-- No seam fork tile is the nonlaunch keyed port query. -/
theorem seam_ne (j : Fin 4) (q : Bool) (p : Parity) (k : Key) (role : Role)
    (f : Fin 4) : P5SeamRepair.seamFork j q (rot f (inR role)) ≠
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role))) := by
  intro face
  by_cases output : rot f (inR role) = P5ForkReplacementDesign.outputDir j
  · rw [output, P5SeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := query_head p k role f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by decide)
      (seam_grammar (j+2) q) query
  · rw [P5SeamRepair.seamFork_off_output j q _ output] at face
    have old : P5ForkReplacementDesign.oldFork j q ∈
        (R5Inventory.r5Inventory.family (.z10b j)).stock := by
      change P5ForkReplacementDesign.oldFork j q ∈
        (FrozenFrames.family j Z10BStructural.base).stock
      exact P5SeamRepair.oldFork_mem_framed_base j q
    exact nonF_ne (.z10b j) (by intro j h; cases h) _ old _ p k role f face

/-- **The whole-star keyed-role inverse.**  A whole-stock tile that carries the
actual nonlaunch port spelling on the role input face *is* the actual role tile
in the queried frame. -/
theorem star_role (p : Parity) (k : Key) (role : Role) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f (inR role)) =
      some (FrozenFrames.label f (R5TravelJ.portSpell p k (inPort role)))) :
    u = FrozenFrames.tile f (roleTile p k role) := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨old,surviving⟩ | fresh
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,surviving⟩ | ⟨j,q,side,rfl⟩
    · obtain ⟨family,source⟩ := Inventory.mem_stock.mp original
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
theorem boundary_lo3_frame (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (state : DelayStructuralControl.DState) (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered (.north mu (.lo p state 3)) f =
      FrozenFrames.label f (DelayStructuralNorthSpelling.spell mu (.lo p state 3)) := by
  simp only [DelayDepositRepairLabels.boundaryRendered,FrameAction.standard_rotLabel,
    FamilyF0DelayTagged.taggedSpell]
  change FamilyF0DelayTagged.render (_, (0 : Fin 4)+f) = _
  rw [zero_add]
  exact DelayDepositP5Boundary.render_eq_frame _ f

/-- Whole-stock first TRAVEL reader at the actual TRAVEL launch label. -/
theorem star_first_trv (f : Fin 4) (p : Parity) (mu : TravelTrvR5Key.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label f (TravelTrvR5Route.trvLaunch p mu))) :
    u = FrozenFrames.tile f
      (TravelTrvR5Reader.readerTile p (TravelTrvR5Control.initial mu) false .lu) := by
  have mem : u ∈ DelayDepositRepairStock.starInventory.fibre zm
      (some (FrozenFrames.label f (TravelTrvR5Route.trvLaunch p mu))) :=
    Inventory.mem_fibre.mpr ⟨hu, face⟩
  cases mu with
  | D =>
    have key : LiftCopyR5Family.nextLaunch p.flip 1 false =
        TravelTrvR5Route.trvLaunch p .D := by
      unfold LiftCopyR5Family.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [R5StarLftCopyReceiver.Terminal.copy1_launch_fibre f p.flip false] at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [Bool.false_eq_true, if_false]
    cases p <;> rfl
  | T =>
    have key : LiftCopyR5Family.nextLaunch p.flip 1 true =
        TravelTrvR5Route.trvLaunch p .T := by
      unfold LiftCopyR5Family.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [R5StarLftCopyReceiver.Terminal.copy1_launch_fibre f p.flip true] at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [if_true]
    cases p <;> rfl

/-- Whole-stock first DELAY reader at the actual DELAY launch label. -/
theorem star_first_dly (f : Fin 4) (p : DelayStructuralControl.Parity)
    (mu : DelayStructuralControl.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label f
      (DelayStructuralNorthSpelling.spell mu
        (.lo p DelayStructuralControl.initial 3)))) :
    u = DelayDepositFBoundary.dlyRenderedTile f
      (DelayStructuralPassDriver.luTile mu p DelayStructuralControl.initial) := by
  have mem : u ∈ DelayDepositRepairStock.starInventory.fibre zm
      (some (FrozenFrames.label f (DelayStructuralNorthSpelling.spell mu
        (.lo p DelayStructuralControl.initial 3)))) :=
    Inventory.mem_fibre.mpr ⟨hu, face⟩
  rw [← boundary_lo3_frame mu p DelayStructuralControl.initial f] at mem
  rw [R5StarDelayTailRegistration.star_lo3_fibre mu p DelayStructuralControl.initial f] at mem
  exact Finset.mem_singleton.mp mem

/-- Whole-stock first TDM station tile at the actual TDM LO3 launch label. -/
theorem star_first_tdm (j : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : R5Lift1J.Ent) (member : en ∈ R5TdnStructJ.entsN p b)
    (input : en.ind = zm)
    (entry : R5StarTdmStationRef.strTileM j mu p b en zm =
      some (TdmStructuralNorth.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label f (TdmStructuralNorth.lo j mu p 3))) :
    u = FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en) := by
  have atInput : R5StarTdmStationRef.strTileM j mu p b en en.ind =
      some (R5StarTdmStationRef.spellM j mu p b (R5Lift1J.inLab en)) := by
    change (en.t en.ind).map (R5StarTdmStationRef.spellM j mu p b) = _
    rw [R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : R5StarTdmStationRef.strTileM j mu p b en en.ind =
      some (TdmStructuralNorth.lo j mu p 3) := by
    rw [input]
    exact entry
  have query : R5StarTdmLabelDir.spellGM j mu (R5TdnStructJ.tag 0 p b (R5Lift1J.inLab en)) =
      TdmStructuralNorth.lo j mu p 3 := by
    rw [R5StarTdmLabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : R5StarTrvStationOrient.rot f en.ind = zm := by
    rw [input]
    fin_cases f <;> rfl
  apply R5StarTdmStationRegistration.NativeReceiver.star_station u stock j mu p b en member f
  rw [direction, query]
  exact face

/-- Whole-stock first TDN station tile at the actual TDN LO3 label. -/
theorem star_first_tdn (j : TdnStructuralCore.Pass) (q : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label f (TdnStructuralCore.lo j q 3))) :
    u = FrozenFrames.tile f (R5StarTdnRouteReceiving.firstLO3 j q) :=
  R5StarTdnRouteReceiving.star_lo3 j q f u hu face


/-! ## The reference route's actual last tile -/

/-- The actual terminal tile of the original keyed route: the `head 50`
source face, relabelled by the actual port spelling. -/
theorem trvRoute_last (p : Parity) (k : Key) (m : Nat) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (R5TravelJ.trvRoute p k m).getLast? = some a ∧
      a.1 = pos (-1) 18 0 ∧ a.2 = roleTile p k (.head 50) := by
  obtain ⟨front, hbody⟩ := R5StarDispatchReturnRegistration.phase_body_suffix m
  have hlastBody : (R5OutBtermLiftJ.bodyM m).getLast? =
      some (pos (-1) 18 0, FamilySelectKeyedRouteStructural.sourceFaces (.head 50)) := by
    rw [hbody, List.getLast?_append]
    simp
  have hneBody : R5OutBtermLiftJ.bodyM m ≠ [] := by
    intro hz
    rw [hz] at hlastBody
    cases hlastBody
  have hmap : ((R5OutBtermLiftJ.bodyM m).map
      (R5Lift1J.relabelMove R5TravelJ.portRL)).getLast? =
      some (R5Lift1J.relabelMove R5TravelJ.portRL
        (pos (-1) 18 0, FamilySelectKeyedRouteStructural.sourceFaces (.head 50))) := by
    rw [List.getLast?_map, hlastBody]
    rfl
  have hout : (R5TravelJ.outRouteRL m).getLast? =
      some (R5Lift1J.relabelMove R5TravelJ.portRL
        (pos (-1) 18 0, FamilySelectKeyedRouteStructural.sourceFaces (.head 50))) := by
    unfold R5TravelJ.outRouteRL
    rw [← List.singleton_append, List.getLast?_append, hmap]
    rfl
  refine ⟨(pos (-1) 18 0, roleTile p k (.head 50)), ?_, rfl, rfl⟩
  unfold R5TravelJ.trvRoute
  rw [List.getLast?_map, hout]
  apply congrArg some
  apply Prod.ext
  · rfl
  · show R5Lift1J.relabel (R5TravelJ.spellRL p k)
        (R5Lift1J.relabel R5TravelJ.portRL
          (FamilySelectKeyedRouteStructural.sourceFaces (.head 50))) =
      R5Lift1J.relabel (R5TravelJ.portSpell p k)
        (FamilySelectKeyedRouteStructural.sourceFaces (.head 50))
    rw [R5Lift1J.relabel_relabel]
    rfl

private theorem rot_zm' (f : Fin 4) : rot f zm = zm := by fin_cases f <;> rfl

private theorem rot_zp' (f : Fin 4) : rot f zp = zp := by fin_cases f <;> rfl

/-- Every labelled face of the actual terminal route tile is its input `zm`
or its launch `zp`; the reference route omits the reference LU. -/
theorem route_last_faces (p : Parity) (k : Key) (turn : Fin 4)
    (e : Direction 3) (L : String)
    (face : FrozenFrames.tile turn (roleTile p k (.head 50)) e = some L) :
    e = zm ∨ e = zp := by
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨pi, hpi, -⟩ := Option.map_eq_some_iff.mp face
  change (FamilySelectKeyedRouteStructural.sourceFaces (.head 50)
    ((FrameAction.dirPerm (QT.rhoPow turn.val)).symm e)).map (R5TravelJ.portSpell p k) =
      some pi at hpi
  obtain ⟨pi0, hpi0, -⟩ := Option.map_eq_some_iff.mp hpi
  rw [R5StarCbpFupLaunch.head50_faces] at hpi0
  by_cases h1 : (FrameAction.dirPerm (QT.rhoPow turn.val)).symm e = R5StarCbpFupLaunch.zm
  · left
    have h2 := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2.trans (rot_zm' turn)
  · rw [if_neg h1] at hpi0
    by_cases h2 : (FrameAction.dirPerm (QT.rhoPow turn.val)).symm e = R5StarCbpFupLaunch.zp
    · right
      have h3 := congrArg (FrameAction.dirPerm (QT.rhoPow turn.val)) h2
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
    (mode : TravelTrvR5Key.Mode) (k : Key)
    (live : TravelTrvR5Control.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    ∃ a : Position 3 × PhysicalTile 3 String,
      (R5TravelJ.trvRoute p k (word.bits.length-1)).getLast? = some a ∧
      r.position = r.frame.place a.1 ∧
      r.tile = R5StarOutgoingSource.plainTile r.frame.turn a.2 := by
  have hget : (r.source.moves r.frame.turn).getLast? = some r.localMove := by
    rw [List.getLast?_eq_getElem?,
      show (r.source.moves r.frame.turn).length - 1 = r.index.val from by omega,
      List.getElem?_eq_getElem r.index.isLt]
    rfl
  have hmoves : r.source.moves r.frame.turn =
      (R5TravelJ.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, R5StarOutgoingSource.plainTile r.frame.turn m.2)) := by
    rw [source]
    rfl
  rw [hmoves, List.getLast?_map] at hget
  cases hraw : (R5TravelJ.trvRoute p k (word.bits.length-1)).getLast? with
  | none => rw [hraw] at hget; cases hget
  | some a =>
    rw [hraw, Option.map_some, Option.some.injEq] at hget
    refine ⟨a, rfl, ?_, ?_⟩
    · change r.frame.place r.localMove.1 = r.frame.place a.1
      rw [← hget]
    · change r.localMove.2 = R5StarOutgoingSource.plainTile r.frame.turn a.2
      rw [← hget]

/-- The actual first TRAVEL station of the keyed handoff. -/
theorem first_trv_target (word : WordVersion) (p : Parity) (mu : TravelTrvR5Key.Mode)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .travel p mu⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        R5StarOutgoingSource.plainTile f.turn
          (TravelTrvR5Reader.readerTile p (TravelTrvR5Control.initial mu) false .lu)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.travelStation word p mu column
  have head : (piece.moves f.turn).head? = some
      (pos (-1) 1 1, R5StarOutgoingSource.plainTile f.turn
        (TravelTrvR5Reader.readerTile p (TravelTrvR5Control.initial mu) false .lu)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map,
      R5StarArmParents.Travel.station_head, Option.map_some]
    change some (Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 1),
      R5StarOutgoingSource.plainTile f.turn (TravelTrvR5Reader.readerTile p
        (Engine.stateAt (.travel mu) word.bits 0) (word.bits[0]'positive) .lu)) = _
    rw [R5StarFupLinks.columnOrigin_eq positive]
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
      R5StarOutgoingSource.plainTile f.turn
        (TravelTrvR5Reader.readerTile p (TravelTrvR5Control.initial mu) false .lu)) := by
    change (piece.moves f.turn)[0]'length = _
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, move, ?_⟩
  change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0) = pos (-1) 1 0
  rw [R5StarFupLinks.columnOrigin_eq positive]
  have zero : pos (32 * ((0 : ℕ) : ℤ)) 0 0 = (0 : Position 3) := by
    funext axis
    fin_cases axis <;> rfl
  rw [zero]
  funext axis
  fin_cases axis <;> rfl

/-- The reference route's last two cells are the two head cells. -/
theorem trvRoute_suffix (p : Parity) (k : Key) (m : Nat) :
    ∃ front : List (Position 3 × PhysicalTile 3 String),
      R5TravelJ.trvRoute p k m = front ++
        [R5Lift1J.relabelMove (R5TravelJ.spellRL p k) (R5Lift1J.relabelMove R5TravelJ.portRL
           (pos (-1) 18 (-1), FamilySelectKeyedRouteStructural.sourceFaces (.head 49))),
         R5Lift1J.relabelMove (R5TravelJ.spellRL p k) (R5Lift1J.relabelMove R5TravelJ.portRL
           (pos (-1) 18 0, FamilySelectKeyedRouteStructural.sourceFaces (.head 50)))] := by
  obtain ⟨front0, hbody⟩ := R5StarDispatchReturnRegistration.phase_body_suffix m
  refine ⟨R5Lift1J.relabelMove (R5TravelJ.spellRL p k)
      (R5OutBtermLiftJ.P (R5OutBtermLiftJ.headCell m), R5TravelJ.tail0RL) ::
    front0.map (fun x => R5Lift1J.relabelMove (R5TravelJ.spellRL p k)
      (R5Lift1J.relabelMove R5TravelJ.portRL x)), ?_⟩
  unfold R5TravelJ.trvRoute R5TravelJ.outRouteRL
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
    (mode : TravelTrvR5Key.Mode) (k : Key)
    (live : TravelTrvR5Control.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live) :
    ∃ (front : List (Position 3 × PhysicalTile 3 String))
      (tx ty : PhysicalTile 3 String),
      r.source.moves r.frame.turn = front ++ [(pos (-1) 18 (-1), tx), (pos (-1) 18 0, ty)] := by
  obtain ⟨front0, hfront⟩ := trvRoute_suffix p k (word.bits.length-1)
  let ex : Position 3 × PhysicalTile 3 String :=
    R5Lift1J.relabelMove (R5TravelJ.spellRL p k) (R5Lift1J.relabelMove R5TravelJ.portRL
      (pos (-1) 18 (-1), FamilySelectKeyedRouteStructural.sourceFaces (.head 49)))
  let ey : Position 3 × PhysicalTile 3 String :=
    R5Lift1J.relabelMove (R5TravelJ.spellRL p k) (R5Lift1J.relabelMove R5TravelJ.portRL
      (pos (-1) 18 0, FamilySelectKeyedRouteStructural.sourceFaces (.head 50)))
  refine ⟨front0.map (fun m => (m.1, R5StarOutgoingSource.plainTile r.frame.turn m.2)),
    R5StarOutgoingSource.plainTile r.frame.turn ex.2,
    R5StarOutgoingSource.plainTile r.frame.turn ey.2, ?_⟩
  have hmoves : r.source.moves r.frame.turn =
      (R5TravelJ.trvRoute p k (word.bits.length-1)).map
        (fun m => (m.1, R5StarOutgoingSource.plainTile r.frame.turn m.2)) := by
    rw [source]
    rfl
  rw [hmoves, hfront, List.map_append, List.map_cons]
  simp only [List.map_cons, List.map_nil, ex, ey, R5Lift1J.relabelMove]

/-- The actual terminal route occurrence sits on the second head cell and its
declared predecessor is the first one. -/
theorem source_last_positions (r : Occurrence) (word : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (k : Key)
    (live : TravelTrvR5Control.finalKey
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

open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Shared successor assembly for the actual first station of the next
component: only its frame, index, parent, first move and received face enter. -/
private theorem terminal_successor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode) (k : Key)
    (live : TravelTrvR5Control.finalKey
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
    rw [hmove, hframe, R5StarPredSeams.frame_shift_place, rpos,
      ← R5StarTravelHandoffSeams.turn_zp r.frame.turn, R5StarKeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterPred : after.predecessorPosition = r.position := by
    change after.frame.place after.predecessorLocal = _
    rw [hpred, hframe, R5StarPredSeams.frame_shift_place, rpos]
    congr 1
    funext axis
    fin_cases axis <;> rfl
  have afterInput : after.inputFace = zm := by
    change after.frame.direction
      (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal) = _
    rw [hmove, hpred]
    have hdir : PassDriverSelect.routeDirection (pos (-1) 1 1) (pos (-1) 1 0) = zm := by
      decide +kernel
    rw [hdir, hframe]
    exact R5StarTravelHandoffSeams.turn_zm r.frame.turn
  refine ⟨⟨?_, hparent, afterPred.symm, ?_, ?_⟩, afterPos⟩
  · exact SourceGraph.handoff r after hand last hindex hchoice
  · rw [afterInput, afterPos]
    exact nbr_nbr_opposite _ _
  · refine ⟨lab, ?_, ?_⟩
    · rw [afterInput]; exact hchild
    · rw [afterInput]; exact hparentface

/-- The TDN station LU tile is the receiver's `firstLO3` tile, for every read bit. -/
theorem tdn_lu_first (j : TdnStructuralCore.Pass) (q b : Bool) :
    R5Lift1J.relabel (R5TdnStructJ.spellN j q b) (R5Lift1J.readerTileL false .lu) =
      R5StarTdnRouteReceiving.firstLO3 j q := by
  funext e
  simp only [R5Lift1J.relabel, R5Lift1J.readerTileL, TdmStructuralNorth.tile2,
    R5StarTdnRouteReceiving.firstLO3]
  split_ifs <;> rfl

attribute [local irreducible] SourcePiece.moves

/-- The actual first TDN station of the keyed handoff. -/
theorem first_tdn_target' (word : WordVersion) (j : TdnStructuralCore.Pass) (q : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0 < word.bits.length) :
    ∃ after : Occurrence,
      after.source.context = ⟨word, .tdn j q⟩ ∧
      after.ref = ref ∧ after.parent = parent ∧ after.choice = none ∧
      after.index.val = 0 ∧ after.frame = f ∧
      after.localMove = (pos (-1) 1 1,
        R5StarOutgoingSource.plainTile f.turn (R5StarTdnRouteReceiving.firstLO3 j q)) ∧
      after.predecessorLocal = pos (-1) 1 0 := by
  let column : Fin word.bits.length := ⟨0, positive⟩
  let piece := SourcePiece.tdnStation word j q column
  have origin : columnOrigin word.bits.length 0 = pos 0 0 0 := by
    rw [R5StarFupLinks.columnOrigin_eq positive]
    funext axis
    fin_cases axis <;> rfl
  have head : (piece.moves f.turn).head? = some (pos (-1) 1 1,
      R5StarOutgoingSource.plainTile f.turn (R5StarTdnRouteReceiving.firstLO3 j q)) := by
    simp only [piece, SourcePiece.moves, shiftMoves, List.head?_map, List.map_map]
    rw [show (word.bits[column.val]'column.isLt) = (word.bits[0]'positive) from rfl,
      R5StarTdmTdnParents.tdn_station_head]
    simp only [Option.map_some, Function.comp_apply, column, origin,
      R5StarOutgoingSource.plainTile_eq, tdn_lu_first]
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
      R5StarOutgoingSource.plainTile f.turn (R5StarTdnRouteReceiving.firstLO3 j q)) := by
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
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (k : Key) (live : TravelTrvR5Control.finalKey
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
    exact R5StarDelayGeneration.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  obtain ⟨hhand, -, hhead, hlink⟩ :=
    R5StarTravelHandoffSeams.travel_next_seam_fixed word p mode k live r.frame hL
  obtain ⟨aRaw, haRaw, rposA, rtileA⟩ := source_last r word p mode k live source last
  obtain ⟨aRaw', haRaw', hposA, htileA⟩ := trvRoute_last p k (word.bits.length-1)
  have hsame : aRaw = aRaw' := Option.some.inj (haRaw.symm.trans haRaw')
  rw [hsame] at rposA rtileA
  have rpos : r.position = r.frame.place (pos (-1) 18 0) := by rw [rposA, hposA]
  have rtileEq : r.tile = FrozenFrames.tile r.frame.turn (roleTile p k (.head 50)) := by
    rw [rtileA, htileA, R5StarOutgoingSource.plainTile_eq]
  have launchFace : r.tile zp = some (FrozenFrames.label r.frame.turn
      (TravelTrvR5Route.nextLaunch p k)) := by
    rw [rtileA, R5StarOutgoingSource.plainTile_eq, FrozenFrames.tile_apply,
      show (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm zp = zp from by
        generalize r.frame.turn = t
        fin_cases t <;> rfl,
      (R5StarTravelHandoffSeams.reference_forces_zp p k (word.bits.length-1) aRaw' haRaw').2,
      Option.map_some]
  obtain ⟨position, stock, positive, fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength R5Platform.glue.interactionLaw r.tile
    (history.placement c).tile e at positive
  obtain ⟨lab, parentFace, childFace⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ positive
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
        rw [hpredPos, rpos, ← R5StarTravelHandoffSeams.turn_zm r.frame.turn,
          R5StarKeyedReturnContact.place_nbr]
        congr 1
        funext axis
        fin_cases axis <;> rfl
      rw [hpc]
      exact R5StarPredCell.predCell_mem_Blk _
    · exact h
  have positionZp : (history.placement c).position = nbr r.position zp := by
    rw [position, eZp]
  have labEq : lab = FrozenFrames.label r.frame.turn
      (TravelTrvR5Route.nextLaunch p k) := by
    rw [eZp] at parentFace
    exact Option.some.inj (parentFace.symm.trans launchFace)
  have childFaceZm : (history.placement c).tile zm =
      some (FrozenFrames.label r.frame.turn (TravelTrvR5Route.nextLaunch p k)) := by
    show (history.placement c).tile zp.opposite = _
    rw [eZp] at childFace
    rw [childFace, labEq]
  have parentFaceZp : r.tile zm.opposite = some (FrozenFrames.label r.frame.turn
      (TravelTrvR5Route.nextLaunch p k)) := by
    show r.tile zp = _
    exact launchFace
  cases k with
  | contD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.contD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextD =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .D f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .D) false .lu) := by
      refine star_first_trv f'.turn p.flip .D (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .D) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.nextD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | contT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.contT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | nextT =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_trv_target w' p.flip .T f' (.birth (history.rank c)) r.ref hL'
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .T) false .lu) := by
      refine star_first_trv f'.turn p.flip .T (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (TravelTrvR5Reader.readerTile p.flip (TravelTrvR5Control.initial .T) false .lu) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.nextT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayD =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      R5StarTdmRouteRegistration.first_delay_target
        (⟨w', f', TravelTrvR5Route.delayMode .D, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        R5StarTravelHandoffSeams.actualNextCtx w' p TravelTrvR5Key.Key.delayD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = DelayDepositFBoundary.dlyRenderedTile f'.turn
        (DelayStructuralPassDriver.luTile (TravelTrvR5Route.delayMode .D) p.flip
          DelayStructuralControl.initial) := by
      refine star_first_dly f'.turn p.flip (TravelTrvR5Route.delayMode .D)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = DelayDepositFBoundary.dlyRenderedTile f'.turn
        (DelayStructuralPassDriver.luTile (TravelTrvR5Route.delayMode .D) p.flip
          DelayStructuralControl.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.delayD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | delayT =>
    obtain ⟨after, hsrc, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      R5StarTdmRouteRegistration.first_delay_target
        (⟨w', f', TravelTrvR5Route.delayMode .T, p.flip, 0⟩ : DelayRun) rfl
        (.birth (history.rank c)) r.ref hL'
    have hctx : after.source.context =
        R5StarTravelHandoffSeams.actualNextCtx w' p TravelTrvR5Key.Key.delayT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = DelayDepositFBoundary.dlyRenderedTile f'.turn
        (DelayStructuralPassDriver.luTile (TravelTrvR5Route.delayMode .T) p.flip
          DelayStructuralControl.initial) := by
      refine star_first_dly f'.turn p.flip (TravelTrvR5Route.delayMode .T)
        (history.placement c).tile stock ?_
      rw [childFaceZm]
      rfl
    have hafterTile : after.tile = DelayDepositFBoundary.dlyRenderedTile f'.turn
        (DelayStructuralPassDriver.luTile (TravelTrvR5Route.delayMode .T) p.flip
          DelayStructuralControl.initial) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.delayT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmD =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := R5StarTdmRouteRegistration.first_tdm_target w' 0
        (TravelTrvR5Route.tdmMode .D) p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hbool : TravelTrvR5Route.boolParity p.flip = p.flip.toBool := by cases p <;> rfl
    have hctx : after.source.context =
        R5StarTravelHandoffSeams.actualNextCtx w' p TravelTrvR5Key.Key.tdmD f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (R5StarTdmStationRef.strTileM 0 (TravelTrvR5Route.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (TravelTrvR5Route.tdmMode .D) p.flip.toBool (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (FrozenFrames.label r.frame.turn)
      show TravelTrvR5Route.tdmLaunch p.flip TravelTrvR5Key.Mode.D = _
      unfold TravelTrvR5Route.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : TdmStructuralCore.Pass =>
        TdmStructuralNorth.lo q (TravelTrvR5Route.tdmMode TravelTrvR5Key.Mode.D)
          (DelayStructuralControl.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (R5StarTdmStationRef.strTileM 0 (TravelTrvR5Route.tdmMode .D) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.tdmD live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdmT =>
    obtain ⟨after, en, hsrc, hen, href, hpar, hchoice, hidx, hframe, hmove, hpred, hinput,
      hentry⟩ := R5StarTdmRouteRegistration.first_tdm_target w' 0
        (TravelTrvR5Route.tdmMode .T) p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hbool : TravelTrvR5Route.boolParity p.flip = p.flip.toBool := by cases p <;> rfl
    have hctx : after.source.context =
        R5StarTravelHandoffSeams.actualNextCtx w' p TravelTrvR5Key.Key.tdmT f' := by
      rw [hsrc]
      rfl
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (R5StarTdmStationRef.strTileM 0 (TravelTrvR5Route.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      refine star_first_tdm 0 (TravelTrvR5Route.tdmMode .T) p.flip.toBool (w'.bits[0]'hL') en
        hen hinput hentry f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (FrozenFrames.label r.frame.turn)
      show TravelTrvR5Route.tdmLaunch p.flip TravelTrvR5Key.Mode.T = _
      unfold TravelTrvR5Route.tdmLaunch
      rw [hbool]
      apply congrArg (fun q : TdmStructuralCore.Pass =>
        TdmStructuralNorth.lo q (TravelTrvR5Route.tdmMode TravelTrvR5Key.Mode.T)
          (DelayStructuralControl.Parity.flip p).toBool 3)
      exact Fin.ext rfl
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (R5StarTdmStationRef.strTileM 0 (TravelTrvR5Route.tdmMode .T) p.flip.toBool
          (w'.bits[0]'hL') en) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.tdmT live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn0 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 0 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : R5TdnStructJ.parB p.flip = p.flip.toBool := by cases p <;> rfl
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 0 p.flip.toBool) := by
      refine star_first_tdn 0 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (FrozenFrames.label r.frame.turn)
      show TravelTrvR5Route.tdnLaunch p.flip 1 = TdnStructuralCore.lo 0 p.flip.toBool 3
      rw [show (1 : Nat) = (0 : TdnStructuralCore.Pass).val + 1 from rfl,
        R5TdnStructJ.tdnLaunch_eq_lo p.flip (0 : TdnStructuralCore.Pass), hparB]
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 0 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.tdn0 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn1 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 3 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : R5TdnStructJ.parB p.flip = p.flip.toBool := by cases p <;> rfl
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 3 p.flip.toBool) := by
      refine star_first_tdn 3 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (FrozenFrames.label r.frame.turn)
      show TravelTrvR5Route.tdnLaunch p.flip 4 = TdnStructuralCore.lo 3 p.flip.toBool 3
      rw [show (4 : Nat) = (3 : TdnStructuralCore.Pass).val + 1 from rfl,
        R5TdnStructJ.tdnLaunch_eq_lo p.flip (3 : TdnStructuralCore.Pass), hparB]
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 3 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.tdn1 live source last after hframe hidx hchoice hpar
      (by rw [hmove]) hpred hand rpos _ (by rw [← htile]; exact childFaceZm) parentFaceZp
    exact ⟨after, hsucc, href, hpar, hchoice,
      Prod.ext (positionZp.trans hposAfter.symm) htile⟩
  | tdn3 =>
    obtain ⟨after, hctx, href, hpar, hchoice, hidx, hframe, hmove, hpred⟩ :=
      first_tdn_target' w' 9 p.flip.toBool f' (.birth (history.rank c)) r.ref hL'
    have hparB : R5TdnStructJ.parB p.flip = p.flip.toBool := by cases p <;> rfl
    have hrecv : (history.placement c).tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 9 p.flip.toBool) := by
      refine star_first_tdn 9 p.flip.toBool f'.turn (history.placement c).tile stock ?_
      rw [childFaceZm]
      apply congrArg some
      apply congrArg (FrozenFrames.label r.frame.turn)
      show TravelTrvR5Route.tdnLaunch p.flip 10 = TdnStructuralCore.lo 9 p.flip.toBool 3
      rw [show (10 : Nat) = (9 : TdnStructuralCore.Pass).val + 1 from rfl,
        R5TdnStructJ.tdnLaunch_eq_lo p.flip (9 : TdnStructuralCore.Pass), hparB]
    have hafterTile : after.tile = FrozenFrames.tile f'.turn
        (R5StarTdnRouteReceiving.firstLO3 9 p.flip.toBool) := by
      rw [show after.tile = after.localMove.2 from rfl, hmove,
        R5StarOutgoingSource.plainTile_eq]
    have hand : r.source.handoff r.frame =
        some (.outgoing after.source.context after.frame) := by
      rw [source, hctx, hframe]
      exact hhand
    have htile : (history.placement c).tile = after.tile := hrecv.trans hafterTile.symm
    obtain ⟨hsucc, hposAfter⟩ := terminal_successor T c hc a ha parent r registered word p
      mode TravelTrvR5Key.Key.tdn3 live source last after hframe hidx hchoice hpar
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

open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarSeamLifts
open R5StarTrvRouteRegistration (raw_serial_receiver)

/-- Complete original TRAVEL-route source registration: every serial move
retains its actual registered source and every terminal move retains its
actual full first station of the key-selected next component. -/
theorem raw_trv_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (k : Key) (live : TravelTrvR5Control.finalKey
      (Engine.finalState (.travel mode) word.bits)=some (.live k))
    (source : r.source=.travelRoute word p mode k live) :
    Admitted raw c (R5StarBirthStep.prevOf T c hc) := by
  have finish (after : Occurrence) (successor : SourceSuccessor r after)
      (ref : after.ref=.birth (history.rank c)) (parentEq : after.parent=r.ref)
      (none : after.choice=none)
      (node : ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile)) : Admitted raw c (R5StarBirthStep.prevOf T c hc) := by
    have binding := (R5StarBirthStep.prevOf T c hc a ha).choice_bound
    rw [registered] at binding
    refine admit_birth raw c a ha (R5StarBirthStep.prevOf T c hc) parent (.outgoing after)
      node.symm (R5StarSeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
    · change after.parent=.birth (history.rank a)
      exact parentEq.trans binding.1
    · rw [registered]
      exact AuthSourceEdge.outgoing r after successor
    · intro d hd
      cases hd
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · obtain ⟨after, role, successor, ref, parentEq, none, position, tile, stock, face⟩ :=
      R5StarTrvRouteRegistration.raw_serial_receiver T c hc a ha parent r registered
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

end Tile.Section4.Round3.R5StarTrvRouteAdmitted
