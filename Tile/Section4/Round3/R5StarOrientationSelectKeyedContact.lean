/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation
import Tile.Section4.Round3.R5StarOrientationSelectKeyedPortInverse
import Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary
import Tile.Section4.Round3.R5StarOrientationSelectHeadBoundary

/-!
# Contact laws for actual keyed SELECT source constructors

The same-side keyed-to-keyed branch is oriented from actual physical matching
faces. A separate theorem excludes every same-side even-stock receiver of a
nonlaunch output. Neither statement assumes an installed receiver census,
spelling injectivity, or odd-source exclusion. Odd receivers and consumer
launch outputs remain outside these two conclusions. No stock, catalogue,
or bounded path index is enumerated.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationSelectKeyedRoles (inputPort pred)
open R5StarOrientationSelectKeyedOrientation
open R5SelExhaustion (σk σk_symm σk_opp)
open R5OutBtermLiftJ (inDir)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows

/-- Invert an actual framed keyed face, retaining both the source port and
its exact physical spelling. This is Option elimination, not a codebook law. -/
theorem rendered_face_some (k : Fin 4) (idx : Index) (d : Direction 3)
    (label : String) (h : renderKeyed k idx (σk k d) = some label) :
    ∃ p : Port, sourceFaces idx.role d = some p ∧
      FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (spell k idx.parity idx.key p) = label := by
  rw [renderKeyed, FrozenFrames.tile_apply, σk_symm] at h
  change ((sourceFaces idx.role d).map (spell k idx.parity idx.key)).map
    (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) = some label at h
  obtain ⟨s, hs, hlabel⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨p, hp, hlabel⟩

/-- Actual spelled source faces suffice: port inversion discharges the
semantic equality required by the already proved orientation theorem. -/
theorem matched_spelling_pred (k : Fin 4) (sender receiver : Index)
    (d : Direction 3) (p q : Port)
    (hsend : sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role))
    (hrecv : sourceFaces receiver.role d.opposite = some q)
    (hspell : spell k sender.parity sender.key p =
      spell k receiver.parity receiver.key q) :
    pred k receiver = (σk k d).opposite := by
  have hpq : p = q := R5StarOrientationSelectKeyedPortInverse.spelled_port_inv
    k sender.parity receiver.parity sender.key receiver.key p q hspell
  subst q
  exact matched_source_pred k sender receiver d p hsend hne hrecv

/-- Every positive physical contact between arbitrary actual keyed source
constructors is along the sender input or the receiver input. All parity,
consumer keys, forks, and path indices remain universally quantified. -/
theorem positive_contact (k : Fin 4) (sender receiver : Index)
    (e : Direction 3)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw
      (renderKeyed k sender) (renderKeyed k receiver) e) :
    e = pred k sender ∨ e.opposite = pred k receiver := by
  obtain ⟨label, hsend, hrecv⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ hpositive
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  by_cases hin : d = inDir (inputPort sender.role)
  · exact Or.inl (he.symm.trans (congrArg (σk k) hin))
  · have hs : renderKeyed k sender (σk k d) = some label := by
      rw [he]
      exact hsend
    have hr : renderKeyed k receiver (σk k d.opposite) = some label := by
      rw [← σk_opp, he]
      exact hrecv
    obtain ⟨p, hp, hpl⟩ := rendered_face_some k sender d label hs
    obtain ⟨q, hq, hql⟩ := rendered_face_some k receiver d.opposite label hr
    have hsp : spell k sender.parity sender.key p =
        spell k receiver.parity receiver.key q :=
      FrozenFrames.label_injective _ (hpl.trans hql.symm)
    have hi := matched_spelling_pred k sender receiver d p q hp hin hq hsp
    exact Or.inr (by simpa only [he] using hi.symm)

/-- The deleted tail-zero producer is not silently reintroduced: every
occurrence of its port in an actual keyed role is that role's input. -/
theorem outgoing_ne_tail_zero (sender : Role) (d : Direction 3) (p : Port)
    (hface : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender)) : p ≠ .tailEdge 0 := by
  intro hp
  subst p
  have hg := sourceFaces_portFace sender d (.tailEdge 0) hface
  change d = (tailStep 0).opposite at hg
  have ho := source_outgoing sender d (.tailEdge 0) hface hne
  change d = ((tailStep 0).opposite).opposite at ho
  rw [Direction.opposite_opposite] at ho
  exact Direction.opposite_ne_self (tailStep 0) (hg.symm.trans ho)

/-- No same-side even station or head extra receives a nonlaunch output of
any keyed constructor. Station matches are launch-only; head matches are
precisely tail zero, which cannot be an outgoing keyed port. -/
theorem nonlaunch_even_receiver_excluded (k : Fin 4) (sender : Index)
    (d : Direction 3) (p : Port)
    (hface : sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role)) (hp : p ≠ .launch)
    (v : PassDriverSelect.PTile)
    (hv : v ∈ (FamilySelect.evenData k).stock)
    (l : PassDriverSelect.Label) (hrecv : v d.opposite = some l) :
    spell k sender.parity sender.key p ≠ FamilySelectSpelling.spell k (false, l) := by
  intro hspell
  have hv' : v ∈ (R5SelExhaustion.tab k).base.data.stock := by
    rw [R5CertSelNativeProved.tab_data k]
    exact hv
  rcases (R5StarOrientationSelectOccurrence.stock_coverage
      (R5SelExhaustion.tab k).base.data v).mp hv' with ⟨o, rfl⟩ | hext
  · exact R5StarOrientationSelectKeyedEvenBoundary.station_nonlaunch_no_match
      o d.opposite l hrecv sender.parity sender.key p hp hspell
  · obtain ⟨key, _, _, hl⟩ :=
      R5StarOrientationSelectKeyedEvenBoundary.extra_keyed_match_output
        k v hext d.opposite l hrecv sender.parity sender.key p hspell
    have heq : spell k sender.parity sender.key p = spell k false key (.tailEdge 0) :=
      hspell.trans ((congrArg (fun x => FamilySelectSpelling.spell k (false, x)) hl).trans
        (R5StarOrientationSelectHeadBoundary.output_spelling k key))
    have hport : p = .tailEdge 0 :=
      R5StarOrientationSelectKeyedPortInverse.spelled_port_inv
        k sender.parity false sender.key key p (.tailEdge 0) heq
    exact outgoing_ne_tail_zero sender.role d p hface hne hport

end Tile.Section4.Round3.R5StarOrientationSelectKeyedContact

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedContact.positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedContact.nonlaunch_even_receiver_excluded
