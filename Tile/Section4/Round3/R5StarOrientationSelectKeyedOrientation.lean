/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles

/-!
# Structural orientation of actual keyed return roles

The native Role-to-Port map is inverted on the actual receiver constructors.
Existing face_spec then distinguishes the designated input from an output.
Matching below means equality of semantic Port values, not equality of their
spellings. No installed-stock receiver closure is asserted or assumed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilySelectKeyedRouteStructural
open R5OutBtermLiftJ (RT recvR inDir face_spec)
open R5StarOrientationSelectKeyedRoles (inputPort recv_inputPort pred)
open R5SelExhaustion (σk σk_opp)

/-- The native input recovers any Port whose designated receiver is a Role.
The launch constructor instead receives at the LU stand-in. Each path index
stays symbolic; simplification only cancels its successor/predecessor. -/
theorem inputPort_of_recvR (p : Port) (r : Role)
    (h : recvR p = RT.role r) : inputPort r = p := by
  cases p
  case launch => cases h
  all_goals
    have hr := RT.role.inj h
    subst r
    simp [inputPort, incoming]

theorem recvR_role_iff (p : Port) (r : Role) :
    recvR p = RT.role r ↔ inputPort r = p := by
  constructor
  · exact inputPort_of_recvR p r
  · intro h
    rw [← h]
    exact recv_inputPort r

/-- Every actual source face is its designated input, or points outward
relative to the receiving direction of that same semantic Port. -/
theorem source_face_orientation (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) :
    (p = inputPort r ∧ d = inDir (inputPort r)) ∨
      d = (inDir p).opposite := by
  rcases face_spec (RT.role r) d p h with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    exact Or.inl ⟨hp.symm, hd.trans (congrArg inDir hp.symm)⟩
  · exact Or.inr hd

/-- A non-input source face is an output of its semantic Port. -/
theorem source_outgoing (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p)
    (hne : d ≠ inDir (inputPort r)) : d = (inDir p).opposite := by
  rcases source_face_orientation r d p h with ⟨_, hd⟩ | hd
  · exact False.elim (hne hd)
  · exact hd

/-- A native Role facing a producing face with the identical Port is its
designated receiver and has that face as its native predecessor. -/
theorem matched_port_receiver (r : Role) (d : Direction 3) (p : Port)
    (hout : d = (inDir p).opposite)
    (hrecv : sourceFaces r d.opposite = some p) :
    recvR p = RT.role r ∧ inputPort r = p ∧
      inDir (inputPort r) = d.opposite := by
  rcases face_spec (RT.role r) d.opposite p hrecv with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    refine ⟨hr.symm, hp, ?_⟩
    rw [hp]
    exact hd.symm
  · rw [hout, Direction.opposite_opposite] at hd
    exact False.elim (Direction.opposite_ne_self (inDir p) hd.symm)

/-- Source-to-source specialization. The receiving Role is provided by its
actual matching face, without a receiver-existence or closure premise. -/
theorem matched_source_receiver (sender receiver : Role)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender))
    (hrecv : sourceFaces receiver d.opposite = some p) :
    recvR p = RT.role receiver ∧ inputPort receiver = p ∧
      inDir (inputPort receiver) = d.opposite :=
  matched_port_receiver receiver d p (source_outgoing sender d p hsend hne) hrecv

/-- The same native predecessor after the installed CBP direction frame.
The two semantic faces still explicitly carry the identical Port; no string
equality is silently converted to Port equality. -/
theorem matched_source_pred (k : Fin 4) (sender receiver : Index)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role))
    (hrecv : sourceFaces receiver.role d.opposite = some p) :
    pred k receiver = (σk k d).opposite := by
  have hi := (matched_source_receiver sender.role receiver.role d p hsend hne hrecv).2.2
  rw [pred, hi, σk_opp]

end Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation.inputPort_of_recvR
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation.source_face_orientation
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedOrientation.matched_source_pred
