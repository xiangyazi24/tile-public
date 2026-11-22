/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes
import Tile.MW17.Compatibility.Theorems.ATAM_TerminalExtension
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

/-! Literal theorem TYPE receipt inputs.
Expected propositions come only from the pinned literal signature definitions. -/

#literal_signature_receipt Tile.ATAM.System.exists_enabledCandidate_iff_not_terminal Tile.ATAM.System.mw17Signature_exists_enabledCandidate_iff_not_terminal as MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_enabledCandidate_iff_not_terminal
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_enabledCandidate_iff_not_terminal

#literal_signature_receipt Tile.ATAM.System.candidateCode_injective
    Tile.ATAM.System.mw17Signature_candidateCode_injective as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_candidateCode_injective
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_candidateCode_injective

namespace Tile.ATAM.System
#literal_signature_receipt exists_enabledCode Tile.ATAM.System.mw17Signature_exists_enabledCode as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_enabledCode
end Tile.ATAM.System
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_enabledCode

#literal_signature_receipt Tile.ATAM.System.selectedCandidate_code
    Tile.ATAM.System.mw17Signature_selectedCandidate_code as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_code
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_code

#literal_signature_receipt Tile.ATAM.System.selectedCandidate_enabled
    Tile.ATAM.System.mw17Signature_selectedCandidate_enabled as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_enabled
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_enabled

#literal_signature_receipt Tile.ATAM.System.selectedCandidate_min
    Tile.ATAM.System.mw17Signature_selectedCandidate_min as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_min
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_selectedCandidate_min

#literal_signature_receipt Tile.ATAM.System.greedyAdvance_of_enabled
    Tile.ATAM.System.mw17Signature_greedyAdvance_of_enabled as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyAdvance_of_enabled
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyAdvance_of_enabled

#literal_signature_receipt Tile.ATAM.System.oneStep_greedyAdvance
    Tile.ATAM.System.mw17Signature_oneStep_greedyAdvance as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_oneStep_greedyAdvance
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_oneStep_greedyAdvance

#literal_signature_receipt Tile.ATAM.System.greedyAdvance_of_terminal
    Tile.ATAM.System.mw17Signature_greedyAdvance_of_terminal as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyAdvance_of_terminal
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyAdvance_of_terminal

#literal_signature_receipt Tile.ATAM.System.greedyState_zero
    Tile.ATAM.System.mw17Signature_greedyState_zero as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyState_zero
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyState_zero

#literal_signature_receipt Tile.ATAM.System.greedyState_succ
    Tile.ATAM.System.mw17Signature_greedyState_succ as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyState_succ
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyState_succ

#literal_signature_receipt Tile.ATAM.System.finiteProduces_greedyState
    Tile.ATAM.System.mw17Signature_finiteProduces_greedyState as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_finiteProduces_greedyState
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_finiteProduces_greedyState

#literal_signature_receipt Tile.ATAM.System.finite_terminalExtension_of_exists Tile.ATAM.System.mw17Signature_finite_terminalExtension_of_exists as MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_finite_terminalExtension_of_exists
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_finite_terminalExtension_of_exists

#literal_signature_receipt Tile.ATAM.System.enabledCandidate_greedyState_of_never_terminal Tile.ATAM.System.mw17Signature_enabledCandidate_greedyState_of_never_terminal as MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_enabledCandidate_greedyState_of_never_terminal
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_enabledCandidate_greedyState_of_never_terminal

#literal_signature_receipt Tile.ATAM.System.greedyChoice_enabled
    Tile.ATAM.System.mw17Signature_greedyChoice_enabled as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_enabled
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_enabled

#literal_signature_receipt Tile.ATAM.System.greedyChoice_min
    Tile.ATAM.System.mw17Signature_greedyChoice_min as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_min
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_min

#literal_signature_receipt Tile.ATAM.System.greedyChoice_placed_next
    Tile.ATAM.System.mw17Signature_greedyChoice_placed_next as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_placed_next
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_placed_next

#literal_signature_receipt Tile.ATAM.System.greedyChoice_ne_of_lt
    Tile.ATAM.System.mw17Signature_greedyChoice_ne_of_lt as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_ne_of_lt
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyChoice_ne_of_lt

#literal_signature_receipt Tile.ATAM.System.greedyOmega_limit_terminal
    Tile.ATAM.System.mw17Signature_greedyOmega_limit_terminal as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyOmega_limit_terminal
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_greedyOmega_limit_terminal

#literal_signature_receipt Tile.ATAM.System.omega_terminalExtension_of_never Tile.ATAM.System.mw17Signature_omega_terminalExtension_of_never as MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_omega_terminalExtension_of_never
#print axioms MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_omega_terminalExtension_of_never

#literal_signature_receipt Tile.ATAM.System.exists_terminalExtension
    Tile.ATAM.System.mw17Signature_exists_terminalExtension as
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_terminalExtension
#print axioms
    MW17.Compatibility.TheoremChecks.ATAM_TerminalExtension.ATAM_System_exists_terminalExtension

