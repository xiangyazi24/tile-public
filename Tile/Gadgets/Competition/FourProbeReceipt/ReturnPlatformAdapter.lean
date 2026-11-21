/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.FourProbeReceipt.Trace
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnPlatformSchedule

/-!
# FourProbe receipt-to-platform adapter

This module identifies every entry of the standalone winner-receipt schedule
with its exact role in the composed `ReturnPlatform` carrier.  In particular,
the final standalone `.receiptExit _ .second` entry is replaced by the patched
platform launcher, whose next geometric neighbor is the underpass rail head
and whose fresh rail-entry faces form the declared positive bond.

The adapter preserves the trace-level fact that an unfinished losing probe may
still advance when the winner reaches the handoff.  It does not assert a global
attachment run, terminality, or completeness of the surrounding inventory.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.FourProbeReceipt

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Protocol
open Tile.Gadgets.CounterProbe.Protocol.Final

variable {S : System 3 ReceiptBridgeLabel} {C : Spec S}

private theorem roleMap_transit (kind : ReturnKind) (start count : ℕ) :
    (receiptBridgeTransitOriginsFrom kind start count).map
        returnPlatformRoleOfReceiptOrigin =
      (returnPlatformReceiptTransitRolesFrom kind start count).map some := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp [receiptBridgeTransitOriginsFrom,
        returnPlatformReceiptTransitRolesFrom,
        returnPlatformRoleOfReceiptOrigin, ih]

theorem roleMap_receiptOrigins (kind : ReturnKind) (width : ℕ) :
    (receiptBridgeOrigins kind width).map returnPlatformRoleOfReceiptOrigin =
      (returnPlatformReceiptRoles kind width).map some := by
  simp [receiptBridgeOrigins, receiptBridgePrefixOrigins,
    receiptBridgeTransitOrigins, receiptBridgeSuffixOrigins,
    receiptBridgeInOrigins, receiptBridgeFreshOrigins,
    returnPlatformReceiptRoles, returnPlatformReceiptInRoles,
    returnPlatformReceiptBridgeRoles, returnPlatformRoleOfReceiptOrigin,
    roleMap_transit]

theorem roleOf_origin_some_of_mem {kind : ReturnKind} {width : ℕ}
    {origin : ReceiptBridgeOrigin}
    (hmem : origin ∈ receiptBridgeOrigins kind width) :
    ∃ role ∈ returnPlatformReceiptRoles kind width,
      returnPlatformRoleOfReceiptOrigin origin = some role := by
  have hm : returnPlatformRoleOfReceiptOrigin origin ∈
      (receiptBridgeOrigins kind width).map returnPlatformRoleOfReceiptOrigin :=
    List.mem_map.mpr ⟨origin, hmem, rfl⟩
  rw [roleMap_receiptOrigins] at hm
  rcases List.mem_map.mp hm with ⟨role, hrole, heq⟩
  exact ⟨role, hrole, heq.symm⟩

abbrev ReturnPlatformMove :=
  Geometry.Position 3 × TileType 3 (GluePort ReturnPlatformGlue)

def liftReceiptEntry?
    (entry : Geometry.Position 3 × ReceiptBridgeOrigin) :
    Option ReturnPlatformMove :=
  (returnPlatformRoleOfReceiptOrigin entry.2).map fun role =>
    (entry.1, returnPlatformTile role)

theorem liftReceiptEntry?_eq_some_of_mem
    {kind : ReturnKind} {width : ℕ}
    {entry : Geometry.Position 3 × ReceiptBridgeOrigin}
    (hmem : entry.2 ∈ receiptBridgeOrigins kind width) :
    ∃ role ∈ returnPlatformReceiptRoles kind width,
      liftReceiptEntry? entry = some (entry.1, returnPlatformTile role) := by
  rcases roleOf_origin_some_of_mem hmem with ⟨role, hrole, hmap⟩
  exact ⟨role, hrole, by simp [liftReceiptEntry?, hmap]⟩

theorem receiptEntry_origin_mem (C : Spec S) (winner : Side)
    (cursor : Fin (receiptStepCount C winner + 1)) :
    (receiptEntry C winner cursor).2 ∈
      receiptBridgeOrigins (C.receiptKind winner) (C.receiptWidth winner) := by
  have hentry : receiptEntry C winner cursor ∈ receiptSchedule C winner := by
    unfold receiptEntry
    exact List.get_mem (receiptSchedule C winner) _
  have hmapped : (receiptEntry C winner cursor).2 ∈
      (receiptSchedule C winner).map Prod.snd :=
    List.mem_map.mpr ⟨receiptEntry C winner cursor, hentry, rfl⟩
  rw [receiptSchedule,
    receiptBridgeSchedule_origins (C.receiptKind winner)
      (C.receiptPlane winner) (C.receiptWidth winner)] at hmapped
  exact hmapped

theorem lift_receiptEntry_eq_some (C : Spec S) (winner : Side)
    (cursor : Fin (receiptStepCount C winner + 1)) :
    ∃ role ∈ returnPlatformReceiptRoles
        (C.receiptKind winner) (C.receiptWidth winner),
      liftReceiptEntry? (receiptEntry C winner cursor) =
        some ((receiptEntry C winner cursor).1, returnPlatformTile role) :=
  liftReceiptEntry?_eq_some_of_mem (receiptEntry_origin_mem C winner cursor)

/-- The patched receipt launcher and the underpass rail head are consecutive
entries at the exact splice indices of the composed platform schedule. -/
theorem returnPlatformSchedule_receiptExitSecond_railHead_getElem?
    (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    (returnPlatformSchedule kind plane width)[20 * width + 14]? =
        some (finalReceiptHeadCell plane width,
          .receiptExit kind .second) ∧
      (returnPlatformSchedule kind plane width)[20 * width + 15]? =
        some (finalTypedRailCell plane width 0,
          .rail (.head kind)) := by
  constructor
  · rw [returnPlatformSchedule, List.getElem?_zip_eq_some]
    constructor
    · rw [returnPlatformCells, List.append_assoc,
        List.getElem?_append_left (by
          rw [length_finalDetouredReceiptPath]
          omega)]
      rw [show 20 * width + 14 =
          (finalDetouredReceiptPath plane width).length - 1 by
        rw [length_finalDetouredReceiptPath]
        omega]
      rw [← List.getLast?_eq_getElem?, finalDetouredReceiptPath_last]
    · rw [returnPlatformRoles, List.append_assoc,
        List.getElem?_append_left (by
          rw [length_returnPlatformReceiptRoles]
          omega)]
      rw [show 20 * width + 14 =
          (returnPlatformReceiptRoles kind width).length - 1 by
        rw [length_returnPlatformReceiptRoles]
        omega]
      rw [← List.getLast?_eq_getElem?, returnPlatformReceiptRoles_last]
  · rw [returnPlatformSchedule, List.getElem?_zip_eq_some]
    constructor
    · rw [returnPlatformCells, List.append_assoc,
        List.getElem?_append_right (by
          rw [length_finalDetouredReceiptPath])]
      simp only [length_finalDetouredReceiptPath, Nat.sub_self]
      rw [List.getElem?_append_left (by
        rw [length_finalDetouredRailPath]
        omega)]
      rw [← List.head?_eq_getElem?, finalDetouredRailPath_head]
    · rw [returnPlatformRoles, List.append_assoc,
        List.getElem?_append_right (by
          rw [length_returnPlatformReceiptRoles])]
      simp only [length_returnPlatformReceiptRoles, Nat.sub_self]
      rw [List.getElem?_append_left (by
        rw [length_returnPlatformRailRoles]
        omega)]
      rw [← List.head?_eq_getElem?, returnPlatformRailRoles_head]

private theorem receiptEntry_last_eq_getLast (C : Spec S) (winner : Side) :
    receiptEntry C winner (Fin.last (receiptStepCount C winner)) =
      (receiptSchedule C winner).getLast
        (by
          intro heq
          have hlen := length_receiptSchedule C winner
          rw [heq] at hlen
          simp at hlen) := by
  let hne : receiptSchedule C winner ≠ [] := by
    intro heq
    have hlen := length_receiptSchedule C winner
    rw [heq] at hlen
    simp at hlen
  have hindex :
      Fin.cast (length_receiptSchedule C winner).symm
          (Fin.last (receiptStepCount C winner)) =
        ⟨(receiptSchedule C winner).length - 1,
          by
            have hpos : 0 < (receiptSchedule C winner).length :=
              by
                cases hs : receiptSchedule C winner with
                | nil => exact absurd hs hne
                | cons head tail => simp
            omega⟩ := by
    apply Fin.ext
    change receiptStepCount C winner =
      (receiptSchedule C winner).length - 1
    have hlen := length_receiptSchedule C winner
    omega
  rw [receiptEntry, hindex, List.get_eq_getElem,
    ← List.getLast_eq_getElem hne]

theorem winnerHandoffMove_position (C : Spec S) (winner : Side) :
    (winnerHandoffMove C winner).1 =
      finalReceiptHeadCell (C.receiptPlane winner) (C.receiptWidth winner) := by
  rw [winnerHandoffMove, physicalOfReceiptEntry,
    receiptEntry_last_eq_getLast]
  have hmap := receiptBridgeSchedule_cells (C.receiptKind winner)
    (C.receiptPlane winner) (C.receiptWidth winner)
  have hlast := congrArg List.getLast? hmap
  rw [List.getLast?_map, finalDetouredReceiptPath_last] at hlast
  exact Option.some.inj hlast

theorem winnerHandoffEntry_position (C : Spec S) (winner : Side) :
    (receiptEntry C winner
        (Fin.last (receiptStepCount C winner))).1 =
      finalReceiptHeadCell (C.receiptPlane winner) (C.receiptWidth winner) := by
  simpa [winnerHandoffMove, physicalOfReceiptEntry] using
    winnerHandoffMove_position C winner

theorem winnerHandoff_origin (C : Spec S) (winner : Side) :
    (receiptEntry C winner (Fin.last (receiptStepCount C winner))).2 =
      .base (.receiptExit (C.receiptKind winner) .second) := by
  rw [receiptEntry_last_eq_getLast]
  have hne : receiptSchedule C winner ≠ [] := by
    intro heq
    have hlen := length_receiptSchedule C winner
    rw [heq] at hlen
    simp at hlen
  have hlastOrigins :
      (receiptBridgeOrigins (C.receiptKind winner)
        (C.receiptWidth winner)).getLast? =
          some (.base (.receiptExit (C.receiptKind winner) .second)) := by
    simp [receiptBridgeOrigins, receiptBridgeSuffixOrigins]
  have hmap := receiptBridgeSchedule_origins (C.receiptKind winner)
    (C.receiptPlane winner) (C.receiptWidth winner)
  have hlast := congrArg List.getLast? hmap
  rw [List.getLast?_map, hlastOrigins] at hlast
  have hneSchedule :
      receiptBridgeSchedule (C.receiptKind winner)
        (C.receiptPlane winner) (C.receiptWidth winner) ≠ [] := by
    simpa [receiptSchedule] using hne
  rw [List.getLast?_eq_some_getLast hneSchedule] at hlast
  have hfinal :
      (receiptBridgeSchedule (C.receiptKind winner)
        (C.receiptPlane winner) (C.receiptWidth winner)
        |>.getLast hneSchedule).2 =
          .base (.receiptExit (C.receiptKind winner) .second) := by
    exact Option.some.inj (by simpa using hlast)
  simpa [receiptSchedule] using hfinal

def winnerLauncherMove (C : Spec S) (winner : Side) : ReturnPlatformMove :=
  (finalReceiptHeadCell (C.receiptPlane winner) (C.receiptWidth winner),
    returnPlatformTile (.receiptExit (C.receiptKind winner) .second))

def winnerRailHeadMove (C : Spec S) (winner : Side) : ReturnPlatformMove :=
  (finalTypedRailCell (C.receiptPlane winner) (C.receiptWidth winner) 0,
    returnPlatformTile (.rail (.head (C.receiptKind winner))))

/-- The rail head is exactly one `finalUp` step from the patched launcher. -/
theorem winnerRailHead_position_eq_finalUp (C : Spec S) (winner : Side) :
    (winnerRailHeadMove C winner).1 =
      Geometry.Position.translate finalUp.step
        (winnerLauncherMove C winner).1 := by
  simp [winnerRailHeadMove, winnerLauncherMove, finalReceiptHeadCell,
    finalTypedRailCell, finalRailHeadLane]

theorem winnerHandoff_lifts_to_launcher (C : Spec S) (winner : Side) :
    liftReceiptEntry?
        (receiptEntry C winner (Fin.last (receiptStepCount C winner))) =
      some (winnerLauncherMove C winner) := by
  simp only [liftReceiptEntry?, winnerHandoff_origin,
    returnPlatformRoleOfReceiptOrigin, Option.map_some]
  rw [winnerHandoffEntry_position]
  rfl

theorem winnerLauncher_up_face (C : Spec S) (winner : Side) :
    (winnerLauncherMove C winner).2 finalUp =
      some (.inr (.entry (C.receiptKind winner))) := by
  simp [winnerLauncherMove, returnPlatformTile, returnPlatformTwoPorts,
    finalUp, finalInward]

theorem winnerRailHead_down_face (C : Spec S) (winner : Side) :
    (winnerRailHeadMove C winner).2 finalDown =
      some (.inr (.entry (C.receiptKind winner))) := by
  simp [winnerRailHeadMove, returnPlatformTile, liftUnderpassRailTile,
    liftUnderpassRailPort, underpassRailTile, underpassRailTwoPorts,
    finalDown]

theorem winnerLauncher_railHead_adjacent (C : Spec S) (winner : Side) :
    Geometry.Adjacent (winnerLauncherMove C winner).1
      (winnerRailHeadMove C winner).1 :=
  detouredReceipt_last_adjacent_detouredRail_head
    (C.receiptPlane winner) (C.receiptWidth winner)

theorem winnerLauncher_railHead_bond (C : Spec S) (winner : Side) :
    ReturnPlatformBonded (.receiptExit (C.receiptKind winner) .second)
      (.rail (.head (C.receiptKind winner))) finalUp :=
  returnPlatform_receiptExitSecond_railHead_bond (C.receiptKind winner)

/-- Exact oriented static seam between the patched launcher and the first
underpass-rail tile.  This packages geometry, matching faces, and the declared
positive bond without asserting attachment enabledness or reachability. -/
theorem winnerLauncher_railHead_orientedSeam
    (C : Spec S) (winner : Side) :
    (winnerRailHeadMove C winner).1 =
        Geometry.Position.translate finalUp.step
          (winnerLauncherMove C winner).1 ∧
      (winnerLauncherMove C winner).2 finalUp =
        some (.inr (.entry (C.receiptKind winner))) ∧
      (winnerRailHeadMove C winner).2 finalUp.opposite =
        some (.inr (.entry (C.receiptKind winner))) ∧
      ReturnPlatformBonded (.receiptExit (C.receiptKind winner) .second)
        (.rail (.head (C.receiptKind winner))) finalUp := by
  refine ⟨winnerRailHead_position_eq_finalUp C winner,
    winnerLauncher_up_face C winner, ?_,
    winnerLauncher_railHead_bond C winner⟩
  simpa [finalUp, finalDown, Geometry.Direction.opposite,
    Geometry.AxisSign.opposite] using winnerRailHead_down_face C winner

/-- Appending the winner handoff does not change the first recorded claim. -/
@[simp]
theorem claimWinner?_append_winnerHandoff
    (events : List (Event C)) (winner : Side) :
    claimWinner? (events ++ [.winnerHandoff winner]) =
      claimWinner? events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp [claimWinner?, ih]

/-- Appending a winner handoff does not consume any loser continuation. -/
@[simp]
theorem loserContinuationCount_append_winnerHandoff
    (events : List (Event C)) (winner loser : Side) :
    loserContinuationCount loser (events ++ [.winnerHandoff winner]) =
      loserContinuationCount loser events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp [loserContinuationCount, ih]

/-- The absolute loser cursor is unchanged by a winner handoff. -/
@[simp]
theorem loserCursor_append_winnerHandoff
    (C : Spec S) (events : List (Event C)) (winner loser : Side) :
    loserCursor C (events ++ [.winnerHandoff winner]) loser =
      loserCursor C events loser := by
  simp [loserCursor, bodyCursor]

/-- An unfinished losing probe remains syntactically available after the
accepted winner-handoff event has been appended. -/
theorem loser_remains_available_after_handoff
    (C : Spec S) (events : List (Event C)) (winner loser : Side)
    (hclaim : claimWinner? events = some winner)
    (hne : loser ≠ winner)
    (hloser : loserCursor C events loser <
      (C.race.probePlan loser).length) :
    (eventOfKey? C (events ++ [.winnerHandoff winner])
      (.loserContinuation loser)).isSome = true := by
  simp [eventOfKey?, claimWinner?_append_winnerHandoff,
    hclaim, hne, loserCursor_append_winnerHandoff, hloser]

theorem handoff_and_loser_remain_independent
    (C : Spec S) (events : List (Event C)) (winner loser : Side)
    (hclaim : claimWinner? events = some winner)
    (hreceipt : receiptCount winner events = receiptStepCount C winner)
    (hnoHandoff : handoffSeen winner events = false)
    (hne : loser ≠ winner)
    (hloser : loserCursor C events loser < (C.race.probePlan loser).length) :
    eventOfKey? C events (.winnerHandoff winner) =
        some (.winnerHandoff winner) ∧
      (eventOfKey? C events (.loserContinuation loser)).isSome = true :=
  handoff_after_receipt_with_unfinished_loser_accepted C events winner loser
    hclaim hreceipt hnoHandoff hne hloser

/-- The handoff is accepted in the original prefix and, after it is appended,
an unfinished losing probe remains available. -/
theorem handoff_then_loser_remain_independent
    (C : Spec S) (events : List (Event C)) (winner loser : Side)
    (hclaim : claimWinner? events = some winner)
    (hreceipt : receiptCount winner events = receiptStepCount C winner)
    (hnoHandoff : handoffSeen winner events = false)
    (hne : loser ≠ winner)
    (hloser : loserCursor C events loser <
      (C.race.probePlan loser).length) :
    eventOfKey? C events (.winnerHandoff winner) =
        some (.winnerHandoff winner) ∧
      (eventOfKey? C (events ++ [.winnerHandoff winner])
        (.loserContinuation loser)).isSome = true := by
  constructor
  · exact (handoff_and_loser_remain_independent C events winner loser
      hclaim hreceipt hnoHandoff hne hloser).1
  · exact loser_remains_available_after_handoff C events winner loser
      hclaim hne hloser

end Tile.Gadgets.Competition.FourProbeReceipt

#check Tile.Gadgets.Competition.FourProbeReceipt.roleMap_receiptOrigins
#check Tile.Gadgets.Competition.FourProbeReceipt.lift_receiptEntry_eq_some
#check
  Tile.Gadgets.Competition.FourProbeReceipt.returnPlatformSchedule_receiptExitSecond_railHead_getElem?
#check Tile.Gadgets.Competition.FourProbeReceipt.winnerHandoff_lifts_to_launcher
#check Tile.Gadgets.Competition.FourProbeReceipt.winnerRailHead_position_eq_finalUp
#check Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_adjacent
#check Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_bond
#check Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_orientedSeam
#check Tile.Gadgets.Competition.FourProbeReceipt.handoff_and_loser_remain_independent
#check Tile.Gadgets.Competition.FourProbeReceipt.loser_remains_available_after_handoff
#check Tile.Gadgets.Competition.FourProbeReceipt.handoff_then_loser_remain_independent

#print axioms Tile.Gadgets.Competition.FourProbeReceipt.roleMap_receiptOrigins
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.lift_receiptEntry_eq_some
#print axioms
  Tile.Gadgets.Competition.FourProbeReceipt.returnPlatformSchedule_receiptExitSecond_railHead_getElem?
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.winnerHandoff_lifts_to_launcher
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.winnerRailHead_position_eq_finalUp
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_adjacent
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_bond
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.winnerLauncher_railHead_orientedSeam
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.handoff_and_loser_remain_independent
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.loser_remains_available_after_handoff
#print axioms Tile.Gadgets.Competition.FourProbeReceipt.handoff_then_loser_remain_independent
