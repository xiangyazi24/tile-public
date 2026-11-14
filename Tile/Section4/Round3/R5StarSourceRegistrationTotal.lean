/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
DS-SOURCE-REGISTRATION-TOTAL.

Total assembly of the original `R5StarBirthStep.SourceRegistration` from the
already-proved group producers.  The TRV route (`.travelRoute`) is the single
remaining group and is exposed as the only explicit input `TrvRouteGroup`,
whose binders are exactly those of DS1's `raw_trv_route_admitted`
(`CX/ds/TASK-TRV-ROUTE-ADMITTED-20261019.md`).  The moment DS1 lands that
theorem, `sourceRegistration_of_trv` applied to it is unconditional.

No new mathematical premise is introduced: every other source class is
discharged by the existing checked producer at its exact original statement.
-/
import Tile.Section4.Round3.R5StarTrvRouteAdmitted
import Tile.Section4.Round3.R5StarActualSeedAdmission
import Tile.Section4.Round3.R5StarRelativeExtension
import Tile.Section4.Round3.R5StarSelectStationRegistration
import Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration
import Tile.Section4.Round3.R5StarDispatchAdmission
import Tile.Section4.Round3.R5StarOddOutRegistration
import Tile.Section4.Round3.R5StarOutReturnRegistration
import Tile.Section4.Round3.R5StarBtermLiftRegistration
import Tile.Section4.Round3.R5StarLftCopyRegistration
import Tile.Section4.Round3.R5StarTrvStationRegistration
import Tile.Section4.Round3.R5StarDelayStationRegistration
import Tile.Section4.Round3.R5StarDelayIdleRegistration
import Tile.Section4.Round3.R5StarDelayNewRegistration
import Tile.Section4.Round3.R5StarDelayTailRegistration
import Tile.Section4.Round3.R5StarTdmStationRegistration
import Tile.Section4.Round3.R5StarTdmRouteRegistration
import Tile.Section4.Round3.R5StarTdnStationRegistration
import Tile.Section4.Round3.R5StarTdnRouteRegistration

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSourceRegistrationTotal

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep R5StarSeamLifts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-! ## The single remaining group: the original TRAVEL route source class -/

/-- The TRV-route group statement: exactly the binders and conclusion of DS1's
`raw_trv_route_admitted` for the original `.travelRoute` source piece.  It is a
temporary reduction interface (never a ledger item) and is discharged by DS1's
endpoint. -/
abbrev TrvRouteGroup (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (hist : SourceHistory code hcode hseed st)
    (raw : RawSkeleton hist) (N : Nat) (T : Tower raw N)
    (c : hist.NonseedOccurrence) (hc : hist.rank c = N)
    (a : hist.NonseedOccurrence) (ha : hist.rank a < hist.rank c)
    (parent : (raw.parent c).atom.ref = .birth (hist.rank a))
    (r : R5StarOutgoingSource.Occurrence)
    (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : R5StarOutgoingSource.WordVersion)
    (p : DelayStructuralControl.Parity) (mode : TravelTrvR5Key.Mode)
    (k : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey
      (R5StarOutgoingSource.Engine.finalState (.travel mode) word.bits) = some (.live k))
    (source : r.source = .travelRoute word p mode k live),
    Admitted raw c (prevOf T c hc)

/-! ## The actual birth occurrence of a raw parent birth reference -/

/-- An actual raw parent birth reference of a nonseed occurrence names an actual
earlier nonseed occurrence of the same history (the split used inside the
original history, from `atom.earlier`). -/
theorem parent_birth_occurrence (raw : RawSkeleton history)
    (c : history.NonseedOccurrence) (k : Nat)
    (href : (raw.parent c).atom.ref = .birth k) :
    ∃ a : history.NonseedOccurrence,
      history.rank a = k ∧ history.rank a < history.rank c := by
  have earlier := (raw.parent c).atom.earlier
  rw [href] at earlier
  have hk : k < history.rank c := by
    change k < history.rank c at earlier
    exact earlier
  cases history with
  | finite placements run =>
    change Fin placements.length at c
    change k < c.val at hk
    have hklen : k < placements.length := lt_trans hk c.isLt
    let a : Fin placements.length := ⟨k, hklen⟩
    refine ⟨a, ?_, ?_⟩
    · change a.val = k
      rfl
    · change a.val < c.val
      exact hk
  | omega source trace finish_eq =>
    change Nat at c
    change k < c at hk
    refine ⟨k, rfl, ?_⟩
    change k < c
    exact hk

/-! ## Total admission at one occurrence -/

/-- Every original source class of the registered parent is admitted by its
checked producer.  The only case not covered by the leaves is the TRAVEL route,
handled by the explicit group `h`. -/
theorem admitted_of_trv (h : TrvRouteGroup code hcode hseed)
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n) :
    Admitted raw c (prevOf T c hc) := by
  cases href : (raw.parent c).atom.ref with
  | seed a =>
      exact R5StarActualSeedAdmission.raw_seed_admitted raw c (prevOf T c hc) a href
  | birth m =>
      obtain ⟨a, hrank, hlt⟩ := parent_birth_occurrence raw c m href
      have hpar : (raw.parent c).atom.ref = .birth (history.rank a) := by
        rw [← hrank] at href
        exact href
      cases hsrc : (prevOf T c hc a hlt).source with
      | receiver context role =>
          exact R5StarRelativeExtension.raw_receiver_admitted
            raw T c hc a hlt hpar context role hsrc
      | selectStation role choice =>
          exact R5StarSelectStationRegistration.raw_select_station_admitted
            raw T c hc a hlt hpar role choice hsrc
      | selectReturn role choice =>
          by_cases terminal : role.extra = false ∧ role.index.val + 1 = role.moves.length
          · exact R5StarSelectReturnDispatchRegistration.select_return_dispatch_admitted
              raw n T c hc a hlt hpar role choice hsrc terminal.1 terminal.2
          · exact R5StarRelativeExtension.raw_select_return_admitted
              raw T c hc a hlt hpar role choice hsrc
      | dispatch d =>
          exact R5StarDispatchAdmission.raw_dispatch_admitted
            raw T c hc a hlt hpar d hsrc
      | outgoing r =>
          cases hpiece : r.source with
          | outStation word side odd col tr =>
              exact R5StarOddOutRegistration.raw_out_station_admitted
                raw T c hc a hlt hpar r hsrc word side odd col tr hpiece
          | outExtra word side odd exit =>
              exact R5StarOutReturnRegistration.raw_outgoing_return_admitted
                raw T c hc a hlt hpar r hsrc word side odd exit (Or.inl hpiece)
          | bterm word side odd exit =>
              exact R5StarBtermLiftRegistration.raw_bterm_admitted
                raw T c hc a hlt hpar r hsrc word side odd exit hpiece
          | lift1 word p key live =>
              exact R5StarLftCopyRegistration.raw_lift1_admitted
                raw T c hc a hlt hpar r hsrc word p key live hpiece
          | copy word p pass mode =>
              exact R5StarLftCopyRegistration.raw_copy_admitted
                raw T c hc a hlt hpar r hsrc word p pass mode hpiece
          | travelStation word p mode col =>
              exact R5StarTrvStationRegistration.SourceRoute.raw_trv_station_admitted
                raw T c hc a hlt hpar r hsrc word p mode col hpiece
          | travelRoute word p mode key live =>
              exact h finish history raw n T c hc a hlt hpar r hsrc
                word p mode key live hpiece
          | delayStation run col =>
              exact R5StarDelayStationRegistration.raw_delay_station_admitted
                raw T c hc a hlt hpar r hsrc run col hpiece
          | delayIdle run phase key =>
              exact R5StarDelayIdleRegistration.raw_delay_idle_admitted
                raw T c hc a hlt hpar r hsrc run phase key hpiece
          | delayNew run dep =>
              exact R5StarDelayNewRegistration.raw_delay_new_admitted
                raw T c hc a hlt hpar r hsrc run dep hpiece
          | delayTail run dep cont =>
              exact R5StarDelayTailRegistration.raw_delay_tail_admitted
                raw T c hc a hlt hpar r hsrc run dep cont hpiece
          | tdmStation word jm mu p col =>
              exact R5StarTdmStationRegistration.SourceRoute.raw_tdm_station_admitted
                raw T c hc a hlt hpar r hsrc word jm mu p col hpiece
          | tdmRoute word j mu p =>
              exact R5StarTdmRouteRegistration.raw_tdm_route_admitted
                raw T c hc a hlt hpar r hsrc word j mu p hpiece
          | tdnStation word jm p col =>
              exact R5StarTdnStationRegistration.SourceRoute.raw_tdn_station_admitted
                raw T c hc a hlt hpar r hsrc word jm p col hpiece
          | tdnRoute word j p =>
              exact R5StarTdnRouteRegistration.raw_tdn_route_admitted
                raw T c hc a hlt hpar r hsrc word j p hpiece

/-! ## The total theorem -/

/-- DS1's exact endpoint shape (with `finish`/`history` implicit, as in the
TASK-TRV-ROUTE-ADMITTED signature) yields the group definitionally.  This
pins the interface: the moment DS1's `raw_trv_route_admitted` lands, the
unconditional theorem is
`sourceRegistration_of_trv R5StarTrvRouteAdmitted.raw_trv_route_admitted`. -/
theorem trvRouteGroup_of_raw
    (h : ∀ {finish : (simulator code hcode hseed).State}
      {history : SourceHistory code hcode hseed finish}
      (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
      (c : history.NonseedOccurrence) (hc : history.rank c = N)
      (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (parent : (raw.parent c).atom.ref = .birth (history.rank a))
      (r : R5StarOutgoingSource.Occurrence)
      (registered : (prevOf T c hc a ha).source = .outgoing r)
      (word : R5StarOutgoingSource.WordVersion)
      (p : DelayStructuralControl.Parity) (mode : TravelTrvR5Key.Mode)
      (k : TravelTrvR5Key.Key)
      (live : TravelTrvR5Control.finalKey
        (R5StarOutgoingSource.Engine.finalState (.travel mode) word.bits) = some (.live k))
      (source : r.source = .travelRoute word p mode k live),
      Admitted raw c (prevOf T c hc)) :
    TrvRouteGroup code hcode hseed :=
  fun st hist raw N T c hc a ha parent r registered word p mode k live source =>
    h raw T c hc a ha parent r registered word p mode k live source

/-- `SourceRegistration` from the single TRV-route group. -/
theorem sourceRegistration_of_trv (h : TrvRouteGroup code hcode hseed) :
    SourceRegistration code hcode hseed := by
  intro state hist raw n T c hc
  exact admitted_of_trv h raw T c hc

/-- **The original `SourceRegistration`, unconditionally**: the TRV-route group
is `R5StarTrvRouteAdmitted.raw_trv_route_admitted`. -/
theorem sourceRegistration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : SourceRegistration code hcode hseed :=
  sourceRegistration_of_trv
    (trvRouteGroup_of_raw R5StarTrvRouteAdmitted.raw_trv_route_admitted)

#check @sourceRegistration
#print axioms sourceRegistration

#check @TrvRouteGroup
#check @admitted_of_trv
#check @trvRouteGroup_of_raw
#check @sourceRegistration_of_trv
#print axioms parent_birth_occurrence
#print axioms admitted_of_trv
#print axioms trvRouteGroup_of_raw
#print axioms sourceRegistration_of_trv

end Tile.Section4.Round3.R5StarSourceRegistrationTotal
