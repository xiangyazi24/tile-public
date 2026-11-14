/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIncomingReadCover
import Tile.Section4.Round3.R5StarIncomingExitCap
import Tile.Section4.Round3.R5StarInitialGateCover
import Tile.Section4.Round3.R5StarSeedEntryMaterial

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original Q6 cut need at an actual entry has an actual source
recipe. The raw seed arm and all five incoming cut arms retain the caller's
same need index; entry itself supplies the initial column and source index. -/
theorem q6_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have first : column.val = 0 ∧ index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases parent : (raw.parent c).atom.ref with
  | seed a =>
    exact R5StarSeedEntryMaterial.seed_entry_cover T c hc reg edge
      context column index registered a parent i
  | birth m =>
    have member := List.get_mem (needs hcode hseed (.receiver context .q6)) i
    have listed : (needs hcode hseed (.receiver context .q6)).get i ∈
        (Tdn12Q6serJoin.entryOcc (receiverC code.tiles.length)
          (receiverM code.tiles.length) context.fields).toList.map
            (fun point => (⟨.cut, context.place point⟩ : Need)) := by
      simpa only [needs, receiverNeeds, ReceiverContext.C, ReceiverContext.M] using member
    obtain ⟨point, pointMem, sameNeed⟩ := List.mem_map.mp listed
    have site : ((needs hcode hseed (.receiver context .q6)).get i).position =
        context.place point := (congrArg Need.position sameNeed).symm
    have inside := Finset.mem_toList.mp pointMem
    simp only [Tdn12Q6serJoin.entryOcc, Finset.mem_union, Finset.mem_singleton] at inside
    rcases inside with (((read | exits) | cap) | gate) | stop
    · exact R5StarIncomingReadCover.incoming_read_cut_branch T c hc reg edge
        context column index registered entry m parent i point read site
    · obtain ⟨j, bound, equal⟩ := Finset.mem_image.mp exits
      apply R5StarIncomingExitCap.incoming_exit_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i j
        (Finset.mem_range.mp bound)
      exact site.trans (congrArg context.place equal.symm)
    · exact R5StarIncomingExitCap.incoming_cap_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i
        (site.trans (congrArg context.place cap))
    · exact R5StarInitialGateCover.initial_gate_branch T c hc reg edge
        context column index registered first.1 first.2 i
        (site.trans (congrArg context.place gate))
    · exact R5StarTdnRouteWriters.incoming_stop_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i
        (site.trans (congrArg context.place stop))

/-- The entire Q6 family in the original EntryRecipeCover binders.
The exact stage equality recovers the actual receiver context and transports
the whole dependent needs family, including its unchanged requested index. -/
theorem q6_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (context : ReceiverContext code)
    (hstage : stage reg.source = some (.receiver context .q6))
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.receiver _ .q6) => true | _ => false) hstage
  cases registered : reg.source with
  | receiver actual role =>
    cases role
    case q6 column index =>
      have same : (Stage.receiver actual .q6 : Stage code) = .receiver context .q6 := by
        simpa only [registered, stage, Option.some.injEq] using hstage
      have actualCover := q6_entry_cover T c hc reg edge
        actual column index registered entry
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp [registered, stage] at tag
  | selectStation after choice => simp [registered, stage] at hstage
  | selectReturn after choice => simp [registered, stage] at hstage
  | outgoing after => simp [registered, stage] at hstage
  | dispatch after => cases hs : after.source <;> simp [registered, stage, hs] at tag

#check @q6_entry_cover
#check @q6_family_cover
#print axioms q6_entry_cover
#print axioms q6_family_cover

end
end Tile.Section4.Round3.R5StarQ6EntryRecipeCover
