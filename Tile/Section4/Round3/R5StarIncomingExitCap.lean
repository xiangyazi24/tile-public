/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Verified by the designated CHECK; source-derived scoped result. aggregate. Includes the exact frozen checkpoint-16 source
(SHA256 f4048ac65a6cae32702d244f2bd96282b6399783f1249cd8d5bf7f4f199369c4)
as a checked embedded prerequisite, followed by the new exit/cap branch producers.
-/
import Tile.Section4.Round3.R5StarReceiverInput

/-
Verified by the designated CHECK; source-derived scoped result.
Pinned source: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Actual same-piece/frame TDN route writers from corrected tower chronology.
The designated CHECK verified this embedded helper. Static list membership is kept distinct from
an actual earlier registered source writer.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarBlockedOccupied

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnRouteWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarBlockedOccupied
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty strict route prefix can only descend through a serial
edge of the identical TDN route and frame. All joins start at index zero;
pending row refinement is confined to OUT stations. -/
theorem route_prior_shape {before after : Occurrence}
    (edge : SourceSuccessor before after) (word : WordVersion) (pass : Fin 12)
    (parity : Bool) (piece : after.source = .tdnRoute word pass parity)
    (q : Position 3)
    (member : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after).prior) :
    before.source = after.source ∧ before.frame = after.frame := by
  rcases edge.graph with ⟨source, frame, _, _⟩ | ⟨_, _, refine, _⟩ |
      ⟨_, _, _, first, _⟩ | ⟨_, _, first, _⟩
  · exact ⟨source, frame⟩
  · cases hb : before.source <;> simp [PendingRefinement, hb, piece] at refine
  · change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun move => after.frame.place move.1) at member
    rw [first] at member
    exact (take_zero_map member).elim
  · change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun move => after.frame.place move.1) at member
    rw [first] at member
    exact (take_zero_map member).elim

/-- Every strict prefix cell of an actual registered TDN route has an
actual earlier registered writer of that same whole route and frame. -/
theorem route_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (route : Occurrence), (T.1 p hp).source = .outgoing route →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      route.source = .tdnRoute word pass parity →
      ∀ q ∈ (AuthSource.outgoing (code := code) (hcode := hcode)
          (hseed := hseed) route).prior,
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (writer : Occurrence),
          (T.1 a (lt_trans ha hp)).source = .outgoing writer ∧
          writer.source = route.source ∧ writer.frame = route.frame ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk route registered word pass parity piece q member
    obtain ⟨_, ⟨_, hseed, hbirth⟩, _, _⟩ := T.2 p hp
    cases parent : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseed a parent
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨before, hbefore, _, edge⟩ := hbirth m parent
      rw [registered] at edge
      generalize hregistered : (restrict T.1 p hp before hbefore).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        change q ∈ ((route.source.moves route.frame.turn).take route.index.val).map
          (fun move => route.frame.place move.1) at member
        rw [outgoingJoin_first successor.graph] at member
        exact (take_zero_map member).elim
      | outgoing previous _ successor =>
        obtain ⟨same, frame⟩ := route_prior_shape successor word pass parity piece q member
        rcases outgoing_prior_step successor member with prior | site
        · obtain ⟨a, ha, writer, hs, hw, hf, hsite⟩ :=
            ih (history.rank before) (hk ▸ hbefore) before (lt_trans hbefore hp) rfl
              previous hregistered word pass parity (same.trans piece) q prior
          exact ⟨a, lt_trans ha hbefore, writer, hs, hw.trans same, hf.trans frame, hsite⟩
        · exact ⟨before, hbefore, previous, hregistered, same, frame, site.symm⟩

/-- Completion of the actual route supplies every listed route cell at
or before its last registered occurrence, including the gate itself. -/
theorem completed_route_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (route : Occurrence) (registered : (T.1 p hp).source = .outgoing route)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : route.source = .tdnRoute word pass parity)
    (last : route.index.val + 1 = (route.source.moves route.frame.turn).length)
    (q : Position 3)
    (listed : q ∈ (route.source.moves route.frame.turn).map
      (fun move => route.frame.place move.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
      (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      writer.source = route.source ∧ writer.frame = route.frame ∧ writer.position = q := by
  have full : q ∈ ((route.source.moves route.frame.turn).take (route.index.val + 1)).map
      (fun move => route.frame.place move.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step route.index.isLt full with prior | site
  · obtain ⟨a, ha, writer, hs, hw, hf, hsite⟩ :=
      route_prior_writer T _ p hp rfl route registered word pass parity piece q prior
    exact ⟨a, le_of_lt ha, writer, hs, hw, hf, hsite⟩
  · exact ⟨p, le_rfl, route, registered, rfl, rfl, site.symm⟩

/-- Given the actual completed incoming gate and literal route-list
membership, the writer and auxiliary receipts are derived from the tower.
The remaining input is geometry only, not an assumed registered writer. -/
theorem incoming_route_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (context : ReceiverContext code) (gate : Occurrence)
    (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (gateRef : context.gate = gate.ref) (need : Need)
    (listed : need.position ∈ (gate.source.moves gate.frame.turn).map
      (fun move => gate.frame.place move.1)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨word, pass, parity, piece, _⟩ := R5StarPredSeams.handoff_q6_frame target
  obtain ⟨a, ha, writer, hs, same, frame, site⟩ :=
    completed_route_writer T p (hc ▸ hp) gate registered word pass parity piece last _ listed
  have earlier : history.rank a < history.rank c := lt_of_le_of_lt ha hp
  refine ⟨{
    recipe := .incoming context .q6 need True.intro gate writer target last gateRef
      (congrArg SourcePiece.context same) frame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source hsource
    have heq : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj hsource
    exact ⟨a, earlier, hs.trans heq⟩
  · intro source hsource
    simp only [Recipe.auxiliary, List.mem_singleton] at hsource
    subst source
    exact ⟨p, hp, registered⟩

#check incoming_route_cover
#print axioms route_prior_shape
#print axioms route_prior_writer
#print axioms completed_route_writer
#print axioms incoming_route_cover

/-- The inherited marker is an actual member of every literal TDN route
body. This directly reuses the source's proved marker_ent membership. -/
theorem route_marker_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (turn : Fin 4) :
    Tile.Checker.TreeStock.pos (-1) 25 (-3) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position, _⟩ := R5TdnRouteJ.marker_ent
  let mapTile := GlueLift.liftTile (d := 3) (R5TdnRouteJ.spellT pass parity)
  have hbody : R5TdnRouteJ.mvS mapTile (R5TdnRouteJ.sh32 0) entry ∈
      R5TdnRouteJ.routeBody mapTile word.bits.length :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨entry, member, rfl⟩))
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  simp only [R5TdnRouteJ.mvS, position, R5TdnRouteJ.sh32_zero, add_zero] <;> rfl

/-- The actual Q6 handoff frame places the inherited stop at the route's
literal sheared head marker; no independently assumed seam is required. -/
theorem incoming_stop_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame)) :
    context.place Q6serChainMaterial.drpStop ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame⟩ := R5StarPredSeams.handoff_q6_frame target
  have position : context.place Q6serChainMaterial.drpStop =
      gate.frame.place (Tile.Checker.TreeStock.pos (-1) 25 (-3)) := by
    rw [← R5StarPredSeams.firstFrame_place, frame, R5StarPredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> rfl
  rw [position]
  have marker : Tile.Checker.TreeStock.pos (-1) 25 (-3) ∈
      (gate.source.moves gate.frame.turn).map Prod.fst := by
    rw [piece]
    exact route_marker_mem word pass parity gate.frame.turn
  simpa only [List.map_map, Function.comp_def] using
    List.mem_map_of_mem (f := gate.frame.place) marker

/-- The actual outgoingReceiver branch supplies the Q6 stop recipe from
its real earlier route writer and the same real completed gate receipt. -/
theorem incoming_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (need : Need) (site : need.position = context.place Q6serChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨p, hp, _, predecessor⟩ := edge.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    apply incoming_route_cover T c hc p hp context gate beforeSource target last gateRef need
    rw [site]
    exact incoming_stop_listed context gate target

/-- Every requested Q6 need index on the stop branch has its own actual
incoming source cover; no choice of a different need index is used. -/
theorem incoming_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place Q6serChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_stop_cover T c hc reg edge context column index registered
    firstColumn first m parent _ site

#check incoming_stop_branch
#print axioms incoming_stop_branch

/-- The inherited stop is an inhabited literal need of this Q6 entry. -/
theorem q6_stop_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.place Q6serChainMaterial.drpStop⟩ : Need) ∈
      needs hcode hseed (.receiver context .q6) := by
  classical
  unfold needs receiverNeeds
  refine List.mem_map.mpr
    ⟨Q6serChainMaterial.drpStop, Finset.mem_toList.mpr ?_, rfl⟩
  simp [Tdn12Q6serJoin.entryOcc]

/-- An actual indexed current Q6 obligation with its derived incoming
source cover. The index is obtained from the literal need membership. -/
theorem incoming_stop_exists {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m) :
    ∃ i : Fin (needs hcode hseed (.receiver context .q6)).length,
      (needs hcode hseed (.receiver context .q6)).get i =
        ⟨.cut, context.place Q6serChainMaterial.drpStop⟩ ∧
      Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
        ((needs hcode hseed (.receiver context .q6)).get i)) := by
  classical
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    (q6_stop_need_mem (hcode := hcode) (hseed := hseed) context)
  refine ⟨i, hi, incoming_stop_cover T c hc reg edge context column index registered
    firstColumn first m parent _ ?_⟩
  rw [hi]

#check incoming_stop_exists
#print axioms route_marker_mem
#print axioms incoming_stop_listed
#print axioms incoming_stop_cover
#print axioms incoming_stop_exists

end Tile.Section4.Round3.R5StarTdnRouteWriters

namespace Tile.Section4.Round3.R5StarIncomingExitCap

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The nonfinal exit guard is this actual lower-middle route entry. -/
theorem lower_exit_entry : ∃ entry ∈ R5TdnRouteJ.eLo false,
    entry.c = (31, 19, -7) := by
  have slot : ((R5TdnRouteJ.eLo false).map R5TdnRouteJ.EntR.c)[34]? =
      some (31, 19, -7) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- The final cap is this actual lower-first route entry. -/
theorem lower_cap_entry : ∃ entry ∈ R5TdnRouteJ.eLo true,
    entry.c = (31, 18, -6) := by
  have slot : ((R5TdnRouteJ.eLo true).map R5TdnRouteJ.EntR.c)[32]? =
      some (31, 18, -6) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- Preserve the actual local entry through the reverse segment list. -/
theorem lower_entry_route {L : Type} [DecidableEq L]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 R5Lift1RouteJ.LR → Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 L)
    (n j : Nat) (bound : j < n) (entry : R5TdnRouteJ.EntR)
    (member : entry ∈ R5TdnRouteJ.eLo (decide (j + 1 = n))) :
    R5TdnRouteJ.mvS M (R5TdnRouteJ.sh32 (j : Int)) entry ∈
      R5TdnRouteJ.routeBody M n := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨j, ?_, ?_⟩
  · simpa using List.mem_range.mpr bound
  · exact List.mem_map.mpr ⟨entry, List.mem_append_left _ member, rfl⟩

/-- Q6's exit guard shifted by the actual handoff is the corresponding
sheared lower-route cell. This checks coordinates, not a matching face. -/
theorem exit_cell_shift (j : Nat) (final : Bool) :
    Tile.Checker.TreeStock.pos 0 17 (-7) +
        PassDriverChain.cp (j : Int) (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard final)) =
      R5OutBtermLiftJ.P
        ((if final then (31, 18, -6) else (31, 19, -7)) + R5TdnRouteJ.sh32 (j : Int)) := by
  cases final <;> funext d <;> fin_cases d
  · change (0 : Int) + (32 * (j : Int) + 31) = 31 + 32 * (j : Int)
    ring
  · rfl
  · rfl
  · change (0 : Int) + (32 * (j : Int) + 31) = 31 + 32 * (j : Int)
    ring
  · rfl
  · rfl

/-- Every actual lower segment writes its exact Q6 exit/cap coordinate. -/
theorem route_exit_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (turn : Fin 4) (j : Nat) (bound : j < word.bits.length) :
    Tile.Checker.TreeStock.pos 0 17 (-7) +
        PassDriverChain.cp (j : Int) (ProbeRowReset.posCell
          (PassDriverQ6ser.exitGuard (decide (j + 1 = word.bits.length)))) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  let final := decide (j + 1 = word.bits.length)
  have localEntry : ∃ entry ∈ R5TdnRouteJ.eLo final,
      entry.c = (if final then (31, 18, -6) else (31, 19, -7)) := by
    cases final
    · exact lower_exit_entry
    · exact lower_cap_entry
  obtain ⟨entry, member, position⟩ := localEntry
  let M := GlueLift.liftTile (d := 3) (R5TdnRouteJ.spellT pass parity)
  have hbody := lower_entry_route M word.bits.length j bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change R5OutBtermLiftJ.P (entry.c + R5TdnRouteJ.sh32 (j : Int)) = _
  rw [position]
  exact (exit_cell_shift j final).symm

/-- The handoff retains both its exact first frame and its word length. -/
theorem incoming_route_data (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame)) :
    ∃ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      gate.source = .tdnRoute word pass parity ∧
      context.firstFrame = gate.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) ∧
      context.fields.word.length = word.bits.length := by
  obtain ⟨word, pass, parity, piece, frame⟩ := R5StarPredSeams.handoff_q6_frame target
  obtain ⟨word', pass', parity', piece', bits⟩ := R5StarReceiverInput.handoff_q6 target
  have eq : word = word' := (SourcePiece.tdnRoute.inj (piece.symm.trans piece')).1
  refine ⟨word, pass, parity, piece, frame, ?_⟩
  rw [← context.word_eq, bits, ← eq]

/-- The actual incoming route includes every nonfinal Q6 exit guard. -/
theorem incoming_exit_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (j : Nat) (bound : j < context.fields.word.length - 1) :
    context.place (PassDriverChain.cp (j : Int)
        (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard false))) ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame, length⟩ := incoming_route_data context gate target
  have jlt : j < word.bits.length := by omega
  have notLast : j + 1 ≠ word.bits.length := by omega
  have localMember := route_exit_mem word pass parity gate.frame.turn j jlt
  have hfinal : decide (j + 1 = word.bits.length) = false := by simp [notLast]
  rw [hfinal] at localMember
  have placed := List.mem_map_of_mem (f := gate.frame.place) localMember
  rw [← R5StarPredSeams.firstFrame_place, frame, R5StarPredSeams.frame_shift_place, piece]
  simpa only [List.map_map, Function.comp_def] using placed

/-- The actual incoming route includes the final Q6 cap. -/
theorem incoming_cap_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame)) :
    context.place (Tdn12Q6serJoin.finalCap context.C context.M context.fields) ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame, length⟩ := incoming_route_data context gate target
  have nonempty : 0 < context.fields.word.length := by
    have h : context.fields.word.length = context.C + 2 := context.fields.full_length
    omega
  have bound : context.fields.word.length - 1 < word.bits.length := by omega
  have last : context.fields.word.length - 1 + 1 = word.bits.length := by omega
  have localMember := route_exit_mem word pass parity gate.frame.turn
    (context.fields.word.length - 1) bound
  have hfinal : decide (context.fields.word.length - 1 + 1 = word.bits.length) = true := by
    simp [last]
  rw [hfinal] at localMember
  have placed := List.mem_map_of_mem (f := gate.frame.place) localMember
  have castLast : ((context.fields.word.length - 1 : Nat) : Int) =
      (context.fields.word.length : Int) - 1 := by omega
  rw [castLast] at placed
  rw [← R5StarPredSeams.firstFrame_place, frame, R5StarPredSeams.frame_shift_place, piece]
  set_option backward.isDefEq.respectTransparency false in
  simpa only [Tdn12Q6serJoin.finalCap, List.map_map, Function.comp_def] using placed

#print axioms lower_exit_entry
#print axioms lower_cap_entry
#print axioms route_exit_mem
#print axioms incoming_exit_listed
#print axioms incoming_cap_listed


open R5StarTdnRouteWriters

/-- At the actual first Q6 entry, either exit/cap position branch obtains
its real route writer and real completed gate auxiliary from the tower. -/
theorem incoming_exit_cap_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (need : Need)
    (site : (∃ j < context.fields.word.length - 1,
        need.position = context.place (PassDriverChain.cp (j : Int)
          (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard false)))) ∨
      need.position = context.place
        (Tdn12Q6serJoin.finalCap context.C context.M context.fields)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨p, hp, _, predecessor⟩ := edge.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    apply incoming_route_cover T c hc p hp context gate beforeSource target last gateRef need
    rcases site with ⟨j, bound, position⟩ | position
    · rw [position]
      exact incoming_exit_listed context gate target j bound
    · rw [position]
      exact incoming_cap_listed context gate target

/-- Any requested unchanged need index in the nonfinal exit branch has
its own actual incoming source cover. -/
theorem incoming_exit_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (j : Nat) (bound : j < context.fields.word.length - 1)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place (PassDriverChain.cp (j : Int)
        (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard false)))) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_exit_cap_cover T c hc reg edge context column index registered
    firstColumn first m parent _ (Or.inl ⟨j, bound, site⟩)

/-- Any requested unchanged need index in the final cap branch has its
own actual incoming source cover. -/
theorem incoming_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place (Tdn12Q6serJoin.finalCap context.C context.M context.fields)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_exit_cap_cover T c hc reg edge context column index registered
    firstColumn first m parent _ (Or.inr site)

/-- Every nonfinal exit is an inhabited literal current Q6 need. -/
theorem q6_exit_need_mem (context : ReceiverContext code) (j : Nat)
    (bound : j < context.fields.word.length - 1) :
    (⟨.cut, context.place (PassDriverChain.cp (j : Int)
      (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard false)))⟩ : Need) ∈
      needs hcode hseed (.receiver context .q6) := by
  classical
  have exit : PassDriverChain.cp (j : Int)
      (ProbeRowReset.posCell (PassDriverQ6ser.exitGuard false)) ∈
      Tdn12Q6serJoin.nonfinalExitGuards context.C context.M context.fields :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr bound, rfl⟩
  unfold needs receiverNeeds
  refine List.mem_map.mpr ⟨_, Finset.mem_toList.mpr ?_, rfl⟩
  simp only [Tdn12Q6serJoin.entryOcc, Finset.mem_union]
  tauto

/-- The final cap is an inhabited literal current Q6 need. -/
theorem q6_cap_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.place
      (Tdn12Q6serJoin.finalCap context.C context.M context.fields)⟩ : Need) ∈
      needs hcode hseed (.receiver context .q6) := by
  classical
  unfold needs receiverNeeds
  refine List.mem_map.mpr ⟨_, Finset.mem_toList.mpr ?_, rfl⟩
  simp [Tdn12Q6serJoin.entryOcc]

#check incoming_exit_branch
#check incoming_cap_branch
#print axioms incoming_exit_branch
#print axioms incoming_cap_branch
#print axioms q6_exit_need_mem
#print axioms q6_cap_need_mem

end Tile.Section4.Round3.R5StarIncomingExitCap
