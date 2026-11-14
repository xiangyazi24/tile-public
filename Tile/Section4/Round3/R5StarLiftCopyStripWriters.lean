/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdnStripWriters
import Tile.Section4.Round3.R5StarLiftPassCells
import Tile.Section4.Round3.R5StarTravelAdjacentConsistent

/-!
# LIFT₁ → COPY₀, COPY₀ → COPY₁ and COPY₁ → TRAVEL: the next strip is written by the gate's pass

LIFT₁ and each COPY pass are single source pieces, handing off in the frame
`gate.frame.shift (0,17,7)`. For such a completed registered piece,
`single_piece_strip_writers` reduces `StripWriters` to literal cell membership in the piece, and
the cells are those of `R5StarLiftPassCells` after the whole-pass +7 shear:

* read `c`: the store cell `(32c+2, 17|19, 0)` of station `c`, written bit = output bit `c`;
* exit `c` / cap: the lower marker `(32c+31, 19|18, 0|1)` of route segment `c`;
* stop: the head stop `(-1,25,4)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLiftCopyStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingPassWriters R5StarOutgoingStripCover R5StarTdnStripWriters
open R5StarLiftPassCells

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Single completed piece.** If every non-parent cell of the target strip, in gate-frame local
coordinates `v + ·`, is a cell of the gate's own completed piece, the gate's pass writes the strip. -/
theorem single_piece_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (v : Position 3)
    (hread : ∀ c : Fin context.word.bits.length,
      v + Position.translate (columnOrigin context.word.bits.length c.val)
        (DelayStructuralPassDriver.readGuard (context.word.bits.get c)) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hexit : ∀ c : Fin context.word.bits.length,
      v + Position.translate (columnOrigin context.word.bits.length c.val)
        (DelayStructuralPassDriver.exitGuard (decide (c.val + 1 = context.word.bits.length))) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hcap : v + Position.translate
        (columnOrigin context.word.bits.length (context.word.bits.length - 1)) (pos 31 1 1) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hstop : v + pos (-1) 8 4 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate context (gate.frame.shift v) := by
  intro need member notParent
  have site : ∀ q, q ∈ (gate.source.moves gate.frame.turn).map Prod.fst →
      ∀ local_, need.position = (gate.frame.shift v).place local_ → v + local_ = q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
        writer.position = need.position := by
    intro q hq local_ hneed hq'
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ := route_site_writer T p hp gate registered hnot last q hq
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hneed, R5StarPredSeams.frame_shift_place, hq']
  rcases strip_cases context.word _ member with ⟨column, hr | he⟩ | hc | hs | hpar
  · exact site _ (hread column) _ (by rw [hr]) rfl
  · exact site _ (hexit column) _ (by rw [he]) rfl
  · exact site _ hcap _ (by rw [hc]) rfl
  · exact site _ hstop _ (by rw [hs]) rfl
  · subst hpar
    exact (notParent rfl).elim

/-! ### Station placement -/

/-- The literal LIFT₁ transition and its control after a retained prefix. -/
def liftDelta (s : LiftLft1R5Control.State) (b : Bool) : Bool × LiftLft1R5Control.State :=
  (LiftLft1R5Control.written s b, LiftLft1R5Control.step s b)

def liftAt (s : LiftLft1R5Control.State) (bits : List Bool) (c : Nat) : LiftLft1R5Control.State :=
  (bitRun liftDelta s (bits.take c)).2

theorem stateAt_lift (bits : List Bool) (c : Nat) :
    Engine.stateAt .lift1 bits c = liftAt LiftLft1R5Control.initial bits c := rfl

/-- The LIFT₁ station of column `c` lies in the station run, at its actual control. -/
theorem stationRun_mem (p : DelayStructuralControl.Parity) :
    ∀ (bits : List Bool) (s : LiftLft1R5Control.State) (i c : Nat) (hc : c < bits.length)
      (m : LiftLft1R5Shear.Move),
      m ∈ LiftLft1R5Shear.stationAt p (liftAt s bits c) (bits[c]'hc) (i + c) →
      m ∈ (LiftLft1R5Shear.stationRun p s i bits).1
  | [], _, _, c, hc, _, _ => absurd hc (by simp)
  | b :: bits, s, i, 0, _, m, hm => by
    simp only [LiftLft1R5Shear.stationRun]
    exact List.mem_append_left _ (by simpa [liftAt, bitRun] using hm)
  | b :: bits, s, i, c + 1, hc, m, hm => by
    simp only [LiftLft1R5Shear.stationRun]
    refine List.mem_append_right _ ?_
    have hc' : c < bits.length := by simpa using hc
    refine stationRun_mem p bits (LiftLft1R5Control.step s b) (i + 1) c hc' m ?_
    have e1 : liftAt s (b :: bits) (c + 1) = liftAt (LiftLft1R5Control.step s b) bits c := by
      simp only [liftAt, List.take_succ_cons, bitRun]
      rfl
    have e2 : i + (c + 1) = i + 1 + c := by omega
    rw [e1, e2] at hm
    simpa using hm

/-- A station cell placed at column `c`. -/
theorem stationAt_cell (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State)
    (b : Bool) (i : Nat) (q : Position 3)
    (hq : q ∈ (LiftLft1R5Station.stationPiece p s b).map Prod.fst) :
    ∃ m ∈ LiftLft1R5Shear.stationAt p s b i, m.1 = pos (q 0 + 32 * (i : Int)) (q 1) (q 2) := by
  obtain ⟨⟨q', t⟩, hm, rfl⟩ := List.mem_map.mp hq
  exact ⟨_, List.mem_map.mpr ⟨(q', t), hm, rfl⟩, rfl⟩

/-- The store-cell height of a written bit, north-shifted: `17` for `true`, `19` for `false`. -/
theorem store_height (w : Bool) :
    DelayStructuralStore.sourceStoreY w + 1 = if w then 17 else 19 := by
  cases w <;> simp [DelayStructuralStore.sourceStoreY]

/-! ### LIFT₁ -/

/-- The LIFT₁ handoff keeps the output word and shifts by `(0,17,7)`. -/
theorem lift_target (gate : Occurrence) (word : WordVersion) (p : DelayStructuralControl.Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey (Engine.finalState .lift1 word.bits) = some key)
    (piece : gate.source = .lift1 word p key live)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = Engine.output .lift1 word.bits ∧ frame = gate.frame.shift (pos 0 17 7) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at target
  obtain ⟨rfl, rfl⟩ := target
  exact ⟨rfl, rfl⟩

/-- The literal LIFT₁ cells of the next strip. -/
theorem lift_cells (p : DelayStructuralControl.Parity) (key : LiftLft1R5Route.RouteKey)
    (bits : List Bool) (turn : Fin 4) :
    let P := ((LiftLft1R5Shear.shearedPass p key bits).map fun m => (m.1, plainTile turn m.2)).map
      Prod.fst
    (∀ (c : Nat) (hc : c < bits.length),
      pos (32 * (c : Int) + 2)
        (if LiftLft1R5Control.written (liftAt LiftLft1R5Control.initial bits c) (bits[c]'hc)
          then 17 else 19)
        7 ∈ P) ∧
    (∀ c, c < bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = bits.length) then 18 else 19)
        ((if decide (c + 1 = bits.length) then 1 else 0) + 7) ∈ P) ∧
    pos (-1) 25 11 ∈ P := by
  intro P
  have hP : P = (LiftLft1R5Shear.shearMoves (LiftLft1R5Shear.orderedPass p key bits)).map
      Prod.fst := by
    simp only [P, List.map_map, Function.comp_def, LiftLft1R5Shear.shearedPass]
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨m, hm, hm1⟩ := stationAt_cell p (liftAt LiftLft1R5Control.initial bits c)
      (bits[c]'hc) c _ (store_cell_mem p _ (bits[c]'hc))
    have hrun := stationRun_mem p bits LiftLft1R5Control.initial 0 c hc m (by
      simpa using hm)
    have hsh := shifted_mem_shearMoves (LiftLft1R5Shear.orderedPass p key bits) m
      (by unfold LiftLft1R5Shear.orderedPass; exact List.mem_append_left _ hrun)
    rw [shifted_high m (by rw [hm1]; simp [pos]; cases LiftLft1R5Control.written _ _ <;>
      simp [DelayStructuralStore.sourceStoreY])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos, store_height] <;> ring
  · intro c hc
    have hroute := route_marker_mem p key bits.length c hc
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hroute
    have hsh := shifted_mem_shearMoves (LiftLft1R5Shear.orderedPass p key bits) m
      (by unfold LiftLft1R5Shear.orderedPass; exact List.mem_append_right _ hm)
    rw [shifted_high m (by rw [hm1]; simp only [pos]; split <;> simp)] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]
  · have hroute := route_stop_mem p key bits.length
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hroute
    have hsh := shifted_mem_shearMoves (LiftLft1R5Shear.orderedPass p key bits) m
      (by unfold LiftLft1R5Shear.orderedPass; exact List.mem_append_right _ hm)
    rw [shifted_high m (by rw [hm1]; simp [pos])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]

/-- Every LIFT₁ output bit is the station's written bit at its actual control. -/
theorem lift_output_get (w : List Bool) (c : Nat) (hc : c < w.length) :
    (Engine.output .lift1 w)[c]'(by rw [R5StarDelayGeneration.output_length]; exact hc) =
      LiftLft1R5Control.written (liftAt LiftLft1R5Control.initial w c) w[c] := by
  have h := R5StarTravelAdjacentConsistent.bitRun_output_get? (Engine.delta .lift1) w
    (Engine.initial .lift1) c
  change (Engine.output .lift1 w)[c]? =
    w[c]?.map (fun b => LiftLft1R5Control.written (liftAt LiftLft1R5Control.initial w c) b) at h
  have ho : c < (Engine.output .lift1 w).length := by
    rw [R5StarDelayGeneration.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem ho,
    Option.map_some, Option.some.injEq] using h

/-- Gate-frame local strip cells of a `(0,17,7)` handoff, in closed form. -/
theorem read_local (c : Nat) (b : Bool) (L : Nat) (hc : c < L) :
    pos 0 17 7 + Position.translate (columnOrigin L c) (DelayStructuralPassDriver.readGuard b) =
      pos (32 * (c : Int) + 2) (if b then 17 else 19) 7 := by
  rw [R5StarFupLinks.columnOrigin_eq hc]
  cases b <;> funext d <;> fin_cases d <;>
    simp [DelayStructuralPassDriver.readGuard, Position.translate, pos] <;> ring

theorem exit_local (c : Nat) (L : Nat) (hc : c < L) :
    pos 0 17 7 + Position.translate (columnOrigin L c)
        (DelayStructuralPassDriver.exitGuard (decide (c + 1 = L))) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        ((if decide (c + 1 = L) then 1 else 0) + 7) := by
  rw [R5StarFupLinks.columnOrigin_eq hc]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [DelayStructuralPassDriver.exitGuard, Position.translate, pos] <;> ring

theorem cap_local (L : Nat) (hL : 0 < L) :
    pos 0 17 7 + Position.translate (columnOrigin L (L - 1)) (pos 31 1 1) =
      pos (32 * ((L - 1 : Nat) : Int) + 31) (if decide (L - 1 + 1 = L) then 18 else 19)
        ((if decide (L - 1 + 1 = L) then 1 else 0) + 7) := by
  have hc : L - 1 < L := by omega
  have hd : decide (L - 1 + 1 = L) = true := by simp only [decide_eq_true_eq]; omega
  rw [R5StarFupLinks.columnOrigin_eq hc, hd]
  funext d
  fin_cases d <;> simp [Position.translate, pos] <;> ring

theorem stop_local : pos 0 17 7 + pos (-1) 8 4 = pos (-1) 25 11 := by
  funext d
  fin_cases d <;> simp [pos]

/-- **(0,17,7) single-piece strip writers from closed-form cells.** -/
theorem shift7_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (hL : 0 < context.word.bits.length)
    (cread : ∀ (c : Nat) (hc : c < context.word.bits.length),
      pos (32 * (c : Int) + 2) (if context.word.bits[c]'hc then 17 else 19) 7 ∈
        (gate.source.moves gate.frame.turn).map Prod.fst)
    (cexit : ∀ c, c < context.word.bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = context.word.bits.length) then 18 else 19)
        ((if decide (c + 1 = context.word.bits.length) then 1 else 0) + 7) ∈
        (gate.source.moves gate.frame.turn).map Prod.fst)
    (cstop : pos (-1) 25 11 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate context (gate.frame.shift (pos 0 17 7)) := by
  refine single_piece_strip_writers T p hp gate registered hnot last context (pos 0 17 7)
    ?_ ?_ ?_ ?_
  · intro c
    rw [read_local c.val _ _ c.isLt]
    simpa only [List.get_eq_getElem] using cread c.val c.isLt
  · intro c
    rw [exit_local c.val _ c.isLt]
    exact cexit c.val c.isLt
  · rw [cap_local _ hL]
    exact cexit _ (by omega)
  · rw [stop_local]
    exact cstop

/-- **LIFT₁ strip writers.** -/
theorem lift_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : DelayStructuralControl.Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey (Engine.finalState .lift1 word.bits) = some key)
    (piece : gate.source = .lift1 word parity key live)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := lift_target gate word parity key live piece context frame target
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, R5StarDelayGeneration.output_length]
  obtain ⟨hread, hexit, hstop⟩ := lift_cells parity key word.bits gate.frame.turn
  have moves : (gate.source.moves gate.frame.turn).map Prod.fst =
      ((LiftLft1R5Shear.shearedPass parity key word.bits).map
        fun m => (m.1, plainTile gate.frame.turn m.2)).map Prod.fst := by
    rw [piece]; rfl
  refine shift7_strip_writers T p hp gate registered (by rw [piece]; trivial) last context
    (by rw [hlen]; exact List.length_pos_of_ne_nil nonempty) ?_ ?_ ?_
  · intro c hc
    have hc' : c < word.bits.length := hlen ▸ hc
    have hb : context.word.bits[c]'hc =
        LiftLft1R5Control.written (liftAt LiftLft1R5Control.initial word.bits c) word.bits[c] := by
      rw [← lift_output_get word.bits c hc']
      simp only [hbits]
    rw [hb, moves]
    exact hread c hc'
  · intro c hc
    rw [hlen, moves]
    exact hexit c (hlen ▸ hc)
  · rw [moves]
    exact hstop

/-! ### COPY -/

theorem setLastLaunch_fst :
    ∀ (l : List LiftLft1R5Shear.Move) (launch : String),
      (LiftCopyR5Family.setLastLaunch l launch).map Prod.fst = l.map Prod.fst
  | [], _ => rfl
  | [_], _ => rfl
  | m :: m' :: rest, launch => by
    have ih := setLastLaunch_fst (m' :: rest) launch
    simp only [LiftCopyR5Family.setLastLaunch, List.map_cons] at ih ⊢
    rw [ih]

theorem mem_zipIdx_get (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    (bits[c], c) ∈ bits.zipIdx := by
  apply List.mem_iff_getElem.mpr
  exact ⟨c, by simpa using hc, by simp⟩

/-- The COPY handoffs keep the word and shift by `(0,17,7)`. -/
theorem copy_target (gate : Occurrence) (word : WordVersion) (parity : DelayStructuralControl.Parity)
    (pass : Fin 2) (mode : Bool) (piece : gate.source = .copy word parity pass mode)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 7) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      R5StarOutgoingEnvelope.copy_output], rfl⟩
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      R5StarOutgoingEnvelope.copy_output], rfl⟩

/-- The literal COPY cells of the next strip. -/
theorem copy_cells (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass) (mu : Bool)
    (bits : List Bool) (turn : Fin 4) :
    let P := ((LiftCopyR5Family.shearedPass p j mu bits).map fun m => (m.1, plainTile turn m.2)).map
      Prod.fst
    (∀ (c : Nat) (hc : c < bits.length),
      pos (32 * (c : Int) + 2) (if bits[c]'hc then 17 else 19) 7 ∈ P) ∧
    (∀ c, c < bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = bits.length) then 18 else 19)
        ((if decide (c + 1 = bits.length) then 1 else 0) + 7) ∈ P) ∧
    pos (-1) 25 11 ∈ P := by
  intro P
  have hP : P = (LiftLft1R5Shear.shearMoves (LiftCopyR5Family.orderedPass p j mu bits)).map
      Prod.fst := by
    simp only [P, List.map_map, Function.comp_def, LiftCopyR5Family.shearedPass]
  have route : ∀ q, q ∈ (LiftLft1R5Route.routePieceN p .D bits.length).map Prod.fst →
      ∃ m ∈ LiftCopyR5Family.orderedPass p j mu bits, m.1 = q := by
    intro q hq
    have hq' : q ∈ (LiftCopyR5Family.setLastLaunch
        ((LiftLft1R5Route.routePieceN p .D bits.length).map
          fun x => (x.1, LiftCopyR5Family.copyTile j mu x.2))
        (LiftCopyR5Family.nextLaunch p j mu)).map Prod.fst := by
      rw [setLastLaunch_fst]
      simpa only [List.map_map, Function.comp_def] using hq
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hq'
    exact ⟨m, by unfold LiftCopyR5Family.orderedPass; exact List.mem_append_right _ hm, hm1⟩
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hstore := store_cell_mem p LiftCopyR5Family.identityState (bits[c]'hc)
    rw [LiftCopyR5Family.identity_written] at hstore
    obtain ⟨⟨q, t⟩, hqt, hq⟩ := List.mem_map.mp hstore
    let m : LiftLft1R5Shear.Move :=
      (pos (q 0 + 32 * (c : Int)) (q 1) (q 2), LiftCopyR5Family.copyTile j mu t)
    have hm : m ∈ LiftCopyR5Family.orderedPass p j mu bits := by
      unfold LiftCopyR5Family.orderedPass
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(bits[c], c), mem_zipIdx_get bits c hc, ?_⟩)
      refine List.mem_map.mpr ⟨(q, LiftCopyR5Family.copyTile j mu t), ?_, rfl⟩
      unfold LiftCopyR5Family.copyStationPiece
      exact List.mem_map.mpr ⟨(q, t), hqt, rfl⟩
    have hq1 : q = pos 2 (DelayStructuralStore.sourceStoreY (bits[c]'hc) + 1) 0 := hq
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by simp only [m, hq1, pos]; cases bits[c] <;>
      simp [DelayStructuralStore.sourceStoreY])] at hsh
    convert hsh using 1
    simp only [m, hq1]
    funext d
    fin_cases d <;> simp [pos, store_height] <;> ring
  · intro c hc
    obtain ⟨m, hm, hm1⟩ := route _ (route_marker_mem p .D bits.length c hc)
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by rw [hm1]; simp only [pos]; split <;> simp)] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]
  · obtain ⟨m, hm, hm1⟩ := route _ (route_stop_mem p .D bits.length)
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by rw [hm1]; simp [pos])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]

/-- **COPY strip writers.** -/
theorem copy_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : DelayStructuralControl.Parity) (pass : Fin 2) (mode : Bool)
    (piece : gate.source = .copy word parity pass mode)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := copy_target gate word parity pass mode piece context frame target
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hlen : context.word.bits.length = word.bits.length := by rw [hbits]
  obtain ⟨hread, hexit, hstop⟩ := copy_cells parity pass mode word.bits gate.frame.turn
  have moves : (gate.source.moves gate.frame.turn).map Prod.fst =
      ((LiftCopyR5Family.shearedPass parity pass mode word.bits).map
        fun m => (m.1, plainTile gate.frame.turn m.2)).map Prod.fst := by
    rw [piece]; rfl
  refine shift7_strip_writers T p hp gate registered (by rw [piece]; trivial) last context
    (by rw [hlen]; exact List.length_pos_of_ne_nil nonempty) ?_ ?_ ?_
  · intro c hc
    have hc' : c < word.bits.length := hlen ▸ hc
    have hb : context.word.bits[c]'hc = word.bits[c] := by simp only [hbits]
    rw [hb, moves]
    exact hread c hc'
  · intro c hc
    rw [hlen, moves]
    exact hexit c (hlen ▸ hc)
  · rw [moves]
    exact hstop

#print axioms single_piece_strip_writers
#print axioms stationRun_mem
#print axioms lift_target
#print axioms lift_cells
#print axioms lift_output_get
#print axioms shift7_strip_writers
#print axioms lift_strip_writers
#print axioms copy_target
#print axioms copy_cells
#print axioms copy_strip_writers

end Tile.Section4.Round3.R5StarLiftCopyStripWriters
