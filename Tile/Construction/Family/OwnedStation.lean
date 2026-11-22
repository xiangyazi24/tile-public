/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.Station
import Tile.Construction.Family.OwnedFrame
import Tile.Construction.Family.OwnedFamOddHeads

/-!
# The typed labels of an odd Q6SER station, piece by piece

`station_spec`: every face label of every tile of `stationPiece true s b` is

* *tame* (`TameL`): a north port of parity `o` that is not an `lo`/`ln` port of the state
  `head`, such a port under one `downDown` wrapper, or a guide / reset-start / double-store /
  seal-mark label of parity `o`, or a backwrite label; or
* a *reader* label: an odd north port of one of the eight reader cells, whose `lo` and `ln`
  ports carry the station's own state and sit at fixed cells and faces (`RdrPos`).

Consequences used by the G2 instance of the owned law:

* `station_fine`: the label is in the fine odd grammar (`FineL`; no `entryRoute`, no wrapper
  around a non-north label);
* `station_lo_head`: a port `lo _ head _` occurs only on the `zm` face of the reader LU cell
  `(-1,1,1)` of the `head` station (the landing face of the pass; its neighbour is the parent
  cell);
* `station_ln_head`: a port `ln _ head 0` occurs only on the `xp` face of that LU cell or on
  the `xm` face of the LN cell `(0,1,1)` of the `head` station.

The walk follows the generator (`nativePiece`, marker, backwrite, guide, fork); the only
transition fact used is `Tile.Construction.Family.OwnedFrame.step_ne_head`.  No station is
enumerated. No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.Guide (guidePiece guideTile)
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)
open Tile.Construction.Prefix.Station
open Tile.Construction.Family.OwnedFamOddHeads (NorthOdd)

/-! ## 1. Tame labels -/

/-- An odd north port that is not an `lo`/`ln` port of the state `head`. -/
def Tame : NorthPort → Prop
  | .lo p s _ => p = true ∧ s ≠ .head
  | .ln p s _ => p = true ∧ s ≠ .head
  | .bi p _ => p = true
  | .cp p _ => p = true
  | .branch p _ _ => p = true
  | .q p _ _ => p = true
  | .d p _ _ => p = true
  | .sa p _ _ => p = true
  | .store tr _ => tr.parity = true
  | .northPath tr _ => tr.parity = true
  | .evenJog tr _ => tr.parity = true
  | .evenDrop tr _ => tr.parity = true
  | .oddRepair tr _ => tr.parity = true
  | .returnPath tr _ => tr.parity = true
  | .bridge tr _ _ => tr.parity = true

theorem tame_odd {g : NorthPort} (h : Tame g) : NorthOdd g := by
  cases g <;> first | exact h | exact h.1

/-- A tame station label. -/
def TameL : Label → Prop
  | .north g => Tame g
  | .downDown (.north g) => NorthOdd g
  | .downDown _ => False
  | .entryRoute => False
  | .guide p _ _ => p = true
  | .resetStart p _ => p = true
  | .doubleIn p _ _ => p = true
  | .doubleOut p _ _ => p = true
  | .doubleEdge p _ _ _ => p = true
  | .markIn p _ => p = true
  | .markEdge p _ _ => p = true
  | .backwriteIn => True
  | .backwriteEdge _ => True
  | .backwriteResume => True

/-- All face labels are tame north ports (the raw north17 cells). -/
def PureN (t : PhysicalTile 3 Label) : Prop :=
  ∀ e l, t e = some l → ∃ g, l = .north g ∧ Tame g

/-- All face labels are tame. -/
def AllTame (t : PhysicalTile 3 Label) : Prop := ∀ e l, t e = some l → TameL l

/-- Close a `PureN` obligation whose hypothesis is `some (north _) = some l` or `none = some l`. -/
macro "pure_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;>
      exact ⟨_, rfl, by first
        | exact rfl
        | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩⟩))

/-- Close an `AllTame` obligation whose hypothesis is `some _ = some l` or `none = some l`. -/
macro "lab_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> first
      | exact rfl
      | exact trivial
      | exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head _ _⟩))

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : Tame g1) (h2 : Tame g2) :
    PureN (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- The double `downlabel` wrapper of a raw north cell is tame. -/
theorem allTame_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureN t) :
    AllTame (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact tame_odd hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

/-! ## 2. The reader -/

/-- Where the `lo` and `ln` ports of the reader sit: they carry the station's state; the `lo`
port is the `zm` face of the LU cell, the `ln 0` port the `xp` face of the LU cell or the `xm`
face of the LN cell. -/
def RdrPos (s : State) (q : Position 3) (e : Direction 3) : NorthPort → Prop
  | .lo _ s' _ => s' = s ∧ q = pos (-1) 1 1 ∧ e = zm
  | .ln _ s' i => s' = s ∧
      ((i = 0 ∧ ((q = pos (-1) 1 1 ∧ e = xp) ∨ (q = pos 0 1 1 ∧ e = xm))) ∨ i = 1)
  | _ => True

theorem raw_spec (s : State) (b : Bool) (role : Role) (e : Direction 3) (l : Label)
    (h : rawTile true s b role e = some l) :
    ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s (readerPos b role) e g := by
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl, by simp [RdrPos, readerPos, *]⟩

theorem reader_spec (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label)
    (hm : m ∈ readerPiece true s b) (e : Direction 3) (l : Label) (h : m.2 e = some l) :
    (∃ g, l = .downDown (.north g) ∧ NorthOdd g) ∨
      ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s m.1 e g := by
  obtain ⟨role, -, rfl⟩ := List.mem_map.mp hm
  replace h : readerTile true s b role e = some l := h
  simp only [readerTile, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg, -⟩ := raw_spec s b role e x hx
    exact Or.inl ⟨g, rfl, hg⟩
  · exact Or.inr (raw_spec s b role e l h)

/-! ## 3. Store -/

theorem rawStore_pure (s : State) (b : Bool) : ∀ m ∈ rawStorePiece true s b, PureN m.2 := by
  simp only [rawStorePiece, oddTerminal, startTile, startSecondTile, bridgeStartTile,
    northCornerTile, northRunTile, ↓reduceIte, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  repeat' apply And.intro
  all_goals first
    | exact pure_tile2 (by exact rfl) (by exact rfl)
    | (intro i _; exact pure_tile2 (by exact rfl) (by exact rfl))

theorem storeBridge_pure (s : State) (b : Bool) : PureN (storeBridge true s b).2 := by
  unfold storeBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureN t) : PureN (shiftedStoreTile true s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | pure_close h

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureN t0 := rawStore_pure s b _ h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeStoreTile true s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | lab_close h

/-! ## 4. Double store, return, LO tail -/

theorem doubleIncoming_tame (s : State) (b : Bool) (i : Fin 30) :
    TameL (doubleIncoming true s b i) := by
  unfold doubleIncoming
  split_ifs <;> exact rfl

theorem doubleOutgoing_tame (s : State) (b : Bool) (i : Fin 30) :
    TameL (doubleOutgoing true s b i) := by
  unfold doubleOutgoing
  split_ifs <;> exact rfl

theorem double_tame (s : State) (b : Bool) : ∀ m ∈ doublePiece true s b, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : doubleTile true s b i e = some l := h
  simp only [doubleTile] at h
  split_ifs at h
  · cases h; exact doubleIncoming_tame s b i
  · cases h; exact doubleOutgoing_tame s b i

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) : PureN (returnTile true s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> pure_close h

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    PureN (shiftedReturnTile true s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | pure_close h

theorem returnBridge_pure (s : State) (b : Bool) : PureN (returnBridge true s b).2 := by
  unfold returnBridge
  exact pure_tile2 (by exact rfl) (by exact rfl)

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece true s b, PureN m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeReturnTile true s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | lab_close h

theorem loTail_pure (s : State) (b : Bool) : ∀ m ∈ shiftedLoTail true s b, PureN m.2 := by
  intro m hm
  obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hm
  replace h0 : (q0, t0) ∈ oddLoTail true s b := h0
  rw [oddLoTail, List.mem_singleton] at h0
  cases h0
  exact pure_tile2 (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)
    (by exact ⟨rfl, Tile.Construction.Family.OwnedFrame.step_ne_head s b⟩)

theorem nativeLo_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : AllTame (nativeLoTile true s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allTame_wrap s ht e l h
    | lab_close h

/-! ## 5. Marker, backwrite, guide, fork -/

theorem marker_tame (next : State) : ∀ m ∈ markerPiece true next, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile true next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> lab_close h

theorem backwrite_tame : ∀ m ∈ backwritePiece, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : backwriteTile i e = some l := h
  simp only [backwriteTile, Tile.Construction.Prefix.Backwrite.incoming,
      Tile.Construction.Prefix.Backwrite.outgoing] at h
  split_ifs at h <;> lab_close h

theorem guide_tame (next : State) : ∀ m ∈ guidePiece true next, AllTame m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile true next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> lab_close h

theorem firstGuide_tame (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllTame t) : AllTame (firstGuideTile true s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | lab_close h

theorem fork_tame (s : State) (b : Bool) : AllTame (forkTile true s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> lab_close h

/-! ## 6. The station -/

/-- The label specification of a station face. -/
def Spec (s : State) (q : Position 3) (e : Direction 3) (l : Label) : Prop :=
  TameL l ∨ ∃ g, l = .north g ∧ NorthOdd g ∧ RdrPos s q e g

/-- **Every face label of an odd station tile is tame or a positioned reader port.** -/
theorem station_spec (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label)
    (hm : m ∈ stationPiece true s b) (e : Direction 3) (l : Label) (h : m.2 e = some l) :
    Spec s m.1 e l := by
  simp only [stationPiece, nativePiece, List.mem_append] at hm
  rcases hm with ((((((((h1 | h2) | h3) | h4) | h5) | hA) | hB) | hC) | hF)
  · rcases reader_spec s b m h1 e l h with ⟨g, rfl, hg⟩ | h'
    · exact Or.inl hg
    · exact Or.inr h'
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h2
    exact Or.inl (nativeStore_tame s b q0 (shiftedStore_pure s b _ h0) e l h)
  · exact Or.inl (double_tame s b m (mem_ite_nil h3) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h4
    exact Or.inl (nativeReturn_tame s b q0 (shiftedReturn_pure s b _ h0) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h5
    exact Or.inl (nativeLo_tame s b q0 (loTail_pure s b _ h0) e l h)
  · exact Or.inl (marker_tame _ m (mem_ite_nil hA) e l h)
  · exact Or.inl (backwrite_tame m (mem_ite_nil hB) e l h)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hC
    exact Or.inl (firstGuide_tame s b q0 (guide_tame _ _ h0) e l h)
  · rw [List.mem_singleton] at hF
    subst hF
    exact Or.inl (fork_tame s b e l h)

/-! ## 7. Consequences -/

/-- The fine odd grammar: tame, or an odd north port. -/
def FineL (l : Label) : Prop := TameL l ∨ ∃ g, l = .north g ∧ NorthOdd g

theorem station_fine {s : State} {b : Bool} {q : Position 3} {a : PhysicalTile 3 Label}
    (hm : (q, a) ∈ stationPiece true s b) {e : Direction 3} {l : Label} (h : a e = some l) :
    FineL l := by
  rcases station_spec s b (q, a) hm e l h with h' | ⟨g, hg, ho, -⟩
  · exact Or.inl h'
  · exact Or.inr ⟨g, hg, ho⟩

/-- **A port `lo _ head _` occurs only on the `zm` face of the LU cell of the `head`
station.** -/
theorem station_lo_head {s : State} {b : Bool} {q : Position 3} {a : PhysicalTile 3 Label}
    (hm : (q, a) ∈ stationPiece true s b) {e : Direction 3} {p : Parity} {n : Nat}
    (h : a e = some (.north (.lo p .head n))) : s = .head ∧ q = pos (-1) 1 1 ∧ e = zm := by
  rcases station_spec s b (q, a) hm e _ h with h' | ⟨g, hg, -, hpos⟩
  · have h2 : p = true ∧ State.head ≠ State.head := h'
    exact absurd rfl h2.2
  · cases hg
    have h2 : State.head = s ∧ q = pos (-1) 1 1 ∧ e = zm := hpos
    exact ⟨h2.1.symm, h2.2⟩

/-- **A port `ln _ head 0` occurs only on the `xp` face of the LU cell or the `xm` face of the
LN cell of the `head` station.** -/
theorem station_ln_head {s : State} {b : Bool} {q : Position 3} {a : PhysicalTile 3 Label}
    (hm : (q, a) ∈ stationPiece true s b) {e : Direction 3} {p : Parity}
    (h : a e = some (.north (.ln p .head 0))) :
    s = .head ∧ ((q = pos (-1) 1 1 ∧ e = xp) ∨ (q = pos 0 1 1 ∧ e = xm)) := by
  rcases station_spec s b (q, a) hm e _ h with h' | ⟨g, hg, -, hpos⟩
  · have h2 : p = true ∧ State.head ≠ State.head := h'
    exact absurd rfl h2.2
  · cases hg
    have h2 : State.head = s ∧
        (((0 : Fin 2) = 0 ∧ ((q = pos (-1) 1 1 ∧ e = xp) ∨ (q = pos 0 1 1 ∧ e = xm))) ∨
          (0 : Fin 2) = 1) := hpos
    rcases h2 with ⟨hs, ⟨-, hX⟩ | h01⟩
    · exact ⟨hs.symm, hX⟩
    · exact absurd h01 (by decide)

end Tile.Construction.Family.OwnedStation

#print axioms Tile.Construction.Family.OwnedStation.station_spec
#print axioms Tile.Construction.Family.OwnedStation.station_fine
#print axioms Tile.Construction.Family.OwnedStation.station_lo_head
#print axioms Tile.Construction.Family.OwnedStation.station_ln_head
