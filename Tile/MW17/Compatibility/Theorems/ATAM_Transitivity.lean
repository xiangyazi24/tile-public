/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Transitivity

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OneStep.mw17Signature_event_nonempty (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) : Prop :=
    Nonempty (OneStepEvent S before after)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OneStepEvent.mw17Signature_after_value (S : System d Label)
    {before after : S.State} (event : OneStepEvent S before after) : Prop :=
    after.1 event.position = some event.tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_state_mono (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {m n : ℕ} (h : m ≤ n) : Prop :=
    Configuration.IsSubconfiguration (run.state m).1 (run.state n).1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_initial_le_state (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) : Prop :=
    Configuration.IsSubconfiguration initial.1 (run.state n).1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_consStep_state_zero (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) : Prop :=
    (run.consStep S hstep).state 0 = first
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_consStep_state_succ (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) (n : ℕ) : Prop :=
    (run.consStep S hstep).state (n + 1) = run.state n
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_consStep_limitRaw (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) : Prop :=
    (run.consStep S hstep).limitRaw S = run.limitRaw S
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_consStep_limitState (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) : Prop :=
    (run.consStep S hstep).limitState S = run.limitState S
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_transOmegaProduces (S : System d Label)
    {first middle last : S.State}
    (hfinite : S.FiniteProduces first middle)
    (homega : S.OmegaProduces middle last) : Prop :=
    S.OmegaProduces first last
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_patchedState_val (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) : Prop :=
    (run.patchedState S p tile N henabled k).1 =
      (run.state (N + k)).1.place p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_patchedState_step (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitFree : Configuration.Vacant (run.limitState S).1 p)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) : Prop :=
    S.OneStep (run.patchedState S p tile N henabled k)
      (run.patchedState S p tile N henabled (k + 1))
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaSequence.mw17Signature_patchedRun_limitState (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitAttach : S.CanAttach (run.limitState S) p tile)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile) : Prop :=
    (run.patchedRun S p tile hlimitAttach.2.1 N henabled).limitState S =
      S.attachState (run.limitState S) p tile hlimitAttach
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaProduces.mw17Signature_transOneStep (S : System d Label)
    {first middle last : S.State}
    (homega : S.OmegaProduces first middle)
    (hstep : S.OneStep middle last) : Prop :=
    S.OmegaProduces first last
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaProduces.mw17Signature_transFiniteProduces (S : System d Label)
    {first middle last : S.State}
    (homega : S.OmegaProduces first middle)
    (hfinite : S.FiniteProduces middle last) : Prop :=
    S.OmegaProduces first last
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
omit [DecidableEq Label] in

def mw17Signature_sameAttachmentView_baseOverlay_right
    (base approx later : RawAssembly d (GluePort Label))
    (p : Geometry.Position d)
    (hlater : Configuration.IsSubconfiguration base later)
    (hview : SameAttachmentView approx base p) : Prop :=
    SameAttachmentView (Configuration.baseOverlay base approx later)
      later p
end
end Tile.ATAM.System

namespace Tile.ATAM.System.OmegaDovetail.Cursor
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_left_le_state (cursor : Cursor S left right) : Prop :=
    Configuration.IsSubconfiguration
      (left.state cursor.leftIndex).1 cursor.state.1
end
end Tile.ATAM.System.OmegaDovetail.Cursor

namespace Tile.ATAM.System.OmegaDovetail.Cursor
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_state_le_right (cursor : Cursor S left right) : Prop :=
    Configuration.IsSubconfiguration cursor.state.1
      (right.state cursor.rightIndex).1
end
end Tile.ATAM.System.OmegaDovetail.Cursor

namespace Tile.ATAM.System.OmegaDovetail.Cursor
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_state_le_limit (cursor : Cursor S left right) : Prop :=
    Configuration.IsSubconfiguration cursor.state.1 (right.limitRaw S)
end
end Tile.ATAM.System.OmegaDovetail.Cursor

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_rightEvent_eq_rightEventAt (cursor : Cursor S left right) : Prop :=
    rightEvent S left right cursor =
      rightEventAt S left right cursor.rightIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_advanceRight_leftIndex (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) : Prop :=
    (advanceRight S left right cursor hbehind henabled).next.leftIndex =
      cursor.leftIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_advanceRight_rightIndex (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) : Prop :=
    (advanceRight S left right cursor hbehind henabled).next.rightIndex =
      cursor.rightIndex + 1
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_advance_of_right_ready (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) : Prop :=
    advance S left right cursor =
      advanceRight S left right cursor hbehind henabled
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_cursor_zero : Prop := cursor S left right 0 =
    Cursor.initial S left right
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_cursor_succ (n : ℕ) : Prop := cursor S left right (n + 1) =
    (advance S left right (cursor S left right n)).next
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_run_state (n : ℕ) : Prop :=
    (run S left right).state n = (cursor S left right n).state
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_cursor_index_cases (n : ℕ) : Prop :=
    (((cursor S left right (n + 1)).leftIndex =
        (cursor S left right n).leftIndex + 1) ∧
      ((cursor S left right (n + 1)).rightIndex =
        (cursor S left right n).rightIndex)) ∨
    (((cursor S left right (n + 1)).leftIndex =
        (cursor S left right n).leftIndex) ∧
      ((cursor S left right (n + 1)).rightIndex =
        (cursor S left right n).rightIndex + 1) ∧
      (cursor S left right n).rightIndex <
        (cursor S left right n).leftIndex)
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_leftIndex_le_succ (n : ℕ) : Prop :=
    (cursor S left right n).leftIndex ≤
      (cursor S left right (n + 1)).leftIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_rightIndex_le_succ (n : ℕ) : Prop :=
    (cursor S left right n).rightIndex ≤
      (cursor S left right (n + 1)).rightIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_leftIndex_mono : Prop := Monotone
    (fun n => (cursor S left right n).leftIndex)
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_rightIndex_mono : Prop := Monotone
    (fun n => (cursor S left right n).rightIndex)
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_cursor_index_sum (n : ℕ) : Prop :=
    (cursor S left right n).leftIndex +
      (cursor S left right n).rightIndex = n
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_leftIndex_two_mul_lower (k : ℕ) : Prop :=
    k ≤ (cursor S left right (2 * k)).leftIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_rightEventAt_canAttach (sourceIndex : ℕ)
    (current : Cursor S left right)
    (hright : current.rightIndex = sourceIndex)
    (hview : SameAttachmentView
      (left.state current.leftIndex).1 (left.limitRaw S)
      (rightEventAt S left right sourceIndex).position) : Prop :=
    S.CanAttach current.state
      (rightEventAt S left right sourceIndex).position
      (rightEventAt S left right sourceIndex).tile
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_rightIndex_cofinal (sourceIndex : ℕ) : Prop :=
    ∃ n, sourceIndex ≤ (cursor S left right n).rightIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_leftIndex_cofinal (sourceIndex : ℕ) : Prop :=
    ∃ n, sourceIndex ≤ (cursor S left right n).leftIndex
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_run_limitRaw : Prop :=
    (run S left right).limitRaw S = right.limitRaw S
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

def mw17Signature_run_limitState : Prop :=
    (run S left right).limitState S = right.limitState S
end
end Tile.ATAM.System.OmegaDovetail

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaProduces.mw17Signature_transOmegaProduces (S : System d Label)
    {first middle last : S.State}
    (hleft : S.OmegaProduces first middle)
    (hright : S.OmegaProduces middle last) : Prop :=
    S.OmegaProduces first last
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Produces.mw17Signature_trans (S : System d Label) {first middle last : S.State}
    (hfirst : S.Produces first middle)
    (hsecond : S.Produces middle last) : Prop :=
    S.Produces first last
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Producible.mw17Signature_exists_terminalExtension (S : System d Label)
    {initial : S.State} (hinitial : S.Producible initial) : Prop :=
    ∃ finish : S.State, S.Producible finish ∧ S.Terminal finish
end
end Tile.ATAM.System

