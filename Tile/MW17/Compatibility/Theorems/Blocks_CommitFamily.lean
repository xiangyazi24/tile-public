/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_committedId_unique
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {left right : Layout}
    {a b : Fin family.targetCount}
    (ha : family.CommittedId content left a)
    (hb : family.CommittedId content right b) : Prop :=
    a = b
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_committed_target_unique
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {first second : TargetTile}
    (hfirst : family.Committed content first)
    (hsecond : family.Committed content second) : Prop :=
    first = second
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def SealPresent.mw17Signature_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.SealPresent small layout) : Prop :=
    family.SealPresent large layout
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def CodePresent.mw17Signature_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.CodePresent small layout id) : Prop :=
    family.CodePresent large layout id
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def CommittedId.mw17Signature_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.CommittedId small layout id) : Prop :=
    family.CommittedId large layout id
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def Committed.mw17Signature_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.Committed small target) : Prop :=
    family.Committed large target
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_committedPair?_sound
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {pair : Layout × Fin family.targetCount}
    (h : family.committedPair? content = some pair) : Prop :=
    family.CommittedId content pair.1 pair.2
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_committedPair?_ne_none_of_committedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (h : family.CommittedId content layout id) : Prop :=
    family.committedPair? content ≠ none
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_decode_eq_some_iff
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {target : TargetTile} : Prop :=
    family.decode content = some target ↔
      ∃ layout id, family.CommittedId content layout id ∧
        family.targetOf id = target
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_decode_eq_none_of_forall_not_sealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf}
    (hnone : ∀ layout, ¬ family.SealPresent content layout) : Prop :=
    family.decode content = none
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_decode_eq_some_of_committedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (h : family.CommittedId content layout id) : Prop :=
    family.decode content = some (family.targetOf id)
end
end Tile.Blocks.CommitFamily

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

def mw17Signature_decode_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hdecode : family.decode small = some target) : Prop :=
    family.decode large = some target
end
end Tile.Blocks.CommitFamily

