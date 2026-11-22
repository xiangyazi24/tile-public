/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.MW17.Compatibility.OrdinaryGuard
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

namespace MW17.Compatibility.Instances
open Lean Elab Command Meta

def assertCommitInstanceMetadata (native fresh : Name) : CommandElabM Unit := do
  let state := instanceExtension.getState (← getEnv)
  let some n := state.instanceNames.find? native | throwError "native instance missing"
  let some f := state.instanceNames.find? fresh | throwError "literal instance missing"
  unless n.priority == 1000 && f.priority == n.priority do throwError "instance priority differs"
  let .global := n.attrKind | throwError "native instance is not global"
  let .local := f.attrKind | throwError "literal comparison instance is not local"
  let .defnInfo ni ← getConstInfo native | throwError "native instance is not a definition"
  let .defnInfo fi ← getConstInfo fresh | throwError "literal instance is not a definition"
  unless ni.levelParams.length == 3 && fi.levelParams.length == 3 &&
      ni.safety == .safe && fi.safety == .safe do throwError "instance universes/safety differ"
  let rec binders : Expr → List BinderInfo
    | .forallE _ _ b bi => bi :: binders b
    | _ => []
  unless binders ni.type == binders fi.type do throwError
                                                  "literal instance binder inventory differs"
  assertLiteralOrdinaryNoNativeSelf native fresh
  logInfo m!"LITERAL_INSTANCE_METADATA {native}: priority={n.priority}; independent literal body"
end MW17.Compatibility.Instances

namespace Tile.Blocks.CommitFamily
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

universe receipt_u0 receipt_u1 receipt_u2

section
open Lean Elab Command Meta in
run_cmd do
  let state := instanceExtension.getState (← getEnv)
  let some old :=
      state.instanceNames.find?
      ``Tile.Blocks.CommitFamily.instDecidableSealPresent | throwError "native instance missing"
  unless old.priority == 1000 do throwError "native instance priority differs"
  let .global := old.attrKind | throwError "native instance scope differs"

attribute [-instance] instDecidableSealPresent

def mw17Literal_instDecidableSealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout) :
    Decidable (family.SealPresent content layout) := by
  unfold SealPresent
  infer_instance

attribute [instance 1000] instDecidableSealPresent
attribute [local instance] mw17Literal_instDecidableSealPresent

run_cmd _root_.MW17.Compatibility.Instances.assertCommitInstanceMetadata
            ``Tile.Blocks.CommitFamily.instDecidableSealPresent
            ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableSealPresent

theorem mw17Literal_instDecidableSealPresent_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.instDecidableSealPresent.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @mw17Literal_instDecidableSealPresent.{receipt_u0, receipt_u1,
                              receipt_u2}) := rfl

theorem mw17Literal_instDecidableSealPresent_value :
    @Tile.Blocks.CommitFamily.instDecidableSealPresent.{receipt_u0, receipt_u1, receipt_u2} =
      @mw17Literal_instDecidableSealPresent.{receipt_u0, receipt_u1, receipt_u2} := rfl
end

section
open Lean Elab Command Meta in
run_cmd do
  let state := instanceExtension.getState (← getEnv)
  let some old :=
      state.instanceNames.find?
      ``Tile.Blocks.CommitFamily.instDecidableCodePresent | throwError "native instance missing"
  unless old.priority == 1000 do throwError "native instance priority differs"
  let .global := old.attrKind | throwError "native instance scope differs"

attribute [-instance] instDecidableCodePresent

def mw17Literal_instDecidableCodePresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) :
    Decidable (family.CodePresent content layout id) := by
  unfold CodePresent
  infer_instance

attribute [instance 1000] instDecidableCodePresent
attribute [local instance] mw17Literal_instDecidableCodePresent

run_cmd _root_.MW17.Compatibility.Instances.assertCommitInstanceMetadata
            ``Tile.Blocks.CommitFamily.instDecidableCodePresent
            ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableCodePresent

theorem mw17Literal_instDecidableCodePresent_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.instDecidableCodePresent.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @mw17Literal_instDecidableCodePresent.{receipt_u0, receipt_u1,
                              receipt_u2}) := rfl

theorem mw17Literal_instDecidableCodePresent_value :
    @Tile.Blocks.CommitFamily.instDecidableCodePresent.{receipt_u0, receipt_u1, receipt_u2} =
      @mw17Literal_instDecidableCodePresent.{receipt_u0, receipt_u1, receipt_u2} := rfl
end

section
open Lean Elab Command Meta in
run_cmd do
  let state := instanceExtension.getState (← getEnv)
  let some old :=
      state.instanceNames.find?
      ``Tile.Blocks.CommitFamily.instDecidableCommittedId | throwError "native instance missing"
  unless old.priority == 1000 do throwError "native instance priority differs"
  let .global := old.attrKind | throwError "native instance scope differs"

attribute [-instance] instDecidableCommittedId

def mw17Literal_instDecidableCommittedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) :
    Decidable (family.CommittedId content layout id) := by
  unfold CommittedId
  infer_instance

attribute [instance 1000] instDecidableCommittedId
attribute [local instance] mw17Literal_instDecidableCommittedId

run_cmd _root_.MW17.Compatibility.Instances.assertCommitInstanceMetadata
            ``Tile.Blocks.CommitFamily.instDecidableCommittedId
            ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableCommittedId

theorem mw17Literal_instDecidableCommittedId_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.instDecidableCommittedId.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @mw17Literal_instDecidableCommittedId.{receipt_u0, receipt_u1,
                              receipt_u2}) := rfl

theorem mw17Literal_instDecidableCommittedId_value :
    @Tile.Blocks.CommitFamily.instDecidableCommittedId.{receipt_u0, receipt_u1, receipt_u2} =
      @mw17Literal_instDecidableCommittedId.{receipt_u0, receipt_u1, receipt_u2} := rfl
end

end Tile.Blocks.CommitFamily

#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableSealPresent_type
#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableSealPresent_value
#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableCodePresent_type
#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableCodePresent_value
#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableCommittedId_type
#print axioms Tile.Blocks.CommitFamily.mw17Literal_instDecidableCommittedId_value
