/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Instances.Finiteness
import Tile.MW17.Compatibility.Instances.PackedLabel
import Tile.MW17.Compatibility.Instances.InteriorStep
import Tile.MW17.Compatibility.Instances.CommitFamily
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

open Lean Elab Command Meta MW17.Compatibility in
run_cmd do
  let pairs := [
    (``Tile.Geometry.AxisSign.instFintype, ``Tile.Geometry.AxisSign.mw17Literal_instFintype),
    (``Tile.Geometry.Direction.instFintype, ``Tile.Geometry.Direction.mw17Literal_instFintype),
    (``Tile.Simulation.PackedSystem.instDecidableEqLabel,
        ``Tile.Simulation.PackedSystem.mw17Literal_instDecidableEqLabel),
    (``Tile.Blocks.instDecidableInteriorStep, ``Tile.Blocks.mw17Literal_instDecidableInteriorStep),
    (``Tile.Blocks.CommitFamily.instDecidableSealPresent,
        ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableSealPresent),
    (``Tile.Blocks.CommitFamily.instDecidableCodePresent,
        ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableCodePresent),
    (``Tile.Blocks.CommitFamily.instDecidableCommittedId,
        ``Tile.Blocks.CommitFamily.mw17Literal_instDecidableCommittedId)]
  let state := instanceExtension.getState (← getEnv)
  for (native, fresh) in pairs do
    assertLiteralOrdinaryNoNativeSelf native fresh
    let some entry := state.instanceNames.find? native | throwError "native registration missing"
    unless entry.priority == 1000 do throwError "native default priority was not restored"
    let .global := entry.attrKind | throwError "native registration was not restored globally"
    if state.instanceNames.contains fresh then throwError
                                                "fresh comparison instance escaped its local scope"
  logInfo "ALL_SEVEN_INSTANCE_BODIES_INDEPENDENT_AND_REGISTRATIONS_RESTORED"
