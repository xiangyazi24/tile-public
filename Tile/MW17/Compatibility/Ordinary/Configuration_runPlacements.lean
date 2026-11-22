/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Configuration
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Assembly_Configuration.lean.txt:372 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Configuration
section


/-- **Run a list of placements in order**, each on the result of the last.  A
later placement at an already-occupied location overwrites it, exactly as
`place` does. -/
def mw17Literal_runPlacements {ι α : Type*} [DecidableEq ι] (c : Configuration ι α) :
    List (Placement ι α) → Configuration ι α
  | [] => c
  | s :: rest => mw17Literal_runPlacements (c.place s.pos s.payload) rest

end
end Tile.Configuration

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.runPlacements
  let fresh ← getConstInfo ``Tile.Configuration.mw17Literal_runPlacements
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_runPlacements
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.runPlacements.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Configuration.mw17Literal_runPlacements.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Configuration.runPlacements.{receipt_u0, receipt_u1} =
        @Tile.Configuration.mw17Literal_runPlacements.{receipt_u0, receipt_u1} := by
  funext ι α inst c placements
  induction placements generalizing c with
  | nil => rfl
  | cons placement rest ih =>
      change Tile.Configuration.runPlacements (c.place placement.pos placement.payload) rest =
        Tile.Configuration.mw17Literal_runPlacements (c.place placement.pos placement.payload) rest
      exact ih _

/-- Literal frozen empty-list computation, without referring to the native function. -/
theorem literal_nil {ι : Type receipt_u0} {α : Type receipt_u1} [DecidableEq ι]
    (c : Tile.Configuration ι α) : Tile.Configuration.mw17Literal_runPlacements c [] = c := rfl

/-- Literal frozen cons computation keeps the fresh recursive head. -/
theorem literal_cons {ι : Type receipt_u0} {α : Type receipt_u1} [DecidableEq ι]
    (c : Tile.Configuration ι α) (placement : Tile.Configuration.Placement ι α)
    (rest : List (Tile.Configuration.Placement ι α)) :
    Tile.Configuration.mw17Literal_runPlacements c (placement :: rest) =
      Tile.Configuration.mw17Literal_runPlacements (c.place placement.pos placement.payload) rest :=
          rfl

/-- Equality of the complete output graphs; no output or configuration is specialized. -/
theorem literal_graph_iff {ι : Type receipt_u0} {α : Type receipt_u1} [DecidableEq ι]
    (c : Tile.Configuration ι α) (placements : List (Tile.Configuration.Placement ι α))
    (target : Tile.Configuration ι α) :
    Tile.Configuration.runPlacements c placements = target ↔
      Tile.Configuration.mw17Literal_runPlacements c placements = target := by
  rw [literal_value_eq]

end MW17.Compatibility.Ordinary.Configuration_runPlacements

#print axioms MW17.Compatibility.Ordinary.Configuration_runPlacements.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_runPlacements.literal_value_eq

#print axioms MW17.Compatibility.Ordinary.Configuration_runPlacements.literal_nil
#print axioms MW17.Compatibility.Ordinary.Configuration_runPlacements.literal_cons
#print axioms MW17.Compatibility.Ordinary.Configuration_runPlacements.literal_graph_iff
