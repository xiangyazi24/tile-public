/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypes

set_option autoImplicit false

/-! Checker regression inputs, not MW17 consumer proofs.
The positive receipt must compile before any negative command is attempted.
Negative commands catch rejection without relying on an unverified diagnostic. -/
namespace MW17.Compatibility.TheoremTypeRegression
open Lean Elab Command

def literalSignature.{u, v}
    {α : Type u} (β : α → Type v) {a : α}
    (b : β a) [Inhabited α] : Prop :=
  let x : α := a
  ∀ c : β x, HEq c b → x = a

namespace Native

theorem good.{u, v}
    {α : Type u} (β : α → Type v) {a : α}
    (b : β a) [Inhabited α] :
    let x : α := a
    ∀ c : β x, HEq c b → x = a := by
  intro _ _ _
  rfl

theorem extra.{u, v}
    {α : Type u} (β : α → Type v) {a : α}
    (b : β a) [Inhabited α] {_p : Prop} [_dec : Decidable _p] :
    let x : α := a
    ∀ c : β x, HEq c b → x = a := by
  intro _ _ _
  rfl

/-- The explicit order is u,v on both declarations; their roles have changed.
This is not a consistent renaming of the universe parameters. -/
theorem changedRoles.{u, v}
    {α : Type v} (β : α → Type u) {a : α}
    (b : β a) [Inhabited α] :
    let x : α := a
    ∀ c : β x, HEq c b → x = a := by
  intro _ _ _
  rfl

theorem collapsed.{u}
    {α : Type u} (β : α → Type u) {a : α}
    (b : β a) [Inhabited α] :
    let x : α := a
    ∀ c : β x, HEq c b → x = a := by
  intro _ _ _
  rfl

end Native

#literal_signature_receipt
  MW17.Compatibility.TheoremTypeRegression.Native.good
  MW17.Compatibility.TheoremTypeRegression.literalSignature
  as MW17.Compatibility.TheoremTypeRegression.goodReceipt

#print axioms MW17.Compatibility.TheoremTypeRegression.goodReceipt

/-- error: literal/native BinderInfo spine mismatch; capture annotation may be needed -/
#guard_msgs (error, substring := true) in
#literal_signature_receipt
  MW17.Compatibility.TheoremTypeRegression.Native.extra
  MW17.Compatibility.TheoremTypeRegression.literalSignature
  as MW17.Compatibility.TheoremTypeRegression.rejectedExtra

/-- error: (kernel) declaration type mismatch -/
#guard_msgs (error, substring := true) in
#literal_signature_receipt
  MW17.Compatibility.TheoremTypeRegression.Native.changedRoles
  MW17.Compatibility.TheoremTypeRegression.literalSignature
  as MW17.Compatibility.TheoremTypeRegression.rejectedRoles

/-- error: literal/native universe arity mismatch; capture annotation may be needed -/
#guard_msgs (error, substring := true) in
#literal_signature_receipt
  MW17.Compatibility.TheoremTypeRegression.Native.collapsed
  MW17.Compatibility.TheoremTypeRegression.literalSignature
  as MW17.Compatibility.TheoremTypeRegression.rejectedCollapsed

run_cmd do
  for name in [`MW17.Compatibility.TheoremTypeRegression.rejectedExtra,
      `MW17.Compatibility.TheoremTypeRegression.rejectedRoles,
      `MW17.Compatibility.TheoremTypeRegression.rejectedCollapsed] do
    if (← getEnv).contains name then
      throwError "a rejected receipt was retained"

end MW17.Compatibility.TheoremTypeRegression

#print axioms MW17.Compatibility.TheoremTypeRegression.Native.good
#print axioms MW17.Compatibility.TheoremTypeRegression.Native.extra
#print axioms MW17.Compatibility.TheoremTypeRegression.Native.changedRoles
#print axioms MW17.Compatibility.TheoremTypeRegression.Native.collapsed
