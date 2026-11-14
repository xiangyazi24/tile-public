/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.LocatedTree

@[expose] public section


/-!
# Typed references to roles in a generated tree

A reference is a path ending at a node with a constructor-specific data
marker. The marker can select an entry or guard carrying a particular bond
record. It is not a proposition asserting a lookup equality. The path's
ordinal and value are computed from its constructors, and a single induction
connects that ordinal to lookup in the actual rendered tree.

Constant descriptor families suffice for row stocks. Position-dependent
dictionary descriptors use `LocatedTree.lookup_property` directly instead.
-/

set_option autoImplicit false
namespace Tile.Checker.LocatedTree

/-- A path whose terminal node has the required data constructor. Parameters
from all sibling subtrees are implicit, so references do not copy stock data. -/
inductive MarkedRef {α : Type} (Mark : α → Type) :
    {lo n : Nat} → LocatedTree (fun _ => α) lo n → Type where
  | here {lo nl nr : Nat} {l : LocatedTree (fun _ => α) lo nl}
      {v : α} {r : LocatedTree (fun _ => α) (lo + nl + 1) nr}
      (mark : Mark v) : MarkedRef Mark (.node l v r)
  | left {lo nl nr : Nat} {l : LocatedTree (fun _ => α) lo nl}
      {v : α} {r : LocatedTree (fun _ => α) (lo + nl + 1) nr}
      (ref : MarkedRef Mark l) : MarkedRef Mark (.node l v r)
  | right {lo nl nr : Nat} {l : LocatedTree (fun _ => α) lo nl}
      {v : α} {r : LocatedTree (fun _ => α) (lo + nl + 1) nr}
      (ref : MarkedRef Mark r) : MarkedRef Mark (.node l v r)

namespace MarkedRef
variable {α β : Type} {Mark : α → Type}

/-- Zero-based ordinal relative to the referenced tree's interval. -/
def ordinal : {lo n : Nat} → {t : LocatedTree (fun _ => α) lo n} →
    MarkedRef Mark t → Nat
  | _, _, _, @MarkedRef.here _ _ _ nl _ _ _ _ _ => nl
  | _, _, _, .left ref => ordinal ref
  | _, _, _, @MarkedRef.right _ _ _ nl _ _ _ _ ref => nl + 1 + ordinal ref

/-- The terminal node's data value, read by the same structural path. -/
def value : {lo n : Nat} → {t : LocatedTree (fun _ => α) lo n} →
    MarkedRef Mark t → α
  | _, _, _, @MarkedRef.here _ _ _ _ _ _ v _ _ => v
  | _, _, _, .left ref => value ref
  | _, _, _, .right ref => value ref

/-- Constructor data at the terminal node. This is a value in `Type`, not
a generated equality or a premise added to any model-level theorem. -/
def marker : {lo n : Nat} → {t : LocatedTree (fun _ => α) lo n} →
    (ref : MarkedRef Mark t) → Mark ref.value
  | _, _, _, .here mark => mark
  | _, _, _, .left ref => marker ref
  | _, _, _, .right ref => marker ref

/-- Every reference is in range by the path and subtree lengths alone. -/
theorem ordinal_lt {lo n : Nat} {t : LocatedTree (fun _ => α) lo n}
    (ref : MarkedRef Mark t) : ref.ordinal < n := by
  induction ref with
  | here mark => simp only [ordinal]; omega
  | left ref ih => simp only [ordinal]; omega
  | right ref ih => simp only [ordinal]; omega

/-- Lookup in the actual erasure follows the same path. The theorem is
uniform in the tree and renderer and does not inspect generated occurrences. -/
theorem lookup (f : α → β) {lo n : Nat} {t : LocatedTree (fun _ => α) lo n}
    (ref : MarkedRef Mark t) :
    (t.render (fun _ => f)).get? ref.ordinal = some (f ref.value) := by
  induction ref with
  | here mark => simp [ordinal, value, render, IndexTree.T.get?]
  | @left lo nl nr l v r ref ih =>
      have hlt := ref.ordinal_lt
      simpa only [ordinal, value, render, IndexTree.T.get?, render_size,
        if_pos hlt] using ih
  | @right lo nl nr l v r ref ih =>
      have hlt : ¬ nl + 1 + ref.ordinal < nl := by omega
      have heq : ¬ nl + 1 + ref.ordinal = nl := by omega
      have hsub : nl + 1 + ref.ordinal - nl - 1 = ref.ordinal := by omega
      simpa only [ordinal, value, render, IndexTree.T.get?, render_size,
        if_neg hlt, if_neg heq, hsub] using ih

end MarkedRef
end Tile.Checker.LocatedTree
