/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.IndexTree

@[expose] public section


/-!
# Position-indexed generated trees

A generated dictionary can reserve constructors for distinguished numeric
positions. `LocatedTree D lo n` contains data of type `D i` at each absolute
position `i` in its interval. Its shape determines all sizes and positions;
no generated leaf carries a lookup equality or a predicate certificate.

Erasure retains the balanced `IndexTree` lookup representation used by the
stock checker. The lookup theorem below transfers a constructor theorem for
`D i` to the actual lookup position, uniformly for every generated tree.
-/

set_option autoImplicit false

namespace Tile.Checker

/-- Intrinsically positioned data, with the interval length in the type.
The middle value has exactly the position determined by the left subtree. -/
inductive LocatedTree (D : Nat → Type) : Nat → Nat → Type where
  | leaf (lo : Nat) : LocatedTree D lo 0
  | node {lo nl nr : Nat} (left : LocatedTree D lo nl)
      (value : D (lo + nl)) (right : LocatedTree D (lo + nl + 1) nr) :
      LocatedTree D lo (nl + 1 + nr)

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Render the positioned values, preserving the in-order sequence and
logarithmic lookup shape. Size annotations are derived from the type. -/
def render (f : (i : Nat) → D i → α) :
    {lo n : Nat} → LocatedTree D lo n → IndexTree.T α
  | _, _, .leaf _ => .leaf
  | _, _, @LocatedTree.node _ _ nl nr l v r =>
      .node (nl + 1 + nr) (render f l) (f _ v) (render f r)

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Every position inside the intrinsic interval has an actual rendered
value. This supplies existence as well as uniqueness for reserved positions. -/
theorem lookup_exists (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) (hi : i < n) :
    ∃ x, (render f t).get? i = some x := by
  induction t generalizing i with
  | leaf => omega
  | @node lo nl nr l v r hl hr =>
      by_cases hlt : i < nl
      · obtain ⟨x, hx⟩ := hl i hlt
        exact ⟨x, by simpa only [render, IndexTree.T.get?, render_size, if_pos hlt] using hx⟩
      · by_cases heq : i = nl
        · exact ⟨f _ v, by simp only [render, IndexTree.T.get?, render_size,
            if_neg hlt, if_pos heq]⟩
        · obtain ⟨x, hx⟩ := hr (i - nl - 1) (by omega)
          exact ⟨x, by simpa only [render, IndexTree.T.get?, render_size, if_neg hlt, if_neg heq]
                          using hx⟩

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree
end Tile.Checker
