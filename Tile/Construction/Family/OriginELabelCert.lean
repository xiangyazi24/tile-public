/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Init.Data.String.Lemmas.StringOrder
public import Tile.Construction.Family.OriginELabelBase
import all Tile.Construction.Family.OriginEProbeData

@[expose] public section


/-!
# The ORIGIN-E label codebook is strictly ordered, hence injective

The codebook `nativeLabelsTree` holds 17,931 string literals. In Lean 4.33 a `String` is a UTF-8
byte array, and comparing two literals in the kernel decodes both (about 100 MB per label, see
lean pattern). So the order is checked on character lists:

* `charsTree`: the codebook tree with every label replaced by its character list, built by the
  command `origin_chars_tree` from the definition of `nativeLabelsTree`;
  `codebook_chars : nativeLabelsTree = tmap String.ofList charsTree` is checked by the kernel
  alone (`kernel_rfl`);
* `okT`: a tree-shaped check that the in-order entries are strictly increasing (recursion depth
  is the tree height), with `okT_chain` turning it into the chain of neighbouring pairs;
* `adjacent`, `strict`, `label_injective`: the statements consumers use.

This replaces 72 generated `ordered` chunks over `String` (18 modules of 33-39 GB each).
No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert


open Lean Elab Command Meta
open Tile.Checker.IndexTree
open Tile.Construction.Family.OriginELabelBase (labelAt)
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

/-- `kernel_rfl name : a = b` adds the theorem `name : a = b := Eq.refl a`; the kernel checks
that `a` and `b` are definitionally equal. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty ← Term.elabTerm t (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let some (α, a, _) := ty.eq? | throwError "kernel_rfl: not an equation"
    let u ← getLevel α
    let val := mkApp2 (mkConst ``Eq.refl [u]) α a
    addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := val })

/-- The tree term of `e` with every string literal replaced by its character list and the
element type `String` by `List Char`; block constants are unfolded. -/
meta partial def convTree (e : Expr) : MetaM Expr := do
  let ty := mkApp (mkConst ``List [0]) (mkConst ``Char)
  match e with
  | .lit (.strVal s) => return toExpr s.toList
  | .mdata _ b => convTree b
  | .const n _ =>
    if n == ``T.leaf then throwError "convTree: bare leaf"
    let some v := (← getEnv).find? n | throwError "convTree: unknown {n}"
    let some val := v.value? | throwError "convTree: no value {n}"
    convTree val
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``T.leaf && args.size == 1 then
      return mkApp (mkConst ``T.leaf) ty
    else if f.isConstOf ``T.node && args.size == 5 then
      return mkApp5 (mkConst ``T.node) ty args[1]! (← convTree args[2]!) (← convTree args[3]!)
        (← convTree args[4]!)
    else throwError "convTree: unexpected {e}"

/-- `origin_chars_tree name` defines `name : T (List Char)`: the codebook tree, node for node,
with every label replaced by its character list. -/
elab "origin_chars_tree " n:ident : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty := mkApp (mkConst ``List [0]) (mkConst ``Char)
    let value ← convTree (mkConst ``nativeLabelsTree)
    let tTy := mkApp (mkConst ``T) ty
    let dv : DefinitionVal :=
      { name := declName, levelParams := [], type := tTy, value := value,
        hints := .regular 0, safety := .safe }
    addDecl (.defnDecl dv)

/-! ## Two structural tree operations -/

variable {α β : Type}

/-- Map every entry of a tree. -/
def tmap (f : α → β) : T α → T β
  | .leaf => .leaf
  | .node n l v r => .node n (tmap f l) (f v) (tmap f r)


theorem size_tmap (f : α → β) : ∀ t : T α, (tmap f t).size = t.size
  | .leaf => rfl
  | .node _ _ _ _ => rfl

theorem get?_tmap (f : α → β) : ∀ (t : T α) (i : Nat), (tmap f t).get? i = (t.get? i).map f
  | .leaf, _ => rfl
  | .node n l v r, i => by
      simp only [tmap, T.get?, size_tmap]
      split_ifs
      · exact get?_tmap f l i
      · rfl
      · exact get?_tmap f r _


origin_chars_tree charsTree

kernel_rfl codebook_chars : nativeLabelsTree = tmap String.ofList charsTree

/-- Every neighbouring pair of a list of character lists is strictly increasing. -/
def chainLt : List (List Char) → Bool
  | a :: b :: rest => decide (a < b) && chainLt (b :: rest)
  | _ => true

theorem chainLt_get : ∀ (l : List (List Char)), chainLt l = true →
    ∀ (i : Nat) (h : i + 1 < l.length), l[i] < l[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, hc, i, h => by
      simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases i with
      | zero => exact hc.1
      | succ i =>
        have h' : i + 1 < (b :: rest).length := by simp at h ⊢; omega
        exact chainLt_get (b :: rest) hc.2 i h'

theorem chainLt_append : ∀ (l₁ l₂ : List (List Char)) (v : List Char),
    chainLt l₁ = true → chainLt (v :: l₂) = true →
    (∀ b, l₁.getLast? = some b → b < v) → chainLt (l₁ ++ v :: l₂) = true
  | [], _, _, _, h2, _ => by simpa using h2
  | [a], l₂, v, _, h2, hl => by
      simp only [List.cons_append, List.nil_append, chainLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl a rfl, h2⟩
  | a :: b :: rest, l₂, v, h1, h2, hl => by
      simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at h1
      have ih := chainLt_append (b :: rest) l₂ v h1.2 h2
        (fun c hc => hl c (by rw [List.getLast?_cons_cons]; exact hc))
      simp only [List.cons_append] at ih ⊢
      simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1.1, ih⟩

/-- First and last entries of a tree, and the tree-shaped order check (recursion depth is the
tree height, not the number of labels). -/
def firstT : T (List Char) → Option (List Char)
  | .leaf => none
  | .node _ l v _ => match firstT l with
    | none => some v
    | some a => some a

def lastT : T (List Char) → Option (List Char)
  | .leaf => none
  | .node _ _ v r => match lastT r with
    | none => some v
    | some b => some b

def okT : T (List Char) → Bool
  | .leaf => true
  | .node _ l v r => okT l && okT r &&
      (match lastT l with
        | none => true
        | some b => decide (b < v)) &&
      (match firstT r with
        | none => true
        | some a => decide (v < a))

theorem firstT_eq : ∀ t : T (List Char), firstT t = t.toList.head?
  | .leaf => rfl
  | .node _ l v r => by
      simp only [firstT, T.toList, firstT_eq l]
      rcases l.toList with _ | ⟨a, as⟩ <;> rfl

theorem lastT_eq : ∀ t : T (List Char), lastT t = t.toList.getLast?
  | .leaf => rfl
  | .node _ l v r => by
      simp only [lastT, T.toList, lastT_eq r, List.getLast?_append, List.getLast?_cons]
      rcases r.toList.getLast? with _ | b <;> simp

theorem okT_chain : ∀ t : T (List Char), okT t = true → chainLt t.toList = true
  | .leaf, _ => rfl
  | .node _ l v r, h => by
      simp only [okT, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hl, hr⟩, hlast⟩, hfirst⟩ := h
      simp only [T.toList]
      apply chainLt_append _ _ _ (okT_chain l hl)
      · have hcr := okT_chain r hr
        rw [firstT_eq] at hfirst
        rcases hrl : r.toList with _ | ⟨a, as⟩
        · rfl
        · rw [hrl] at hcr hfirst
          simp only [List.head?_cons, decide_eq_true_eq] at hfirst
          simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hfirst, hcr⟩
      · intro b hb
        rw [lastT_eq, hb] at hlast
        simpa using hlast


/-! ## The order check, split into 16 subtrees

`okT charsTree` in one declaration peaks at 28 GB. Each kernel check that unfolds `charsTree`
also keeps about 90 MB, so 256 subtree declarations cost 24 GB again. Sixteen subtrees, plus
one boundary check per inner node of the top four levels, peak at 5.5 GB (measured on
the build host, 2026-10-30). -/

/-- The child on side `b` (`true` = right); a leaf stays a leaf. -/
def child (b : Bool) : T (List Char) → T (List Char)
  | .leaf => .leaf
  | .node _ l _ r => if b then r else l

/-- The subtree reached by following `p` from the root. -/
def sub (p : List Bool) (t : T (List Char)) : T (List Char) := p.foldl (fun t b => child b t) t

theorem sub_snoc (p : List Bool) (b : Bool) (t : T (List Char)) :
    sub (p ++ [b]) t = child b (sub p t) := by
  simp [sub, List.foldl_append]

/-- The boundary conditions `okT` checks at the root of a tree. -/
def bnd : T (List Char) → Bool
  | .leaf => true
  | .node _ l v r =>
      (match lastT l with
        | none => true
        | some b => decide (b < v)) &&
      (match firstT r with
        | none => true
        | some a => decide (v < a))

theorem okT_split (t : T (List Char)) :
    okT t = (okT (child false t) && okT (child true t) && bnd t) := by
  cases t with
  | leaf => rfl
  | node n l v r => simp only [okT, child, bnd, Bool.and_assoc, if_true]; rfl

theorem wf_true : charsTree.wfB = true := by decide +kernel
theorem size_true : charsTree.size = 17931 := by decide +kernel
theorem ok_r0000 : okT (sub [false, false, false, false] charsTree) = true := by decide +kernel
theorem ok_r0001 : okT (sub [false, false, false, true] charsTree) = true := by decide +kernel
theorem ok_r0010 : okT (sub [false, false, true, false] charsTree) = true := by decide +kernel
theorem ok_r0011 : okT (sub [false, false, true, true] charsTree) = true := by decide +kernel
theorem ok_r0100 : okT (sub [false, true, false, false] charsTree) = true := by decide +kernel
theorem ok_r0101 : okT (sub [false, true, false, true] charsTree) = true := by decide +kernel
theorem ok_r0110 : okT (sub [false, true, true, false] charsTree) = true := by decide +kernel
theorem ok_r0111 : okT (sub [false, true, true, true] charsTree) = true := by decide +kernel
theorem ok_r1000 : okT (sub [true, false, false, false] charsTree) = true := by decide +kernel
theorem ok_r1001 : okT (sub [true, false, false, true] charsTree) = true := by decide +kernel
theorem ok_r1010 : okT (sub [true, false, true, false] charsTree) = true := by decide +kernel
theorem ok_r1011 : okT (sub [true, false, true, true] charsTree) = true := by decide +kernel
theorem ok_r1100 : okT (sub [true, true, false, false] charsTree) = true := by decide +kernel
theorem ok_r1101 : okT (sub [true, true, false, true] charsTree) = true := by decide +kernel
theorem ok_r1110 : okT (sub [true, true, true, false] charsTree) = true := by decide +kernel
theorem ok_r1111 : okT (sub [true, true, true, true] charsTree) = true := by decide +kernel
theorem bnd_r000 : bnd (sub [false, false, false] charsTree) = true := by decide +kernel
theorem ok_r000 : okT (sub [false, false, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0000, ok_r0001, bnd_r000, Bool.and_self]
theorem bnd_r001 : bnd (sub [false, false, true] charsTree) = true := by decide +kernel
theorem ok_r001 : okT (sub [false, false, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0010, ok_r0011, bnd_r001, Bool.and_self]
theorem bnd_r010 : bnd (sub [false, true, false] charsTree) = true := by decide +kernel
theorem ok_r010 : okT (sub [false, true, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0100, ok_r0101, bnd_r010, Bool.and_self]
theorem bnd_r011 : bnd (sub [false, true, true] charsTree) = true := by decide +kernel
theorem ok_r011 : okT (sub [false, true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0110, ok_r0111, bnd_r011, Bool.and_self]
theorem bnd_r100 : bnd (sub [true, false, false] charsTree) = true := by decide +kernel
theorem ok_r100 : okT (sub [true, false, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1000, ok_r1001, bnd_r100, Bool.and_self]
theorem bnd_r101 : bnd (sub [true, false, true] charsTree) = true := by decide +kernel
theorem ok_r101 : okT (sub [true, false, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1010, ok_r1011, bnd_r101, Bool.and_self]
theorem bnd_r110 : bnd (sub [true, true, false] charsTree) = true := by decide +kernel
theorem ok_r110 : okT (sub [true, true, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1100, ok_r1101, bnd_r110, Bool.and_self]
theorem bnd_r111 : bnd (sub [true, true, true] charsTree) = true := by decide +kernel
theorem ok_r111 : okT (sub [true, true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1110, ok_r1111, bnd_r111, Bool.and_self]
theorem bnd_r00 : bnd (sub [false, false] charsTree) = true := by decide +kernel
theorem ok_r00 : okT (sub [false, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r000, ok_r001, bnd_r00, Bool.and_self]
theorem bnd_r01 : bnd (sub [false, true] charsTree) = true := by decide +kernel
theorem ok_r01 : okT (sub [false, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r010, ok_r011, bnd_r01, Bool.and_self]
theorem bnd_r10 : bnd (sub [true, false] charsTree) = true := by decide +kernel
theorem ok_r10 : okT (sub [true, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r100, ok_r101, bnd_r10, Bool.and_self]
theorem bnd_r11 : bnd (sub [true, true] charsTree) = true := by decide +kernel
theorem ok_r11 : okT (sub [true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r110, ok_r111, bnd_r11, Bool.and_self]
theorem bnd_r0 : bnd (sub [false] charsTree) = true := by decide +kernel
theorem ok_r0 : okT (sub [false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r00, ok_r01, bnd_r0, Bool.and_self]
theorem bnd_r1 : bnd (sub [true] charsTree) = true := by decide +kernel
theorem ok_r1 : okT (sub [true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r10, ok_r11, bnd_r1, Bool.and_self]
theorem bnd_r : bnd (sub [] charsTree) = true := by decide +kernel
theorem ok_r : okT (sub [] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0, ok_r1, bnd_r, Bool.and_self]

theorem okT_charsTree : okT charsTree = true := ok_r

theorem labelAt_eq (i : Nat) (hwf : charsTree.wfB = true) (hi : i < charsTree.toList.length) :
    labelAt i = String.ofList (charsTree.toList[i]) := by
  unfold labelAt
  rw [codebook_chars, get?_tmap, T.get?_eq _ hwf, List.getElem?_eq_getElem hi]
  rfl

theorem ofList_lt {a b : List Char} (h : a < b) : String.ofList a < String.ofList b := by
  show (String.ofList a).toList < (String.ofList b).toList
  rw [String.toList_ofList, String.toList_ofList]
  exact h

/-- Every adjacent pair in the pinned label codebook is strictly ordered. -/
theorem adjacent (i : Nat) (hi : i < 17930) : labelAt i < labelAt (i + 1) := by
  have hwf := wf_true
  have hsz := size_true
  have hok := okT_charsTree
  have hlen : charsTree.toList.length = 17931 := by rw [← T.size_eq_length _ hwf, hsz]
  rw [labelAt_eq i hwf (by omega), labelAt_eq (i + 1) hwf (by omega)]
  exact ofList_lt (chainLt_get _ (okT_chain _ hok) i (by omega))

/-- Strict order between any two codebook positions. -/
theorem strict : ∀ i j : Nat, i < j → j < 17931 → labelAt i < labelAt j := by
  intro i j
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    intro hij hj
    by_cases heq : i = j
    · subst i
      exact adjacent j (by omega)
    · have hij' : i < j := by omega
      exact String.lt_trans (ih i hij' (by omega)) (adjacent j (by omega))

/-- The actual String spelling map from native codes is injective. -/
theorem label_injective : Function.Injective (fun i : Fin 17931 => labelAt i.val) := by
  intro i j h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (String.ne_of_lt (strict i.val j.val hij j.isLt)) h
  · exact (String.ne_of_lt (strict j.val i.val hji i.isLt)) h.symm

end Tile.Construction.Family.OriginELabelCert

#print axioms Tile.Construction.Family.OriginELabelCert.label_injective
