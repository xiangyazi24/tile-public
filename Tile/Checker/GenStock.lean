/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# Stocks generated from a rule

`TreeStock.Stock` stores the rows of a stock and, for every direction, the
receiver buckets (the rows carrying each label on that face) as two separate
literal index trees.  Their agreement, `Stock.OK`, relates the two tables
entry by entry; for two independent literals nothing short of reading every
(row, face) incidence can establish it.

This module removes the second table instead of checking it.  A `GenStock` is
a stock given by its construction rule:

* a type of row indices `Row` and of labels `Lab` (in practice: a sum over the
  gadget kinds of the construction, each with exactly the parameters its tiles
  depend on), numbered by explicit partial inverses `encR`/`decR` and
  `encL`/`decL`;
* the faces of a row, `face`, and the owners of a label on a face, `owners`,
  both given by the rule, with the law `owners_spec` (a row owns a label on a
  face exactly when that face carries the label), proved once per label
  constructor of the rule.

`GenStock.toStock` renders both trees from the rule by `T.ofFn` (a balanced
tree built by structural recursion; a lookup reduces only the nodes on its own
root-to-leaf path), and `GenStock.ok` proves `Stock.OK` at a variable
`GenStock`: no table is walked, the proof does not depend on the size.

`Stock.rowsOKRange_of_ok` and `Stock.bucketsOKRange_of_ok` give the chunk
statements of a generated stock certificate (`rowsOKRange d lo n = true`,
`bucketsOKRange d lo n = true`) as consequences of `Stock.OK`, for every
range.
-/

set_option autoImplicit false

namespace Tile.Checker.IndexTree

variable {α : Type}

/-- The balanced tree listing `f lo, f (lo + 1), ..., f (lo + n - 1)`,
by structural recursion on the fuel `fuel` (enough when `n ≤ fuel`). -/
def T.ofFnAux (f : Nat → α) : Nat → Nat → Nat → T α
  | 0, _, _ => .leaf
  | fuel + 1, lo, n =>
      if n = 0 then .leaf
      else .node n (T.ofFnAux f fuel lo (n / 2)) (f (lo + n / 2))
        (T.ofFnAux f fuel (lo + n / 2 + 1) (n - n / 2 - 1))

/-- The balanced tree listing `f 0, ..., f (n - 1)`. -/
def T.ofFn (f : Nat → α) (n : Nat) : T α := T.ofFnAux f n 0 n

theorem T.ofFnAux_size (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).size = n
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, _ => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · simp only [T.ofFnAux, h0, if_false, T.size]

theorem T.ofFnAux_wf (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).wfB = true
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, h => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.wfB, Bool.and_eq_true, beq_iff_eq,
          T.ofFnAux_size f fuel _ _ h1, T.ofFnAux_size f fuel _ _ h2,
          T.ofFnAux_wf f fuel _ _ h1, T.ofFnAux_wf f fuel _ _ h2, and_true]
        omega

/-- **Lookup in a generated tree is the rule.** -/
theorem T.ofFnAux_get? (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → ∀ i,
      (T.ofFnAux f fuel lo n).get? i = if i < n then some (f (lo + i)) else none
  | 0, lo, n, h, i => by
      have : n = 0 := by omega
      subst this; simp [T.ofFnAux, T.get?]
  | fuel + 1, lo, n, h, i => by
      by_cases h0 : n = 0
      · subst h0; simp [T.ofFnAux, T.get?]
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.get?, T.ofFnAux_size f fuel _ _ h1]
        by_cases hl : i < n / 2
        · rw [if_pos hl, T.ofFnAux_get? f fuel lo _ h1 i, if_pos hl, if_pos (by omega)]
        · rw [if_neg hl]
          by_cases he : i = n / 2
          · rw [if_pos he, if_pos (by omega), he]
          · rw [if_neg he, T.ofFnAux_get? f fuel _ _ h2]
            by_cases hr : i - n / 2 - 1 < n - n / 2 - 1
            · rw [if_pos hr, if_pos (by omega)]
              congr 2
              omega
            · rw [if_neg hr, if_neg (by omega)]

@[simp] theorem T.ofFn_size (f : Nat → α) (n : Nat) : (T.ofFn f n).size = n :=
  T.ofFnAux_size f n 0 n le_rfl

theorem T.ofFn_wf (f : Nat → α) (n : Nat) : (T.ofFn f n).wfB = true :=
  T.ofFnAux_wf f n 0 n le_rfl

theorem T.ofFn_get? (f : Nat → α) (n i : Nat) :
    (T.ofFn f n).get? i = if i < n then some (f i) else none := by
  rw [T.ofFn, T.ofFnAux_get? f n 0 n le_rfl, Nat.zero_add]

end Tile.Checker.IndexTree

namespace Tile.Checker.TreeStock

open Tile.Geometry Tile.Checker.IndexTree

/-- The row with face code `f q` in direction `q`. -/
def TileRow.ofCodes (f : Direction 3 → Nat) : TileRow := ⟨f xm, f xp, f ym, f yp, f zm, f zp⟩

theorem TileRow.ofCodes_code (f : Direction 3 → Nat) (q : Direction 3) :
    (TileRow.ofCodes f).code q = f q := by
  revert q
  apply Stock.dir_cases (fun q => (TileRow.ofCodes f).code q = f q) <;>
    simp [TileRow.ofCodes, TileRow.code, xm, xp, ym, yp, zm, zp]

namespace Stock

variable {N : Nat} (s : Stock)

/-- The chunk statement of a completeness certificate holds on every range of
a stock with `OK`. -/
theorem rowsOKRange_of_ok (h : s.OK (N := N)) (d : Direction 3) (lo n : Nat) :
    s.rowsOKRange d lo n = true := by
  unfold rowsOKRange
  apply List.all_eq_true.mpr
  intro i _
  split
  · rfl
  · rename_i c hc
    by_cases hi : i < s.count
    · exact List.elem_eq_true_of_mem (h.complete d i hi c hc)
    · -- out of range: the default row is blank
      exfalso
      have : s.rowAt i = blankRow := by
        unfold rowAt
        rw [T.get?_eq _ h.rows_wf, List.getElem?_eq_none]
        · rfl
        · rw [← T.size_eq_length _ h.rows_wf]; exact Nat.le_of_not_lt hi
      rw [this, blankRow_code] at hc
      exact Nat.noConfusion hc

/-- The chunk statement of a soundness certificate holds on every range of a
stock with `OK`. -/
theorem bucketsOKRange_of_ok (h : s.OK (N := N)) (d : Direction 3) (lo n : Nat) :
    s.bucketsOKRange d lo n = true := by
  unfold bucketsOKRange
  apply List.all_eq_true.mpr
  intro c _
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨h1, h2⟩ := h.sound d c i hi
  simp [h1, h2]

end Stock

/-- **A stock given by its construction rule.**  Rows and labels are indexed by
types of the rule, numbered by explicit partial inverses; the owners of a label
on a face are given by the rule, with the law `owners_spec`. -/
structure GenStock (N : Nat) where
  /-- Row indices of the rule (e.g. gadget kind and its parameters). -/
  Row : Type
  /-- Labels of the rule. -/
  Lab : Type
  /-- Number of rows. -/
  nR : Nat
  encR : Row → Nat
  decR : Nat → Option Row
  encL : Lab → Nat
  decL : Nat → Option Lab
  /-- The faces of a row. -/
  face : Row → Direction 3 → Option Lab
  /-- The rows carrying a label on a face, by the rule. -/
  owners : Lab → Direction 3 → List Row
  encR_lt : ∀ r, encR r < nR
  decR_encR : ∀ r, decR (encR r) = some r
  encR_of_decR : ∀ i r, decR i = some r → encR r = i
  encL_lt : ∀ l, encL l < N
  decL_encL : ∀ l, decL (encL l) = some l
  encL_of_decL : ∀ c l, decL c = some l → encL l = c
  /-- **The owner law**: a row owns a label on a face exactly when that face
  carries the label. -/
  owners_spec : ∀ l d r, r ∈ owners l d ↔ face r d = some l

namespace GenStock

variable {N : Nat} (g : GenStock N)

/-- The numeric face code of a port (`0` blank, `c + 1` for label code `c`). -/
def codeOf : Option g.Lab → Nat
  | none => 0
  | some l => g.encL l + 1

/-- The numeric row at an index. -/
def rowOf (i : Nat) : TileRow :=
  match g.decR i with
  | none => blankRow
  | some r => TileRow.ofCodes fun q => g.codeOf (g.face r q)

/-- The numeric bucket of a label code. -/
def bucketOf (d : Direction 3) (c : Nat) : List Nat :=
  match g.decL c with
  | none => []
  | some l => (g.owners l d).map g.encR

/-- **The rendered stock**: both trees generated from the rule. -/
def toStock : Stock := ⟨T.ofFn g.rowOf g.nR, fun d => T.ofFn (g.bucketOf d) N⟩

theorem count_eq : g.toStock.count = g.nR := T.ofFn_size _ _

theorem rowAt_eq (i : Nat) (hi : i < g.nR) : g.toStock.rowAt i = g.rowOf i := by
  simp [toStock, Stock.rowAt, T.ofFn_get?, hi]

theorem bucketAt_eq (d : Direction 3) (c : Nat) :
    g.toStock.bucketAt d c = if c < N then g.bucketOf d c else [] := by
  unfold Stock.bucketAt toStock
  dsimp only
  rw [T.ofFn_get?]
  split <;> rfl

theorem codeOf_eq_succ {p : Option g.Lab} {c : Nat} (h : g.codeOf p = c + 1) :
    ∃ l, p = some l ∧ g.encL l = c := by
  cases p with
  | none => exact Nat.noConfusion h
  | some l => exact ⟨l, rfl, Nat.succ.inj h⟩

/-- **The rendered stock is consistent**, at a variable rule. -/
theorem ok : g.toStock.OK (N := N) where
  rows_wf := T.ofFn_wf _ _
  bucket_wf := fun _ => T.ofFn_wf _ _
  bucket_size := fun _ => by simp [toStock]
  sound := by
    intro d c i hi
    rw [bucketAt_eq] at hi
    split at hi
    · unfold bucketOf at hi
      split at hi
      · simp at hi
      · rename_i l hl
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        have hlt := g.encR_lt r
        refine ⟨by rw [count_eq]; exact hlt, ?_⟩
        rw [rowAt_eq g _ hlt]
        unfold rowOf
        rw [g.decR_encR r]
        dsimp only
        rw [TileRow.ofCodes_code, (g.owners_spec l d r).mp hr]
        show g.encL l + 1 = c + 1
        rw [g.encL_of_decL c l hl]
    · simp at hi
  complete := by
    intro d i hi c hc
    rw [count_eq] at hi
    rw [rowAt_eq g i hi] at hc
    unfold rowOf at hc
    split at hc
    · rw [blankRow_code] at hc; exact Nat.noConfusion hc
    · rename_i r hr
      rw [TileRow.ofCodes_code] at hc
      obtain ⟨l, hl, rfl⟩ := g.codeOf_eq_succ hc
      rw [bucketAt_eq, if_pos (g.encL_lt l)]
      unfold bucketOf
      rw [g.decL_encL l]
      dsimp only
      exact List.mem_map.mpr ⟨r, (g.owners_spec l d r).mpr hl, g.encR_of_decR i r hr⟩

/-- The chunk statements of a rendered stock, for every range, without any
evaluation of the tables. -/
theorem rowsOKRange (d : Direction 3) (lo n : Nat) : g.toStock.rowsOKRange d lo n = true :=
  g.toStock.rowsOKRange_of_ok g.ok d lo n

theorem bucketsOKRange (d : Direction 3) (lo n : Nat) :
    g.toStock.bucketsOKRange d lo n = true :=
  g.toStock.bucketsOKRange_of_ok g.ok d lo n

end GenStock

/-- **A stock given by templates.**  Every parameter `p : P` has a local
template of `n` tiles; `params l` lists the parameters whose template may carry
the label `l` (for a label that names its own gadget, one parameter; for a
merge into a shared successor, its predecessors in the driver).  The owners of
a label are then found by searching those local templates only, never the
stock, and the owner law of `GenStock` holds by `params_spec`. -/
structure TemplateStock (N : Nat) where
  P : Type
  Lab : Type
  [decLab : DecidableEq Lab]
  n : Nat
  nP : Nat
  encP : P → Nat
  decP : Nat → Option P
  encP_lt : ∀ p, encP p < nP
  decP_encP : ∀ p, decP (encP p) = some p
  encP_of_decP : ∀ i p, decP i = some p → encP p = i
  encL : Lab → Nat
  decL : Nat → Option Lab
  encL_lt : ∀ l, encL l < N
  decL_encL : ∀ l, decL (encL l) = some l
  encL_of_decL : ∀ c l, decL c = some l → encL l = c
  /-- The local template of a parameter. -/
  tile : P → Fin n → Direction 3 → Option Lab
  /-- The parameters whose template may carry a label. -/
  params : Lab → List P
  /-- **Every label of a template names its parameter.** -/
  params_spec : ∀ p i d l, tile p i d = some l → p ∈ params l

namespace TemplateStock

variable {N : Nat} (t : TemplateStock N)

attribute [instance] TemplateStock.decLab

/-- The template rows: parameter and local position. -/
def decR (k : Nat) : Option (t.P × Fin t.n) :=
  if h : k % t.n < t.n then (t.decP (k / t.n)).map fun p => (p, ⟨k % t.n, h⟩) else none

/-- The owners of a label on a face: a search of the named local templates. -/
def owners (l : t.Lab) (d : Direction 3) : List (t.P × Fin t.n) :=
  (t.params l).flatMap fun p =>
    ((List.finRange t.n).filter fun i => decide (t.tile p i d = some l)).map fun i => (p, i)

theorem mem_owners (l : t.Lab) (d : Direction 3) (r : t.P × Fin t.n) :
    r ∈ t.owners l d ↔ t.tile r.1 r.2 d = some l := by
  obtain ⟨p, i⟩ := r
  simp only [owners, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨q, -, j, hj, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    exact hj
  · intro h
    exact ⟨p, t.params_spec p i d l h, i, h, rfl⟩

/-- **The generated stock of a template family.** -/
def toGen : GenStock N where
  Row := t.P × Fin t.n
  Lab := t.Lab
  nR := t.nP * t.n
  encR r := t.encP r.1 * t.n + r.2.val
  decR := t.decR
  encL := t.encL
  decL := t.decL
  face r := t.tile r.1 r.2
  owners := t.owners
  encR_lt r := by
    have h1 := t.encP_lt r.1
    have h2 := r.2.isLt
    calc t.encP r.1 * t.n + r.2.val < t.encP r.1 * t.n + t.n := by omega
      _ = (t.encP r.1 + 1) * t.n := (Nat.succ_mul _ _).symm
      _ ≤ t.nP * t.n := Nat.mul_le_mul_right _ h1
  decR_encR r := by
    obtain ⟨p, i⟩ := r
    have hn : 0 < t.n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hdiv : (t.encP p * t.n + i.val) / t.n = t.encP p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hmod : (t.encP p * t.n + i.val) % t.n = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    unfold decR
    rw [dif_pos (Nat.mod_lt _ hn)]
    simp only [hdiv, t.decP_encP p, Option.map_some]
    congr
  encR_of_decR k r h := by
    unfold decR at h
    split at h
    · obtain ⟨q, hq, hr⟩ := Option.map_eq_some_iff.mp h
      subst hr
      dsimp only
      rw [t.encP_of_decP _ _ hq]
      exact Nat.div_add_mod' k t.n
    · cases h
  encL_lt := t.encL_lt
  decL_encL := t.decL_encL
  encL_of_decL := t.encL_of_decL
  owners_spec l d r := t.mem_owners l d r

/-- The stock of a template family is consistent, at a variable family. -/
theorem ok : t.toGen.toStock.OK (N := N) := t.toGen.ok

end TemplateStock

end Tile.Checker.TreeStock
