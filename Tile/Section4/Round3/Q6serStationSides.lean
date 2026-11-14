/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStockFast
public import Tile.Section4.Round3.Q6serGen.Templates
public import Init.Data.List.Perm
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.List.Zip
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# Q6SER station side facts, proved at a variable station

`qstationOK s b` checks a station template: its head, its fork cell, the class
geometry of every cell (`qcellOK`), the two route checks, the length of the template
and the written bit (`qwriteOK`).  Only the route checks depend on the stock rows
along the route.  The other facts depend on the station only through its geometry,
and the geometry is not data: `qkindOf s b` is computed from the read bit `b`, the
written bit `(qdelta s b).1` and the class `qcls s b`.  The LU row of the template is
`qLu s` by construction of `reader`, and the suffix of row ordinals carries its
length (`QReaderRest.tail_length`).

So each side fact is proved once at a variable station: by unfolding the template
into `readerPrefix b ++ qsuffix (qkindOf s b)` and checking the seven geometry
suffixes (`decide +kernel` on a closed list of at most 666 cells), after one table
fact about the driver (`qcls_cases`): a tail station copies its read bit, and the
trigger station reads and writes `false`.

`qstationOK_of_route` replaces `qstationOK_of_parts` in the generated station checks,
which now prove only the two route checks of each station.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.ReaderStock

/-- **Driver-table fact.** Every station is ordinary (class 0), or a tail station
(class 1) that writes the bit it reads, or the trigger station (class 2), which reads
and writes `false`.  These are the facts the geometry selector `qkind` relies on;
they are a property of the literal driver table, checked per entry. -/
theorem qcls_cases (s : QState) (b : Bool) :
    qcls s b = 0 ∨ (qcls s b = 1 ∧ (qdelta s b).1 = b) ∨
      (qcls s b = 2 ∧ b = false ∧ (qdelta s b).1 = false) := by
  cases s <;> cases b <;> decide

/-- A geometry is the common reader prefix followed by its suffix. -/
theorem qsuffix_coordinates {b : Bool} (k : GeometryKind b) :
    k.coordinates readerGeometries = readerPrefix b ++ qsuffix k := by
  cases k <;> rfl

/-- The cells of a station template, at a variable station. -/
theorem qgeom_qgeoOf (s : QState) (b : Bool) :
    qgeom (qgeoOf s b) = readerPrefix b ++ qsuffix (qkindOf s b) :=
  (GeometryCatalog.at_ordinal readerGeometries (qkindOf s b)).trans (qsuffix_coordinates _)

/-- The row ordinals of a station template, at a variable station: the LU row is
`qLu s` by construction. -/
theorem qidx_eq (s : QState) (b : Bool) :
    qidx s b = qLu s :: (readerRest s b).ln :: (readerRest s b).pb :: (readerRest s b).bl ::
      (readerRest s b).entry.ordinal :: (readerRest s b).guard.ordinal :: (readerRest s b).tail := (rfl)

/-- The template has as many cells as row ordinals. -/
theorem qlen_ok (s : QState) (b : Bool) :
    (qgeom (qgeoOf s b)).length = (qidx s b).length := by
  rw [qgeom_qgeoOf, qidx_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, readerPrefix,
    (readerRest s b).tail_length] <;> omega

/-- The cells of the template are its geometry. -/
theorem qtemplate_fst (s : QState) (b : Bool) :
    (qtemplate s b).map Prod.fst = qgeom (qgeoOf s b) :=
  List.map_fst_zip (Nat.le_of_eq (qlen_ok s b))

/-- A scalar projection used only to prove distinctness: distinct projected
keys imply distinct cells, so no global injectivity assumption is needed. -/
private def qpositionKey (p : Position 3) : ℤ :=
  65536 * p 0 + 256 * p 1 + p 2

/-- Check strict increase by comparing adjacent keys only. -/
private def qincreasing : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && qincreasing (b :: xs)

private theorem qincreasing_lt {a x : ℤ} {xs : List ℤ} :
    qincreasing (a :: xs) = true → x ∈ xs → a < x := by
  induction xs generalizing a with
  | nil => intro _ hx; cases hx
  | cons b xs ih =>
    intro h hx
    have hs : a < b ∧ qincreasing (b :: xs) = true := by
      simpa only [qincreasing, Bool.and_eq_true, decide_eq_true_eq] using h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact lt_trans hs.1 (ih hs.2 hx)

private theorem qincreasing_nodup (xs : List ℤ) :
    qincreasing xs = true → xs.Nodup := by
  induction xs with
  | nil => intro _; exact List.Pairwise.nil
  | cons a xs ih =>
    intro h
    apply List.nodup_cons.mpr
    constructor
    · intro ha
      exact (lt_irrefl a) (qincreasing_lt h ha)
    · cases xs with
      | nil => exact List.Pairwise.nil
      | cons b xs =>
        simp only [qincreasing, Bool.and_eq_true] at h
        exact ih h.2

/-- Structural fuel makes the merge reducible in kernel checks. Exhausting
fuel preserves all entries by appending the remaining lists. -/
private def qmerge : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, a :: xs, b :: ys =>
    if a ≤ b then a :: qmerge n xs (b :: ys)
    else b :: qmerge n (a :: xs) ys

private theorem qmerge_perm (n : ℕ) (xs ys : List ℤ) :
    (qmerge n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp only [qmerge, List.nil_append]; exact List.Perm.refl _
    | cons a xs =>
      cases ys with
      | nil => simp only [qmerge, List.append_nil]; exact List.Perm.refl _
      | cons b ys =>
        simp only [qmerge]
        split
        · exact (ih xs (b :: ys)).cons a
        · exact ((ih (a :: xs) ys).cons b).trans List.perm_middle.symm

/-- A structurally recursive merge sort. The closed geometries require at
most ten binary splits; the permutation fact holds for every fuel value. -/
private def qsort : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | n + 1, xs =>
    if xs.length ≤ 1 then xs else
      let cut := xs.length / 2
      let left := qsort n (xs.take cut)
      let right := qsort n (xs.drop cut)
      qmerge (left.length + right.length) left right

private theorem qsort_perm (n : ℕ) (xs : List ℤ) :
    (qsort n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    simp only [qsort]
    split
    · exact List.Perm.refl _
    · apply (qmerge_perm _ _ _).trans
      simpa only [List.take_append_drop] using
        (ih (xs.take (xs.length / 2))).append (ih (xs.drop (xs.length / 2)))

/-- A compact Boolean check keeps the seven kernel checks' diagnostics small. -/
private def qgeometryKeyCheck {b : Bool} (k : GeometryKind b) : Bool :=
  let keys := (readerPrefix b ++ qsuffix k).map qpositionKey
  qincreasing (qsort 10 keys) &&
    (decide (qpositionKey (pos 31 1 1) ∉ keys) &&
      decide (qpositionKey (pos 31 2 0) ∉ keys))

/-- Each geometry has distinct cells, including either exit. Seven closed
checks sort scalar keys and inspect adjacent keys; the template is checked
once per geometry, without quadratic pairwise equality decisions. -/
private theorem qgeometry_nodup_exits {b : Bool} (k : GeometryKind b) :
    ((readerPrefix b ++ qsuffix k) ++ [pos 31 1 1]).Nodup ∧
      ((readerPrefix b ++ qsuffix k) ++ [pos 31 2 0]).Nodup := by
  have hc : qgeometryKeyCheck k = true := by
    cases k <;> decide +kernel
  have h : qincreasing (qsort 10 ((readerPrefix b ++ qsuffix k).map qpositionKey)) = true ∧
      qpositionKey (pos 31 1 1) ∉ (readerPrefix b ++ qsuffix k).map qpositionKey ∧
      qpositionKey (pos 31 2 0) ∉ (readerPrefix b ++ qsuffix k).map qpositionKey := by
    simpa only [qgeometryKeyCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
  have hkeys : ((readerPrefix b ++ qsuffix k).map qpositionKey).Nodup :=
    (qsort_perm 10 _).nodup_iff.mp (qincreasing_nodup _ h.1)
  have hn : (readerPrefix b ++ qsuffix k).Nodup :=
    List.Pairwise.of_map qpositionKey
      (fun _ _ hne heq => hne (congrArg qpositionKey heq)) hkeys
  constructor
  · apply List.Nodup.append hn (by simp)
    intro p hp hexit
    have heq := List.mem_singleton.mp hexit
    subst p
    exact h.2.1 (List.mem_map.mpr ⟨_, hp, rfl⟩)
  · apply List.Nodup.append hn (by simp)
    intro p hp hexit
    have heq := List.mem_singleton.mp hexit
    subst p
    exact h.2.2 (List.mem_map.mpr ⟨_, hp, rfl⟩)

/-- The template and its next-station exit have distinct positions. -/
theorem qnodup_next (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup := by
  rw [qtemplate_fst, qgeom_qgeoOf]
  exact (qgeometry_nodup_exits (qkindOf s b)).1

/-- The template and its completed-pass exit have distinct positions. -/
theorem qnodup_done (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup := by
  rw [qtemplate_fst, qgeom_qgeoOf]
  exact (qgeometry_nodup_exits (qkindOf s b)).2

/-- The template starts at the LU cell with the LU row of the state. -/
theorem qhead_ok (s : QState) (b : Bool) :
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) := by
  unfold qtemplate
  rw [qgeom_qgeoOf, qidx_eq]
  rfl

/-- Every geometry suffix ends at the decision fork. -/
theorem qsuffix_fork {b : Bool} (k : GeometryKind b) : pos 31 1 0 ∈ qsuffix k := by
  cases k <;> decide +kernel

/-- The template occupies the decision fork. -/
theorem qmem_ok (s : QState) (b : Bool) :
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst := by
  rw [qtemplate_fst, qgeom_qgeoOf]
  exact List.mem_append_right _ (qsuffix_fork _)

/-- Every cell of the template satisfies the geometry of its class: one closed
check per geometry, selected by the class and the read and written bits. -/
theorem qcell_ok (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true := by
  rw [qtemplate_fst, qgeom_qgeoOf]
  unfold qkindOf
  rcases qcls_cases s b with h | ⟨h, hc⟩ | ⟨h, hb, hc⟩
  · rw [h]; generalize (qdelta s b).1 = c; cases b <;> cases c <;> decide +kernel
  · rw [h, hc]; cases b <;> decide +kernel
  · subst hb; rw [h, hc]; decide +kernel

/-- The station deposits its written bit: one closed check per geometry. -/
theorem qwrite_ok (s : QState) (b : Bool) : qwriteOK s b = true := by
  simp only [qwriteOK, qgeom_qgeoOf, qkindOf]
  rcases qcls_cases s b with h | ⟨h, hc⟩ | ⟨h, hb, hc⟩
  · rw [h]; generalize (qdelta s b).1 = c; cases b <;> cases c <;> decide +kernel
  · rw [h, hc]; cases b <;> decide +kernel
  · subst hb; rw [h, hc]; decide +kernel

end Tile.Section4.Round3.Q6serGen

#print axioms Tile.Section4.Round3.Q6serGen.qnodup_next
#print axioms Tile.Section4.Round3.Q6serGen.qnodup_done
