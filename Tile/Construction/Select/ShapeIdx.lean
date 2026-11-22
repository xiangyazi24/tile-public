/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.RowGeom
import Tile.Construction.Select.SlotGeometry
import Tile.Construction.Select.Certificate
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# Path-order facts of the even SELECT shapes, and their Prop forms (chunk (c), part 3)

`Tile.Construction.Select.ShapeFacts.recvAll_eq` places every receiver of a non-boundary glued face
at the neighbouring position.  For the prefix invariant of the confinement induction we also need
its
**path order**: the receiver either has the sender's cell as the predecessor cell in its own
shape (a forward bond), or sits at the sender's predecessor cell (a backward bond).  On a forward
bond whose facing value list is `[t]`, the receiver carries no `s`.  (Shapes are compared by cell,
not by index: the four shapes share their tail cells at different indices.)  The launch slot (index
`0`) carries no `t`.  All checks are `decide +kernel` on the fixed shapes; the second half of the
file unpacks them, and `recvAll_eq`, `launchAll_eq`, `commitAll_eq`, into the Prop lemmas used by
`Tile.Construction.Select.Confine`.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the fixed shapes and extras.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)
open Tile.Construction.Select.Fibres (canon)
open Tile.Construction.Select.BondGraph (shapeLen dirs)
open Tile.Construction.Select.ShapeFacts (evenData_side shapes mem_shapes boundary after cls recvOK
    recvAll
  launchAll commitAll)

/-- The index check of one glued face `(A, j, y, f)`: every receiver `z` (index `j'` of shape
`B`) is either the next slot of its own shape after `y`'s cell (and then, if the facing value list
is `[t]`, it carries no `s`), or `y`'s own predecessor cell. -/
def idxOK (D : Data) (A : Bool × Bool) (j : ℕ) (y : Slot) (f : Direction 3) (c : ℕ) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    if cls zj.1.2.1 f.opposite = some (canon c) then
      (decide (1 ≤ zj.2) &&
          (((D.slots bb.1 bb.2)[zj.2 - 1]?).map Prod.fst == some y.1) &&
          ((y.2.1.face f).map Prod.snd != some [Sel.t] || !(zj.1.2.1.sels.elem Sel.s))) ||
        (decide (1 ≤ j) && (((D.slots A.1 A.2)[j - 1]?).map Prod.fst == some zj.1.1))
    else true

def idxAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f || idxOK D bb yj.2 yj.1 f c
    | none => true

/-- The launch slot carries no `t`. -/
def luAll (D : Data) : Bool :=
  shapes.all fun bb => ((D.slots bb.1 bb.2)[0]?).all fun y => !(y.2.1.sels.elem Sel.t)


theorem idxAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    idxAll { D with optTable := o } = idxAll D := rfl

theorem idxAll_eq (i : Fin 4) : idxAll (Tile.Construction.Family.Select.evenData i) = true := by
  rw [evenData_side i, idxAll_opt]
  decide +kernel

theorem luAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    luAll { D with optTable := o } = luAll D := rfl

/-! ## Prop forms -/

theorem mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- Decoding the Boolean "after" transfer. -/
theorem after_decode {a b c d : Bool}
    (h : (!a || b || c || d) = true) (ha : a = true) : b = true ∨ c = true ∨ d = true := by
  subst ha
  cases b <;> cases c <;> cases d <;> simp_all

/-- **Receivers of a non-boundary glued face.** -/
theorem recv (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    {bb' bp' : Bool} {j' : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j']? = some z)
    (hc : cls z.2.1 f.opposite = some (canon c)) :
    z.1 = Tile.ATAM.nbr y.1 f ∧
      (after bb' j' = true → after bb j = true ∨ (bb = false ∧ j = 8) ∨
        (j = 4 ∧ bb' = true ∧ j' = 5)) ∧
      (z.2.1.face f.opposite).map Prod.snd = some A ∧
      ((1 ≤ j' ∧ (((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j' - 1]?).map
          Prod.fst = some y.1 ∧
          (A = [Sel.t] → Sel.s ∉ z.2.1.sels)) ∨
        (1 ≤ j ∧ (((Tile.Construction.Family.Select.evenData i).slots bb bp)[j - 1]?).map Prod.fst =
            some z.1)) := by
  have h1 := Tile.Construction.Select.ShapeFacts.recvAll_eq i
  have h2 := idxAll_eq i
  unfold recvAll at h1
  unfold idxAll at h2
  rw [List.all_eq_true] at h1 h2
  have h1a := h1 (bb, bp) (mem_shapes bb bp)
  have h2a := h2 (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1a h2a
  have h1b := h1a (y, j) (mem_zipIdx hy)
  have h2b := h2a (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h1b h2b
  have h1c := h1b f (mem_dirs f)
  have h2c := h2b f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or] at h1c h2c
  unfold recvOK at h1c
  unfold idxOK at h2c
  rw [List.all_eq_true] at h1c h2c
  have h1d := h1c (bb', bp') (mem_shapes bb' bp')
  have h2d := h2c (bb', bp') (mem_shapes bb' bp')
  rw [List.all_eq_true] at h1d h2d
  have h1e := h1d (z, j') (mem_zipIdx hz)
  have h2e := h2d (z, j') (mem_zipIdx hz)
  simp only [hc, if_true] at h1e h2e
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1e
  obtain ⟨⟨hpos, hraw⟩, hsel⟩ := h1e
  refine ⟨of_decide_eq_true hpos, ?_, ?_, ?_⟩
  · intro ha
    rcases after_decode hraw ha with h | h | h
    · exact Or.inl h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr (Or.inl h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)
  · simpa [hf] using hsel
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hf,
      Option.map_some, bne_iff_ne, ne_eq, Option.some.injEq, Bool.not_eq_true',
      List.elem_eq_mem, decide_eq_false_iff_not] at h2e
    rcases h2e with ⟨⟨hj, hp⟩, hts⟩ | ⟨hj, hp⟩
    · exact Or.inl ⟨hj, hp, fun hA => by
        rcases hts with hts | hts
        · exact absurd hA hts
        · exact hts⟩
    · exact Or.inr ⟨hj, hp⟩

/-- No extra receives a non-boundary glued face. -/
theorem recv_extra (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    (t : PTile) (ht : t ∈ (Tile.Construction.Family.Select.evenData i).extras) :
    (t f.opposite).map (fun x => canon x.1) ≠ some (canon c) := by
  have h := Tile.Construction.Select.ShapeFacts.extraAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.extraAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or, List.all_eq_true] at h3
  simpa using h3 t ht

/-- Launch facts: class `5` on `+z` only at the last slot, on `-z` only at `LU`; no slot has
class `37` on `-y`; extras carry no class `5` on `±z`, and class `37` on `-y` only with one value
below `4`. -/
theorem launch_zm (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z)
        (hc : cls z.2.1 zm = some 5) :
    j = 0 ∧ z.1 = pos (-1) 1 1 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h1
  exact h1.1.2

theorem no_ym37 (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z) : cls z.2.1 ym ≠
        some 37 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h1
  exact h1.2

theorem extra_launch (i : Fin 4) (t : PTile) (ht : t ∈
    (Tile.Construction.Family.Select.evenData i).extras) :
    (t zp).map (fun x => canon x.1) ≠ some 5 ∧ (t zm).map (fun x => canon x.1) ≠ some 5 ∧
      ∀ c A, t ym = some (c, A) → c = 37 → ∃ v, A = [v] ∧ v < 4 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 t ht
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  refine ⟨by simpa using a1, by simpa using a2, ?_⟩
  intro c A hA hc
  rw [hA] at a3
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at a3
  obtain ⟨hl, hall⟩ := a3
  match A, hl with
  | [v], _ => exact ⟨v, rfl, hall v (by simp)⟩

/-- The commit layout of the read-zero shapes, the fork and the read-one choice. -/
theorem commit_pos (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map Prod.fst =
        some (pos 0 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map (fun z => z.2.1) =
      some (Tile.Construction.Native.SelectClassifier.commitKind i false bp) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[7]?).map Prod.fst =
        some (pos 1 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[9]?).map Prod.fst =
        some (pos 0 (-1) 1) := by
  have h := Tile.Construction.Select.ShapeFacts.commitAll_eq i
  unfold commitAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 bp (by cases bp <;> simp)
  obtain ⟨⟨a, b⟩, c⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · cases hz8 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[8]? <;>
    cases hz7 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[7]? <;>
    cases hz9 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[9]? <;>
    simp_all

/-! ## The read branches and the transition slot -/

/-- The four branch cells (indices `5..8`) of the shapes reading `b`. -/
def branchCells (b : Bool) : List (Position 3) :=
  if b then [pos 2 2 0, pos 1 2 0, pos 1 3 0, pos 0 3 0]
  else [pos 2 0 0, pos 1 0 0, pos 1 (-1) 0, pos 0 (-1) 0]

/-- Branch cells occur only at indices `5..8` of the shapes of their read bit, indices `5..8`
are branch cells, and slot `5` of the shapes reading `b` is the read guard of the other bit. -/
def branchAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    ([false, true].all fun b =>
      !((branchCells b).elem zj.1.1) || (bb.1 == b && 5 ≤ zj.2 && zj.2 ≤ 8)) &&
    (!(5 ≤ zj.2 && zj.2 ≤ 8) || (branchCells bb.1).elem zj.1.1) &&
    (zj.2 != 5 || zj.1.1 == Tile.Construction.Select.Select.Data.readGuard (!bb.1))

theorem branchAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    branchAll { D with optTable := o } = branchAll D := rfl

/-- The branch check of one slot cell `p` at index `j` of a shape reading `b0`. -/
def branchOK (b0 : Bool) (p : Position 3) (j : ℕ) : Bool :=
  ([false, true].all fun b =>
    !((branchCells b).elem p) || (b0 == b && 5 ≤ j && j ≤ 8)) &&
  (!(5 ≤ j && j ≤ 8) || (branchCells b0).elem p) &&
  (j != 5 || p == Tile.Construction.Select.Select.Data.readGuard (!b0))

theorem zipIdx_all_map {α β : Type} (f : α → β) (g : β × ℕ → Bool) :
    ∀ (l : List α) (n : ℕ),
      ((l.map f).zipIdx n).all g = (l.zipIdx n).all (fun zj => g (f zj.1, zj.2))
  | [], _ => rfl
  | a :: l, n => by
    simp only [List.map_cons, List.zipIdx_cons, List.all_cons, zipIdx_all_map f g l (n + 1)]

/-- `branchAll` reads only the slot cells. -/
theorem branchAll_eq_cells (D : Data) :
    branchAll D = shapes.all fun bb =>
      ((D.slots bb.1 bb.2).map Prod.fst).zipIdx.all fun zj => branchOK bb.1 zj.1 zj.2 := by
  unfold branchAll
  congr 1
  funext bb
  rw [zipIdx_all_map]
  rfl

/-- A point of `ℤ³` as a cell. -/
def ofPt (q : Tile.Geometry.Segments.Pt) : Position 3 := pos q.1 q.2.1 q.2.2

private theorem ofPt_toPt (p : Position 3) : ofPt (Tile.Construction.Passes.Cbp.Level.toPt p) = p :=
  Tile.Construction.Select.SlotGeometry.toPt_inj (by simp only
                                                      [ofPt,
      Tile.Construction.Select.SlotGeometry.toPt_pos, Prod.mk.eta])

/-- **The even slot cells are the cells of the station polyline**
(`Tile.Construction.Select.SlotGeometry.even_points`). -/
private theorem even_cells (b bp : Bool) :
    (Tile.Construction.Select.Select.BF.data.slots b bp).map Prod.fst =
      (Tile.Geometry.Segments.polyline
        (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false b bp)).map ofPt := by
  rw [← Tile.Construction.Select.SlotGeometry.even_points b bp, List.map_map]
  apply List.map_congr_left
  intro x _
  exact (ofPt_toPt x.1).symm

/-- The branch check on the station polylines, which are computed from their corners. -/
private theorem branchAll_corners :
    (shapes.all fun bb =>
      ((Tile.Geometry.Segments.polyline
          (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false bb.1 bb.2)).map
              ofPt).zipIdx.all
        fun zj => branchOK bb.1 zj.1 zj.2) = true := by
  decide +kernel

/-- The branch cells and the read guard, read off the station corners. -/
theorem branchAll_eq (i : Fin 4) : branchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  rw [branchAll_eq_cells]
  simp only [Tile.Construction.Family.Select.evenData_slots i, even_cells]
  exact branchAll_corners

/-- Branch facts, unpacked. -/
theorem branch (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y) :
    (∀ b, y.1 ∈ branchCells b → bb = b ∧ 5 ≤ j ∧ j ≤ 8) ∧
      (5 ≤ j → j ≤ 8 → y.1 ∈ branchCells bb) ∧
      (j = 5 → y.1 = Tile.Construction.Select.Select.Data.readGuard (!bb)) := by
  have h := branchAll_eq i
  generalize Tile.Construction.Family.Select.evenData i = D at h hy
  unfold branchAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (mem_zipIdx hy)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h2
  obtain ⟨⟨hA, hB⟩, hC⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [List.all_eq_true] at hA
    have hAb := hA b (by cases b <;> simp)
    have hel : (branchCells b).elem y.1 = true := by simpa using hb
    rw [hel, Bool.not_true, Bool.false_or] at hAb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAb
    exact ⟨hAb.1.1, hAb.1.2, hAb.2⟩
  · intro h5 h8
    have hr : (decide (5 ≤ j) && decide (j ≤ 8)) = true := by simp [h5, h8]
    rw [hr, Bool.not_true, Bool.false_or] at hB
    simpa using hB
  · intro hj
    subst hj
    simpa using hC

end Tile.Construction.Select.ShapeIdx

#print axioms Tile.Construction.Select.ShapeIdx.idxAll_eq
#print axioms Tile.Construction.Select.ShapeIdx.recv
#print axioms Tile.Construction.Select.ShapeIdx.recv_extra
#print axioms Tile.Construction.Select.ShapeIdx.launch_zm
#print axioms Tile.Construction.Select.ShapeIdx.no_ym37
#print axioms Tile.Construction.Select.ShapeIdx.extra_launch
#print axioms Tile.Construction.Select.ShapeIdx.commit_pos
#print axioms Tile.Construction.Select.ShapeIdx.branchAll_eq
#print axioms Tile.Construction.Select.ShapeIdx.branch
