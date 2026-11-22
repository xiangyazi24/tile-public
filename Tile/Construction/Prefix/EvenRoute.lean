/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenStation
import Tile.Construction.Family.OwnedSpellInj

/-!
# Even Q6SER station route: segments and the per-occurrence certificate interface

The even bit station `Tile.Construction.Prefix.EvenStation.stationPiece s b` is a String-level
source list (the 644-cell BACKWRITE detour is String-only). This module fixes the
vocabulary of its route certificate so that independent workers can prove one
segment each:

* `route s b`, `cell s b k` (the `k`-th occurrence, `blank` past the end);
* the nine segments `seg s b X` (`reader`, `store`, `double`, `ret`, `lo`, `marker`,
  `detour`, `guide`, `fork`), `route_eq`, and the indexing law `cell_seg`:
  `cell s b (segStart s b X + i) = (seg s b X)[i]`;
* `outDir s b k` (the direction from occurrence `k` to occurrence `k + 1`), `inDir`
  (`zm` at the LU, else the opposite of the previous output);
* the three obligations per occurrence: `Adjacent` (geometry), `OutFibre` (receiver
  uniqueness over the WHOLE even station stock `Tile.Construction.Prefix.EvenStation.family`),
  `Support` (every nonblank face is the input, the output, or the other EN branch);
* stock tooling: `mem_family_iff`, `cell_mem`, `spellTile_face`, `evenSpell_injective`,
  `spell_face_iff`, `detour_face`.

No stock, state or table is enumerated; `decide` is used only on literal strings.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.EvenStation

/-! ## The route and its cells -/

/-- The even station route of state `s` and read bit `b`. -/
abbrev route (s : State) (b : Bool) : List (PhysicalMove 3 String) :=
    Tile.Construction.Prefix.EvenStation.stationPiece s b

/-- The blank move returned past the end of a route. -/
def blank : PhysicalMove 3 String := (pos 0 0 0, fun _ => none)

/-- Occurrence `k` of the route (`blank` past the end). -/
def cell (s : State) (b : Bool) (k : ℕ) : PhysicalMove 3 String := (route s b).getD k blank

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-! ## Segments -/

/-- Spelling a typed source list. -/
def spellMoves (l : List (Position 3 × PhysicalTile 3 Label)) : List (PhysicalMove 3 String) :=
  l.map fun (q, t) => (q, spellTile t)

theorem spellMoves_nil : spellMoves [] = [] := rfl

theorem spellMoves_length (l : List (Position 3 × PhysicalTile 3 Label)) :
    (spellMoves l).length = l.length := List.length_map ..

/-- The nine source segments of an even station, in route order. -/
inductive Seg where
  | reader | store | double | ret | lo | marker | detour | guide | fork
  deriving DecidableEq

def readerRoles : List Tile.Construction.Prefix.PrefixStructuralReader.Role :=
  [.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow]

/-- The spelled segment `X` of station `(s, b)`. -/
def seg (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => spellMoves (readerRoles.map fun r => (readerPos b r, reader s b r))
  | .store => spellMoves ((shiftedStorePiece false s b).map
      (fun (q, t) => (q, nativeStoreTile false s b q t)))
  | .double => spellMoves (if hasTail s then doublePiece s b else [])
  | .ret => spellMoves ((shiftedReturnPiece false s b).map
      (fun (q, t) => (q, nativeReturnTile false s b q t)))
  | .lo => spellMoves ((shiftedLoTail false s b).map
      (fun (q, t) => (q, nativeLoTile false s b q t)))
  | .marker => spellMoves (if hasTail s then markerPiece false (step s b).2 else [])
  | .detour => if isTrigger s b then detourPiece else []
  | .guide => spellMoves (patchedGuidePiece false s b)
  | .fork => spellMoves [(pos 31 1 0, forkTile false s b)]

/-- The route is the concatenation of its nine segments. -/
theorem route_eq (s : State) (b : Bool) :
    route s b = seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork := by
  show Tile.Construction.Prefix.EvenStation.stationPiece s b = _
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,
      Tile.Construction.Prefix.EvenStation.native, seg, readerRoles, spellMoves, List.map_append,
    List.append_assoc]
  try rfl

/-- The segments before `X`. -/
def before (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => []
  | .store => seg s b .reader
  | .double => seg s b .reader ++ seg s b .store
  | .ret => seg s b .reader ++ seg s b .store ++ seg s b .double
  | .lo => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret
  | .marker => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++ seg s b .lo
  | .detour => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker
  | .guide => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour
  | .fork => seg s b .reader ++ seg s b .store ++ seg s b .double ++ seg s b .ret ++
      seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide

/-- The segments after `X`. -/
def after (s : State) (b : Bool) : Seg → List (PhysicalMove 3 String)
  | .reader => seg s b .store ++ seg s b .double ++ seg s b .ret ++ seg s b .lo ++
      seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .store => seg s b .double ++ seg s b .ret ++ seg s b .lo ++ seg s b .marker ++
      seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .double => seg s b .ret ++ seg s b .lo ++ seg s b .marker ++ seg s b .detour ++
      seg s b .guide ++ seg s b .fork
  | .ret => seg s b .lo ++ seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .lo => seg s b .marker ++ seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .marker => seg s b .detour ++ seg s b .guide ++ seg s b .fork
  | .detour => seg s b .guide ++ seg s b .fork
  | .guide => seg s b .fork
  | .fork => []

theorem route_split (s : State) (b : Bool) (X : Seg) :
    route s b = before s b X ++ seg s b X ++ after s b X := by
  rw [route_eq]
  cases X <;> simp only [before, after, List.append_assoc, List.nil_append, List.append_nil]

/-- The index of the first occurrence of segment `X`. -/
def segStart (s : State) (b : Bool) (X : Seg) : ℕ := (before s b X).length

theorem segStart_le (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    segStart s b X + i < (route s b).length := by
  rw [route_split s b X]
  simp only [List.length_append, segStart]
  omega

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

/-! ## Directions -/

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

/-- The direction from occurrence `k` to occurrence `k + 1` (`xm` when not adjacent). -/
noncomputable def outDir (s : State) (b : Bool) (k : ℕ) : Direction 3 :=
  if h : ∃ d, nbr (cell s b k).1 d = (cell s b (k + 1)).1 then Classical.choose h else xm

theorem outDir_eq {s : State} {b : Bool} {k : ℕ} {d : Direction 3}
    (h : nbr (cell s b k).1 d = (cell s b (k + 1)).1) : outDir s b k = d := by
  unfold outDir
  rw [dif_pos ⟨d, h⟩]
  exact nbr_dir_inj ((Classical.choose_spec (⟨d, h⟩ : ∃ d, nbr (cell s b k).1 d =
    (cell s b (k + 1)).1)).trans h.symm)

/-- The designated input of occurrence `k`: `zm` at the LU, else the face opposite
the previous occurrence's output. -/
noncomputable def inDir (s : State) (b : Bool) : ℕ → Direction 3
  | 0 => zm
  | k + 1 => (outDir s b k).opposite

/-- The EN branch face not taken at read bit `b`. -/
def enOther (b : Bool) : Direction 3 := if b then ym else yp

/-! ## The three obligations per occurrence -/

/-- Occurrence `k + 1` is the `outDir` neighbour of occurrence `k`. -/
def Adjacent (s : State) (b : Bool) (k : ℕ) : Prop :=
  nbr (cell s b k).1 (outDir s b k) = (cell s b (k + 1)).1

/-- **Receiver uniqueness over the whole even station stock**: the output face of
occurrence `k` is nonblank, and a tile of `Tile.Construction.Prefix.EvenStation.family` carries that
label on the opposite face exactly when it is occurrence `k + 1`. -/
def OutFibre (s : State) (b : Bool) (k : ℕ) : Prop :=
  (cell s b k).2 (outDir s b k) ≠ none ∧
    ∀ x ∈ family.stock,
      (x (outDir s b k).opposite = (cell s b k).2 (outDir s b k) ↔ x = (cell s b (k + 1)).2)

/-- **Face support**: every nonblank face of occurrence `k` is its input, its output, or
(only at EN, `k = 4`) the other read bit's branch. -/
def Support (s : State) (b : Bool) (k : ℕ) : Prop :=
  ∀ d, (cell s b k).2 d ≠ none → d = inDir s b k ∨ d = outDir s b k ∨ (k = 4 ∧ d = enOther b)

/-- The three obligations of a non-terminal occurrence. -/
def StepOK (s : State) (b : Bool) (k : ℕ) : Prop := Adjacent s b k ∧ OutFibre s b k ∧ Support s b k

/-! ## Stock tooling -/

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

theorem spellTile_face (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = (t d).map evenSpell := rfl

/-- `evenSpell` is `labelSpell` except at the two even-private detour ports. -/
theorem evenSpell_cases (l : Label) :
    evenSpell l = labelSpell l ∨ (l = .backwriteIn ∧ evenSpell l = backwriteIn) ∨
      (l = .backwriteResume ∧ evenSpell l = backwriteResume) := by
  cases l <;> simp [evenSpell]

/-- Character lists of the two even-private detour ports. -/
def backwriteInC : List Char := chars% "c43-r1-Q6SER[backwrite,e,in]"
def backwriteResumeC : List Char := chars% "c43-r1-Q6SER[backwrite,e,resume]"

theorem backwriteIn_ofList : backwriteIn = String.ofList backwriteInC := rfl
theorem backwriteResume_ofList : backwriteResume = String.ofList backwriteResumeC := rfl

private theorem chars_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) : Tile.Construction.Family.OwnedSpellInjChars.labelChars
        l = cs := by
  have h2 := congrArg String.toList h
  rwa [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at h2

private theorem idx_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l =
        Tile.Construction.Family.OwnedSpellInj.labelKey cs := by
  rw [← Tile.Construction.Family.OwnedSpellInj.labelKey_eq, chars_of_spell_eq l cs h]

/-- No typed station label spells the even-private BACKWRITE entry. -/
theorem labelSpell_ne_backwriteIn (l : Label) : labelSpell l ≠ backwriteIn := by
  intro h
  rw [backwriteIn_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

/-- No typed station label spells the even-private BACKWRITE resume. -/
theorem labelSpell_ne_backwriteResume (l : Label) : labelSpell l ≠ backwriteResume := by
  intro h
  rw [backwriteResume_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

theorem backwriteIn_ne_resume : backwriteIn ≠ backwriteResume := by
  intro h
  rw [backwriteIn_ofList, backwriteResume_ofList] at h
  have h2 := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at h2
  exact absurd h2 (by decide)

/-- **The even spelling of typed station labels is injective.** -/
theorem evenSpell_injective : Function.Injective evenSpell := by
  intro l l' h
  rcases evenSpell_cases l with hl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    rcases evenSpell_cases l' with hl' | ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
  · exact Tile.Construction.Family.OwnedSpellInj.labelSpell_injective (hl.symm.trans (h.trans hl'))
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteIn l)
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteResume l)
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteIn l')
  · rfl
  · exact absurd (hl.symm.trans (h.trans hl')) backwriteIn_ne_resume
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteResume l')
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) backwriteIn_ne_resume
  · rfl

/-- A spelled typed tile carries the even spelling of `l` on `d` exactly when the typed
tile carries `l` there. -/
theorem spell_face_iff (t : PhysicalTile 3 Label) (d : Direction 3) (l : Label) :
    spellTile t d = some (evenSpell l) ↔ t d = some l := by
  rw [spellTile_face]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    rw [hl', evenSpell_injective he]
  · intro h
    rw [h]
    rfl

theorem spellTile_blank (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = none ↔ t d = none := by
  rw [spellTile_face]
  simp

/-- Every face label of a detour tile is the entry port, the resume port, or an edge. -/
theorem detour_face (i : Fin detour.length) (d : Direction 3) (L : String)
    (h : detourTile i d = some L) :
    L = backwriteIn ∨ L = backwriteResume ∨ ∃ j, L = backwriteEdge j := by
  unfold detourTile at h
  split_ifs at h <;> cases h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

end Tile.Construction.Prefix.EvenRoute

#check Tile.Construction.Prefix.EvenRoute.cell_seg
#check Tile.Construction.Prefix.EvenRoute.StepOK
#print axioms Tile.Construction.Prefix.EvenRoute.route_eq
#print axioms Tile.Construction.Prefix.EvenRoute.cell_seg
#print axioms Tile.Construction.Prefix.EvenRoute.outDir_eq
#print axioms Tile.Construction.Prefix.EvenRoute.mem_family_iff
#print axioms Tile.Construction.Prefix.EvenRoute.evenSpell_injective
#print axioms Tile.Construction.Prefix.EvenRoute.spell_face_iff
#print axioms Tile.Construction.Prefix.EvenRoute.detour_face
