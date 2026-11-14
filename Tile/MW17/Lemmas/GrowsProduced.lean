/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Definitions.Def_Tile_ATAM_Transitivity_r3
import Tile.ATAM.Paths.Anchored
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F7: a path that grows from a state is attached tile by tile (ANSWER-d6 §1.1, §1.5)

ANSWER-d6 §1.1: "Q grows from the seed" is `GrowsFrom S seedState Q`, and "such a Q can be
attached to the seed tile by tile in list order".  §10 item 7 asks for exactly this adapter:
`GrowsFrom S S.seedState Q` implies a produced state containing `Q`.  At temperature one
we prove it over an arbitrary legal start state `α` (the form used by the replay of §1.5):
the result `β` is finitely produced from `α`, carries every tile of `Q`, and agrees with `α`
off the cells of `Q`.

Route: a frozen list path (`MW17.IsPath`) is a batch1 typed path (`toTypedPath`); the
`GrowsFrom` data are batch1 anchoring (`anchored_of_growsFrom`); batch1 PATH2
(`Tile.ATAM.Paths.anchored_placementRun`) does the attachment.

Consumers (formalization map, ANSWER-d6 §16): F9 (finiteness of PU), F10, F12, F13
(OUTSIDE outputs contradict the zone F6 once turned into a produced state).
-/

namespace MW17.GrowsProduced

open Tile Tile.ATAM Tile.ATAM.Paths MW17

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_eq_getElem (P : List (PTile Label)) {i : ℕ} (hi : i < P.length) :
    tl P i = P[i] := by
  unfold tl
  exact List.getD_eq_getElem P default hi

/-- Positions of a frozen list path are pairwise distinct. -/
theorem nodup_positions {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    (TypedWord.positions P).Nodup := by
  unfold TypedWord.positions
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  rw [List.length_map] at hi hj
  have h' : ps P i = ps P j := by
    simp only [List.get_eq_getElem, List.getElem_map] at h
    unfold ps
    rw [tl_eq_getElem P hi, tl_eq_getElem P hj]
    exact h
  exact Fin.ext (hP.2 i j hi hj h')

/-- Consecutive tiles of a frozen list path are positive route steps. -/
theorem isChain {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    P.IsChain (PositiveRouteStep S.glue.interactionLaw) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have h := hP.1 i hi
  rw [tl_eq_getElem P (by omega), tl_eq_getElem P hi] at h
  exact h

/-- A nonempty frozen list path as a batch1 typed path with the same node list. -/
def toTypedPath (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : TypedPath 2 S.glue.interactionLaw where
  nodes := P
  ne_nil := hne
  simple := ⟨nodup_positions hP, isChain hP⟩

@[simp]
theorem toTypedPath_nodes (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : (toTypedPath S P hP hne).nodes = P := rfl

theorem toTypedPath_head (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : (toTypedPath S P hP hne).head = tl P 0 := by
  cases P with
  | nil => exact absurd rfl hne
  | cons a l => rfl

/-- The `GrowsFrom` data are anchoring at `α` through the bonded tile of `α`. -/
theorem anchored_of_growsFrom {S : System 2 Label} {α : S.State} {P : List (PTile Label)}
    (hP : GrowsFrom S α P) :
    ∃ parent, Anchored S α parent (toTypedPath S P hP.1 hP.2.1) := by
  obtain ⟨q, t, hqt, hint⟩ := hP.2.2.2.1
  refine ⟨(q, t), ⟨hqt, ?_, hP.2.2.2.2, fun n hn => hP.2.2.1 n hn⟩⟩
  rw [toTypedPath_head]
  exact hint

/-- **F7.** At temperature one, a path growing from a legal state `α` is attached to `α`
tile by tile: the result is finitely produced from `α`, holds every tile of the path, and
agrees with `α` off the cells of the path. -/
theorem growsFrom_finiteProduces (S : System 2 Label) (htemp : S.TemperatureOne)
    {α : S.State} {P : List (PTile Label)} (hP : GrowsFrom S α P) :
    ∃ β : S.State, S.FiniteProduces α β ∧ (∀ a ∈ P, β.1 a.1 = some a.2) ∧
      ∀ p, p ∉ P.map Prod.fst → β.1 p = α.1 p := by
  obtain ⟨parent, h⟩ := anchored_of_growsFrom hP
  obtain ⟨β, -, hfin, hplaced, hoff⟩ := anchored_placementRun S htemp h
  exact ⟨β, hfin, hplaced, hoff⟩

/-- **F7, producible form.** Growing a path from a producible state gives a producible state
holding the path and unchanged off it. -/
theorem growsFrom_producible (S : System 2 Label) (htemp : S.TemperatureOne)
    {α : S.State} (hα : S.Producible α) {P : List (PTile Label)} (hP : GrowsFrom S α P) :
    ∃ β : S.State, S.Producible β ∧ (∀ a ∈ P, β.1 a.1 = some a.2) ∧
      ∀ p, p ∉ P.map Prod.fst → β.1 p = α.1 p := by
  obtain ⟨β, hfin, hplaced, hoff⟩ := growsFrom_finiteProduces S htemp hP
  exact ⟨β, System.Produces.trans S hα (hfin.toProduces S), hplaced, hoff⟩

/-- **F7, seed form** (ANSWER-d6 §10 item 7): a path growing from the seed lies in a
producible state. -/
theorem growsFrom_seed_producible (S : System 2 Label) (htemp : S.TemperatureOne)
    {P : List (PTile Label)} (hP : GrowsFrom S S.seedState P) :
    ∃ β : S.State, S.Producible β ∧ ∀ a ∈ P, β.1 a.1 = some a.2 := by
  obtain ⟨β, hfin, hplaced, -⟩ := growsFrom_finiteProduces S htemp hP
  exact ⟨β, hfin.toProduces S, hplaced⟩

end MW17.GrowsProduced
