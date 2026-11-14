/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Successful
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F8: typed paths to frozen list paths; conflict predicates (ANSWER-d6 §10, bridge A)

batch1 states its blocker hypothesis on typed paths,
`∀ P : TypedPath 2 S.glue.interactionLaw, Tile.MW17.HSucc S (height (scaleInt m)) P →
TypedWord.Conflict α.1 P.nodes`; the frozen side has
`∀ P : List (PTile Label), MW17.HSuccessful S m P → MW17.ConflictsWith P α.1`.
Bridge A needs only the direction typed → list:

* (A1) `hSuccessful_of_hSucc`: `HSucc S (height (scaleInt m)) P → HSuccessful S m P.nodes`
  (positive steps = `Interacts`, distinct positions, nonempty, seed-vacant, first node bonded
  to a seed tile, inventory, height-last; `hHeight m = height (scaleInt m)`).
* (A2) `conflict_of_conflictsWith`: `ConflictsWith P α → TypedWord.Conflict α P`.
* `typedBlocker_of_listBlocker`: with A1, A2 a frozen-list blocker is a typed blocker.

Consumers (ANSWER-d6 §16): F18 (no extension of the blocker reaches h), F19, F21.
-/

namespace MW17.TypedToList

open Tile Tile.ATAM Tile.ATAM.Paths MW17 MW17.GrowsProduced

variable {Label : Type*} [DecidableEq Label]

theorem hHeight_eq (m : ℕ+) : hHeight m = Tile.MW17.height (Blocks.scaleInt m) := rfl

omit [DecidableEq Label] in
theorem tl_zero_eq_head (l : List (PTile Label)) (h : l ≠ []) : tl l 0 = l.head h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- The node list of a typed path is a frozen list path. -/
theorem isPath_nodes {S : System 2 Label} (P : TypedPath 2 S.glue.interactionLaw) :
    IsPath S P.nodes := by
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [tl_eq_getElem _ (by omega), tl_eq_getElem _ hi]
    exact List.isChain_iff_getElem.mp P.chain i hi
  · have hinj := List.nodup_iff_injective_get.mp P.nodup
    unfold ps at hij
    rw [tl_eq_getElem _ hi, tl_eq_getElem _ hj] at hij
    have h := @hinj ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
      (by simpa [List.get_eq_getElem, List.getElem_map] using hij)
    exact congrArg Fin.val h

/-- **(A1).** A batch1 h-successful typed path at `h = height (scaleInt m)` is a frozen
h-successful list path. -/
theorem hSuccessful_of_hSucc {S : System 2 Label} {m : ℕ+}
    {P : TypedPath 2 S.glue.interactionLaw}
    (hP : Tile.MW17.HSucc S (Tile.MW17.height (Blocks.scaleInt m)) P) :
    HSuccessful S m P.nodes := by
  obtain ⟨⟨parent, hanch⟩, hlast, hbelow⟩ := hP
  refine ⟨⟨isPath_nodes P, P.ne_nil, fun a ha => hanch.vacant a ha,
    ⟨parent.1, parent.2, hanch.parent_occupied, ?_⟩, hanch.inventory⟩, ?_⟩
  · rw [tl_zero_eq_head _ P.ne_nil]
    exact hanch.parent_step
  · intro i hi
    unfold ps
    rw [tl_eq_getElem _ hi, hHeight_eq]
    constructor
    · intro hih
      by_contra hne
      have hi' : i < P.nodes.dropLast.length := by rw [List.length_dropLast]; omega
      have hlt := hbelow _ (List.getElem_mem hi')
      rw [List.getElem_dropLast] at hlt
      omega
    · intro hlen
      have hl : P.nodes[i] = P.last := by
        unfold TypedPath.last
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [hl]
      exact hlast

omit [DecidableEq Label] in
/-- **(A2).** The frozen conflict predicate is the batch1 one. -/
theorem conflict_of_conflictsWith {P : List (PTile Label)} {α : RawAssembly 2 (GluePort Label)}
    (h : ConflictsWith P α) : TypedWord.Conflict α P := h

/-- A frozen-list blocker is a batch1 typed blocker. -/
theorem typedBlocker_of_listBlocker {S : System 2 Label} {m : ℕ+} {α : S.State}
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∀ P : TypedPath 2 S.glue.interactionLaw,
      Tile.MW17.HSucc S (Tile.MW17.height (Blocks.scaleInt m)) P →
        TypedWord.Conflict α.1 P.nodes :=
  fun _ hP => conflict_of_conflictsWith (hblock _ (hSuccessful_of_hSucc hP))

end MW17.TypedToList
