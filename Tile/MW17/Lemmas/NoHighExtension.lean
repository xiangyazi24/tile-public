/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.TypedToList
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F18: no extension of the blocker reaches h (ANSWER-d6 §14.4 A12, §10 (iv) item 11)

A12. Let `S` be a temperature-1 system all of whose seed cells have height `< h`, and `α` an
assembly that conflicts with every `P ∈ PU`.  Then no producible assembly containing `α` has a
tile at height `≥ h`.  Here `h = hHeight m`, `PU = {P | HSuccessful S m P}` and the conflict
is the frozen `ConflictsWith`.

batch1 proves the key step (H3, `Tile.MW17.exists_hsucc_of_high_of_seedBelow`) under the
stronger seed hypothesis `p 1 + 1 < h`.  `exists_hsucc_of_high_of_seedLT` reuses that proof
verbatim and adds the one case the weaker hypothesis `p 1 < h` allows: the first node of the
anchored path is already at height `h`, and the one-node prefix is h-successful.  (A12 also
assumes `α` producible; the proof does not use it, so the hypothesis is omitted.)

Consumers (ANSWER-d6 §16): F19 (low terminal extension), F21, F22.
-/

namespace MW17.NoHighExtension

open Tile Tile.ATAM Tile.ATAM.Paths MW17 MW17.TypedToList

variable {Label : Type*} [DecidableEq Label]

/-- batch1 H3 under the seed hypothesis `p 1 < h` of ANSWER-d6 §1.1 (SeedBelow). -/
theorem exists_hsucc_of_high_of_seedLT (S : System 2 Label) (htemp : S.TemperatureOne)
    {h : ℤ} (hseed : ∀ p ∈ S.seed.support, p 1 < h) {β : S.State} (hβ : S.Producible β)
    {v : Geometry.Position 2} {t : TileType 2 (GluePort Label)} (hv : β.1 v = some t)
    (hhigh : h ≤ v 1) :
    ∃ P : TypedPath 2 S.glue.interactionLaw,
      Tile.MW17.HSucc S h P ∧ ∀ n ∈ P.nodes, β.1 n.1 = some n.2 := by
  have hvseed : v ∉ S.seed.support := fun hm => by
    have := hseed v hm
    omega
  obtain ⟨parent, P, hP, hlast, hβP⟩ := produced_existsAnchoredPath S htemp hβ hv hvseed
  have hpar : parent.1 ∈ S.seed.support := by
    have hocc := hP.parent_occupied
    change S.seed parent.1 = some parent.2 at hocc
    rw [Configuration.mem_support, hocc]
    exact Option.some_ne_none _
  have hhead_le : P.head.1 1 ≤ h := by
    have h1 := PositiveRouteStep.coord_le hP.parent_step 1
    have h2 := hseed _ hpar
    omega
  rcases lt_or_eq_of_le hhead_le with hhead | hhead
  · have hreach : ∃ n ∈ P.nodes, h ≤ n.1 1 := ⟨P.last, P.last_mem, by rw [hlast]; exact hhigh⟩
    obtain ⟨s, hs, -, hsh, hbelow, -⟩ := firstHeight_prefix P 1 h hhead hreach
    refine ⟨P.take (s + 1) (Nat.succ_pos s), ⟨⟨parent, hP.take (s + 1) (Nat.succ_pos s)⟩, ?_, ?_⟩,
      fun n hn => hβP n (P.take_subset _ _ n hn)⟩
    · rw [TypedPath.take_last P (s + 1) (Nat.succ_pos s) (by omega)]
      exact hsh
    · intro n hn
      rw [TypedPath.take_nodes, List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some,
        List.dropLast_concat] at hn
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
      rw [List.getElem_take]
      rw [List.length_take] at hk
      exact hbelow k (by omega)
  · refine ⟨P.take 1 Nat.one_pos, ⟨⟨parent, hP.take 1 Nat.one_pos⟩, ?_, ?_⟩,
      fun n hn => hβP n (P.take_subset _ _ n hn)⟩
    · rw [TypedPath.take_last P 1 Nat.one_pos P.nodes_length_pos, ← hhead,
        TypedPath.head_eq_getElem]
    · intro n hn
      rw [TypedPath.take_nodes, List.take_one, List.head?_eq_getElem?,
        List.getElem?_eq_getElem P.nodes_length_pos, Option.toList_some] at hn
      simp at hn

/-- **F18 (A12).** If every seed cell is below `h = hHeight m` and `α` conflicts with every
h-successful path, then every tile of every producible assembly containing `α` is below `h`. -/
theorem no_high_extension (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hseed : ∀ p ∈ S.seed.support, p 1 < hHeight m) {α : S.State}
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1)
    {β : S.State} (hβ : S.Producible β) (hαβ : Configuration.IsSubconfiguration α.1 β.1)
    {v : Pos} {t : TileType 2 (GluePort Label)} (hv : β.1 v = some t) :
    v 1 < hHeight m := by
  by_contra hhigh
  rw [hHeight_eq] at hseed hhigh
  obtain ⟨P, hP, hβP⟩ :=
    exists_hsucc_of_high_of_seedLT S htemp hseed hβ hv (by omega)
  obtain ⟨n, hn, t', ht', hne⟩ := hblock P.nodes (hSuccessful_of_hSucc hP)
  have h1 := hαβ _ _ ht'
  rw [hβP n hn] at h1
  exact hne (Option.some.inj h1).symm

end MW17.NoHighExtension
