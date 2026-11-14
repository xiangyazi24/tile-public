/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-! # The first-missing rule of M4

`docs/r5-m4-proof.md` §0.3 (lines 64–68): a finite list of prescribed installed
full tiles, each with a threshold-sufficient parent either earlier in the list
or already present exactly in `X`, every listed site of `X` vacant or holding
its exact prescribed tile, and at least one listed tile missing. Then the first
missing tile is attachable at `X`. No position-injectivity is needed: the
compatibility hypothesis is stated per list entry.

This is LEAN-MAP M4.10 (`M4-MAP.md` row M4.10 and work item 4). It is generic
in the system and the temperature; the temperature-one corollary only needs a
positive bond at the parent face. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFirstMissing
open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The parent condition of one script entry `i`: a face `e` whose neighbour
site carries, either earlier in the script or already exactly in `X`, a tile
bonding to the entry's tile with at least the system threshold. -/
def ParentAt (S : System d Label) (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length) : Prop :=
  ∃ (e : Direction d) (neighbor : TileType d (GluePort Label)),
    S.temperature ≤ bondStrength S.glue.interactionLaw (script.get i).2 neighbor e ∧
      ((∃ j : Fin script.length, j.val < i.val ∧
          (script.get j).1 = Position.translate e.step (script.get i).1 ∧
          (script.get j).2 = neighbor) ∨
        X (Position.translate e.step (script.get i).1) = some neighbor)

/-- Each listed site of `X` is vacant or carries exactly its prescribed tile. -/
def Compatible (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) : Prop :=
  ∀ a ∈ script, X a.1 = none ∨ X a.1 = some a.2

/-- **First-missing rule** (M4 §0.3). Under stock membership, per-entry parents
and compatibility, if some listed tile is not present exactly, the first such
entry is vacant in `X` and attachable there. -/
theorem first_missing_canAttach (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

/-- The first-missing move stays inside any region containing every listed site. -/
theorem first_missing_canAttach_in (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (region : Set (Position d)) (inside : ∀ a ∈ script, a.1 ∈ region)
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ (p : Position d) (tile : TileType d (GluePort Label)),
      p ∈ region ∧ S.CanAttach X p tile := by
  obtain ⟨a,ha,-,hcan⟩ := first_missing_canAttach S X script stock parent compatible missing
  exact ⟨a.1,a.2,inside a ha,hcan⟩

/-- At temperature one a positive bond is threshold-sufficient. -/
theorem parentAt_of_positive (S : System d Label) (hone : S.temperature = 1)
    (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length)
    (e : Direction d) (neighbor : TileType d (GluePort Label))
    (hpos : 0 < bondStrength S.glue.interactionLaw (script.get i).2 neighbor e)
    (hsrc : (∃ j : Fin script.length, j.val < i.val ∧
          (script.get j).1 = Position.translate e.step (script.get i).1 ∧
          (script.get j).2 = neighbor) ∨
        X (Position.translate e.step (script.get i).1) = some neighbor) :
    ParentAt S X script i :=
  ⟨e,neighbor,by rw [hone]; exact hpos,hsrc⟩

/-- The first-missing rule needs parents only at entries not already present
exactly: the first missing entry is the only one whose parent is consumed. -/
theorem first_missing_canAttach_of_absent (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length,
      X.1 (script.get i).1 ≠ some (script.get i).2 → ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i hmiss
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

/-- The static parent condition of entry `i`: an earlier script entry at a face
neighbour bonding with at least the threshold. It implies `ParentAt` at every
assembly. -/
def ScriptParent (S : System d Label)
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length) : Prop :=
  ∃ (e : Direction d) (j : Fin script.length), j.val < i.val ∧
    (script.get j).1 = Position.translate e.step (script.get i).1 ∧
    S.temperature ≤ bondStrength S.glue.interactionLaw (script.get i).2 (script.get j).2 e

theorem parentAt_of_scriptParent (S : System d Label) (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length)
    (h : ScriptParent S script i) : ParentAt S X script i := by
  obtain ⟨e,j,hj,hpos,hbond⟩ := h
  exact ⟨e,(script.get j).2,hbond,Or.inl ⟨j,hj,hpos,rfl⟩⟩

#print axioms ParentAt
#print axioms Compatible
#print axioms first_missing_canAttach
#print axioms first_missing_canAttach_in
#print axioms parentAt_of_positive
#print axioms first_missing_canAttach_of_absent
#print axioms ScriptParent
#print axioms parentAt_of_scriptParent

end Tile.Section4.Round3.R5StarFirstMissing
