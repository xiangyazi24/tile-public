/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonTraceCertificate

@[expose] public section


/-!
# Local occupancy views for singleton-trace certificates

`FiniteSingletonTraceCertificate` reflects a generated local row using an
exact finite description of the whole support.  Uniform routes usually know
less and need less: at one step they know only which cells in the finite
neighbourhood of the placed tile are occupied.  This file isolates that
interface.

The inventory statement remains global.  A checked `PortIndex` still accounts
for every physical tile in the system.  Only the assembly-side premise is
restricted to the cells inspected by the local step.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- On `watch`, the executable finite set `occupied` agrees exactly with the
semantic vacancy predicate of an assembly.  No assertion is made outside the
watched cells. -/
def OccupancyView
    (A : RawAssembly d (GluePort Label))
    (occupied watch : Finset (Geometry.Position d)) : Prop :=
  ∀ position, position ∈ watch →
    (Configuration.Vacant A position ↔ position ∉ occupied)

/-- The finite set of cells whose occupancy can affect the new moves created
by one singleton row. -/
def rowNeighborhood (row : SingletonRow d Label) :
    Finset (Geometry.Position d) :=
  (Finset.univ : Finset (Geometry.Direction d)).image fun direction =>
    nbr row.current.1 direction

theorem nbr_mem_rowNeighborhood (row : SingletonRow d Label)
    (direction : Geometry.Direction d) :
    nbr row.current.1 direction ∈ rowNeighborhood row := by
  apply Finset.mem_image.mpr
  exact ⟨direction, Finset.mem_univ _, rfl⟩

namespace OccupancyView

variable {A : RawAssembly d (GluePort Label)}
variable {occupied watch : Finset (Geometry.Position d)}

theorem vacant_of_not_mem
    (h : OccupancyView A occupied watch)
    {position : Geometry.Position d}
    (hwatch : position ∈ watch) (hposition : position ∉ occupied) :
    Configuration.Vacant A position :=
  (h position hwatch).2 hposition

theorem not_vacant_of_mem
    (h : OccupancyView A occupied watch)
    {position : Geometry.Position d}
    (hwatch : position ∈ watch) (hposition : position ∈ occupied) :
    ¬ Configuration.Vacant A position := by
  intro hvacant
  exact (h position hwatch).1 hvacant hposition

end OccupancyView

/-- Exact global support is a strictly stronger special case of every local
occupancy view. -/
theorem ExactSupport.occupancyView
    {S : System d Label} {st : S.State}
    {occupied : Finset (Geometry.Position d)}
    (h : ExactSupport S st occupied)
    (watch : Finset (Geometry.Position d)) :
    OccupancyView st.1 occupied watch := by
  intro position _hwatch
  constructor
  · intro hvacant hposition
    exact (ExactSupport.not_vacant_of_mem h hposition) hvacant
  · intro hposition
    exact ExactSupport.vacant_of_not_mem h hposition

/-- Reflect already-proved local checker facts using only the semantic
occupancy witnesses they actually consume.  Uniform station proofs can use
this form when their invariant records occupied blockers and the advertised
vacant successor directly. -/
theorem localNewMovesSingleton_of_localStep
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (st : S.State) (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label)
    (hlocal : LocalStepOK S index occupied row)
    (hoccupied : ∀ position ∈ occupied,
      ¬ Configuration.Vacant st.1 position)
    (hnextVacant : Configuration.Vacant st.1 row.next.1) :
    LocalNewMovesSingleton S st.1
      row.current.1 row.current.2 row.out row.next.1 row.next.2 := by
  refine
    { nextPosition := hlocal.1
      nextVacant := hnextVacant
      nextIncoming := ?_
      other := ?_ }
  · calc
      incomingTiles S row.current.2 row.out =
          indexedIncoming S index row.current.2 row.out :=
        (indexedIncoming_eq_incomingTiles S index hindex
          row.current.2 row.out).symm
      _ = {row.next.2} := hlocal.2.2.1
  · intro direction hne
    rcases hlocal.2.2.2 direction hne with hocc | hempty
    · exact Or.inl (hoccupied _ hocc)
    · by_cases hvacant :
          Configuration.Vacant st.1 (nbr row.current.1 direction)
      · refine Or.inr ⟨hvacant, ?_⟩
        calc
          incomingTiles S row.current.2 direction =
              indexedIncoming S index row.current.2 direction :=
            (indexedIncoming_eq_incomingTiles S index hindex
              row.current.2 direction).symm
          _ = ∅ := hempty
      · exact Or.inl hvacant

/-- A checked local transition needs assembly occupancy information only for
the six neighbours of the tile being placed.  The complete inventory is still
covered by `hindex`.

This is the uniform counterpart of `localNewMovesSingleton_of_check`: it lets
an arbitrary-length route maintain a constant-size local view instead of an
exact finite model of the whole assembly support. -/
theorem localNewMovesSingleton_of_view
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (st : S.State) (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label)
    (hview : OccupancyView st.1 occupied (rowNeighborhood row))
    (hcheck : localStepCheckB S index occupied row = true) :
    LocalNewMovesSingleton S st.1
      row.current.1 row.current.2 row.out row.next.1 row.next.2 := by
  have hlocal := localStepCheckB_sound S index occupied row hcheck
  have hnextWatch : row.next.1 ∈ rowNeighborhood row := by
    rw [← hlocal.1]
    exact nbr_mem_rowNeighborhood row row.out
  refine
    { nextPosition := hlocal.1
      nextVacant := hview.vacant_of_not_mem hnextWatch hlocal.2.1
      nextIncoming := ?_
      other := ?_ }
  · calc
      incomingTiles S row.current.2 row.out =
          indexedIncoming S index row.current.2 row.out :=
        (indexedIncoming_eq_incomingTiles S index hindex
          row.current.2 row.out).symm
      _ = {row.next.2} := hlocal.2.2.1
  · intro direction hne
    have hwatch : nbr row.current.1 direction ∈
        rowNeighborhood row :=
      nbr_mem_rowNeighborhood row direction
    rcases hlocal.2.2.2 direction hne with hoccupied | hempty
    · exact Or.inl (hview.not_vacant_of_mem hwatch hoccupied)
    · by_cases hoccupied :
          nbr row.current.1 direction ∈ occupied
      · exact Or.inl (hview.not_vacant_of_mem hwatch hoccupied)
      · refine Or.inr ⟨hview.vacant_of_not_mem hwatch hoccupied, ?_⟩
        calc
          incomingTiles S row.current.2 direction =
              indexedIncoming S index row.current.2 direction :=
            (indexedIncoming_eq_incomingTiles S index hindex
              row.current.2 direction).symm
          _ = ∅ := hempty

#print axioms OccupancyView.vacant_of_not_mem
#print axioms OccupancyView.not_vacant_of_mem
#print axioms nbr_mem_rowNeighborhood
#print axioms ExactSupport.occupancyView
#print axioms localNewMovesSingleton_of_localStep
#print axioms localNewMovesSingleton_of_view

end Tile.Checker.FiniteSingletonTrace
