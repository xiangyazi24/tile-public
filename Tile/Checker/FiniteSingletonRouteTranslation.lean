/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute

@[expose] public section


/-! Static route certificates are invariant under lattice translations. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def translateMove (v : Position d) (move : PhysicalMove (d := d) (Label := Label)) :
    PhysicalMove (d := d) (Label := Label) := (Position.translate v move.1, move.2)

theorem route_nbr_translate (v p : Position d) (out : Direction d) :
    nbr (Position.translate v p) out = Position.translate v (nbr p out) :=
  Position.translate_commute out.step v p

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

#print axioms LocalStepOK.translate
#print axioms RouteOK.translate
end Tile.Checker.FiniteSingletonTrace
