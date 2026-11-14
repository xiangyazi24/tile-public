/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.RouteTransport

@[expose] public section


/-! Receiver transport only at geometrically exposed faces. Extra receivers
on an occupied input face do not change a route certificate. This interface
retains the actual source and target stocks and never equates those stocks. -/
set_option autoImplicit false
namespace Tile.Checker.FiniteSingletonTrace
open Tile.ATAM Tile.Geometry
variable {d : Nat} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The queried receiver fibre agrees only when its neighboring cell is
outside the certified occupied cut. The source and target inventories may differ. -/
def OpenReceiverAgreement (S : System d A) (T : System d B)
    (f : PhysicalTile d A → PhysicalTile d B)
    (occupied : Finset (Position d)) (current : PhysicalMove d A) : Prop :=
  ∀ e, nbr current.1 e ∉ occupied →
    incomingTiles T (f current.2) e = (incomingTiles S current.2 e).image f

/-- The outgoing neighbor is certified vacant, so its singleton fibre is
transported. Other faces either have a certified blocker or use the same agreement. -/
theorem localStepOK_transport_open (S : System d A) (index : PortIndex d A)
    (hindex : index.checkB S.tileSet = true) (T : System d B)
    (f : PhysicalTile d A → PhysicalTile d B)
    (occupied : Finset (Position d)) (row : SingletonRow d A)
    (hinc : OpenReceiverAgreement S T f occupied row.current)
    (h : LocalStepOK S index occupied row) :
    LocalStepOK T (canonicalIndex T.tileSet) occupied
      ⟨mapMove f row.current,row.out,mapMove f row.next⟩ := by
  obtain ⟨hgeo,hfresh,hrecv,hother⟩ := h
  have hT := indexedIncoming_eq_incomingTiles T _ (canonicalIndex_checkB T.tileSet)
  have hS := indexedIncoming_eq_incomingTiles S index hindex
  refine ⟨hgeo,hfresh,?_,?_⟩
  · change indexedIncoming T _ (f row.current.2) row.out = {f row.next.2}
    rw [hT,hinc row.out (hgeo ▸ hfresh),←hS,hrecv,Finset.image_singleton]
  · intro e he
    by_cases hb : nbr row.current.1 e ∈ occupied
    · exact Or.inl hb
    · right
      have hempty := (hother e he).resolve_left hb
      change indexedIncoming T _ (f row.current.2) e = ∅
      rw [hT,hinc e hb,←hS,hempty,Finset.image_empty]

/-- The exact face-query family of a chronological route. Each subsequent
cut inserts the current position; the final move makes no onward query here. -/
def RouteOpenReceiverAgreement (S : System d A) (T : System d B)
    (f : PhysicalTile d A → PhysicalTile d B) :
    Finset (Position d) → List (PhysicalMove d A) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      OpenReceiverAgreement S T f occupied current ∧
      RouteOpenReceiverAgreement S T f (insert current.1 occupied) (next :: rest)

/-- Transport a complete route using precisely its exposed chronological
face queries, without an all-face or whole-stock equality premise. -/
theorem routeOK_transport_open (S : System d A) (index : PortIndex d A)
    (hindex : index.checkB S.tileSet = true) (T : System d B)
    (f : PhysicalTile d A → PhysicalTile d B) :
    ∀ (route : List (PhysicalMove d A)) (occupied : Finset (Position d)),
      RouteOpenReceiverAgreement S T f occupied route → RouteOK S index occupied route →
      RouteOK T (canonicalIndex T.tileSet) occupied (route.map (mapMove f))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, h => by
      obtain ⟨⟨out,hstep⟩,hrest⟩ := h
      exact ⟨⟨out,localStepOK_transport_open S index hindex T f occupied
        ⟨current,out,next⟩ hinc.1 hstep⟩,
        routeOK_transport_open S index hindex T f (next :: rest)
          (insert current.1 occupied) hinc.2 hrest⟩

#print axioms localStepOK_transport_open
#print axioms routeOK_transport_open
end Tile.Checker.FiniteSingletonTrace
