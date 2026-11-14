/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.RouteExposedReceiverTransport

@[expose] public section


/-!
# Exposed route transport into an existing port index

The target route certificate may use a generated port index that is not the
canonical index of its ambient system stock.  Its queried target fibres are
therefore stated directly as `indexedIncoming` equalities.  A checked source
index identifies source fibres with semantic `incomingTiles`; a separately
checked target index can provide the indexed premise from semantic agreement.
No equality between the two stocks is needed.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : Nat} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Receiver equality at a chronological face whose neighbour is not already
in the occupied cut, expressed in the target's chosen port index. -/
def OpenIndexedReceiverAgreement (S : System d A) (T : System d B)
    (targetIndex : PortIndex d B) (f : PhysicalTile d A → PhysicalTile d B)
    (occupied : Finset (Position d)) (current : PhysicalMove d A) : Prop :=
  ∀ e, nbr current.1 e ∉ occupied →
    indexedIncoming T targetIndex (f current.2) e =
      (incomingTiles S current.2 e).image f

/-- Apply the indexed exposed-face relation at every successive route cut.
The last placement makes no onward receiver query. -/
def RouteOpenIndexedReceiverAgreement (S : System d A) (T : System d B)
    (targetIndex : PortIndex d B) (f : PhysicalTile d A → PhysicalTile d B) :
    Finset (Position d) → List (PhysicalMove d A) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      OpenIndexedReceiverAgreement S T targetIndex f occupied current ∧
      RouteOpenIndexedReceiverAgreement S T targetIndex f
        (insert current.1 occupied) (next :: rest)

/-- One source local step transports into the target's chosen index.  Only the
source index must be checked; the target's queried fibres are the premise. -/
theorem localStepOK_transport_open_index (S : System d A)
    (sourceIndex : PortIndex d A)
    (hsource : sourceIndex.checkB S.tileSet = true)
    (T : System d B) (targetIndex : PortIndex d B)
    (f : PhysicalTile d A → PhysicalTile d B)
    (occupied : Finset (Position d)) (row : SingletonRow d A)
    (hinc : OpenIndexedReceiverAgreement S T targetIndex f occupied row.current)
    (h : LocalStepOK S sourceIndex occupied row) :
    LocalStepOK T targetIndex occupied
      ⟨mapMove f row.current, row.out, mapMove f row.next⟩ := by
  obtain ⟨hgeo,hfresh,hrecv,hother⟩ := h
  have hS := indexedIncoming_eq_incomingTiles S sourceIndex hsource
  refine ⟨hgeo,hfresh,?_,?_⟩
  · change indexedIncoming T targetIndex (f row.current.2) row.out = {f row.next.2}
    rw [hinc row.out (hgeo ▸ hfresh), ← hS, hrecv, Finset.image_singleton]
  · intro e he
    by_cases hb : nbr row.current.1 e ∈ occupied
    · exact Or.inl hb
    · right
      have hempty := (hother e he).resolve_left hb
      change indexedIncoming T targetIndex (f row.current.2) e = ∅
      rw [hinc e hb, ← hS, hempty, Finset.image_empty]

/-- Transport a full route to its actual target index using only the exposed
chronological fibres.  The target index need not be the canonical stock index. -/
theorem routeOK_transport_open_index (S : System d A)
    (sourceIndex : PortIndex d A)
    (hsource : sourceIndex.checkB S.tileSet = true)
    (T : System d B) (targetIndex : PortIndex d B)
    (f : PhysicalTile d A → PhysicalTile d B) :
    ∀ (route : List (PhysicalMove d A)) (occupied : Finset (Position d)),
      RouteOpenIndexedReceiverAgreement S T targetIndex f occupied route →
      RouteOK S sourceIndex occupied route →
      RouteOK T targetIndex occupied (route.map (mapMove f))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, hroute => by
      obtain ⟨⟨out,hstep⟩,hrest⟩ := hroute
      exact ⟨⟨out,localStepOK_transport_open_index S sourceIndex hsource T
        targetIndex f occupied ⟨current,out,next⟩ hinc.1 hstep⟩,
        routeOK_transport_open_index S sourceIndex hsource T targetIndex f
          (next :: rest) (insert current.1 occupied) hinc.2 hrest⟩

/-- When the target index is checked against its actual stock, semantic
exposed-receiver agreement supplies the indexed version. -/
theorem routeOpenIndexed_of_checked (S : System d A) (T : System d B)
    (targetIndex : PortIndex d B)
    (htarget : targetIndex.checkB T.tileSet = true)
    (f : PhysicalTile d A → PhysicalTile d B) :
    ∀ (route : List (PhysicalMove d A)) (occupied : Finset (Position d)),
      RouteOpenReceiverAgreement S T f occupied route →
      RouteOpenIndexedReceiverAgreement S T targetIndex f occupied route
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | current :: next :: rest, occupied, h => by
      refine ⟨?_, routeOpenIndexed_of_checked S T targetIndex htarget f
        (next :: rest) (insert current.1 occupied) h.2⟩
      intro e hfree
      rw [indexedIncoming_eq_incomingTiles T targetIndex htarget]
      exact h.1 e hfree

#print axioms localStepOK_transport_open_index
#print axioms routeOK_transport_open_index
#print axioms routeOpenIndexed_of_checked

end Tile.Checker.FiniteSingletonTrace
