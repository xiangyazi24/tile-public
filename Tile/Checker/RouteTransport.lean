/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.ATAM.GlueLift

@[expose] public section


/-!
# Carrying a route certificate to a larger stock

A pass proved on its own stock `S` is certified by `RouteOK S index occ route`
(`FiniteSingletonRoute`): at every step the exposed faces of the current tile
receive exactly the next tile, or face an occupied blocker, or receive nothing.
The certificate reads the stock only through the port index, and a checked
port index answers exactly the semantic receiver sets `incomingTiles`
(`indexedIncoming_eq_incomingTiles`).

So the certificate survives any change of stock and alphabet that leaves the
receiver sets of the route tiles unchanged, up to the renaming of tiles.  This
file proves that, generically:

* `canonicalIndex T`: the port index read off a stock; its inventory check
  holds by construction (`canonicalIndex_checkB`), for any stock, with no
  enumeration;
* `routeOK_transport`: a route certificate on `S` becomes one on `U` (with the
  canonical index of `U`) for the route with every tile renamed by `f`, when
  the receivers in `U` of every face of every route tile are the renamed
  receivers in `S`;
* `incomingTiles_liftTile`: that receiver equality for a stock `U` containing
  the renamed stock of `S` (renaming `GlueLift.liftTile ι`, `ι` injective and
  strength preserving), when the extra tiles of `U` do not bond to the face in
  question (a face seal).

The use is the union of two family stocks whose alphabets share the interface
glues of a handoff: a face seal fails only at the handoff faces, and the route
tiles of the downstream pass do not carry them.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## The canonical port index -/

/-- **The canonical port index of a stock**: keys and fibres read off the face
graph `expectedPortEntries T`. -/
def canonicalIndex (T : Finset (PhysicalTile d Label)) : PortIndex d Label where
  keys := (expectedPortEntries T).image Prod.fst
  fiber k := ((expectedPortEntries T).filter fun e => e.1 = k).image Prod.snd

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

/-! ## Transport of a route certificate -/

variable {Label' : Type*} [DecidableEq Label']

/-- Rename the tile of a move. -/
def mapMove (f : PhysicalTile d Label → PhysicalTile d Label')
    (m : PhysicalMove (d := d) (Label := Label)) : PhysicalMove (d := d) (Label := Label') :=
  (m.1, f m.2)

/-- **One step.**  A locally checked step of `S` is a locally checked step of
`U` for the renamed tiles, when the receivers in `U` of the current tile's
faces are the renamed receivers in `S`. -/
theorem localStepOK_transport (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label')
    (occupied : Finset (Position d)) (row : SingletonRow d Label)
    (hinc : ∀ e, incomingTiles U (f row.current.2) e = (incomingTiles S row.current.2 e).image f)
    (h : LocalStepOK S index occupied row) :
    LocalStepOK U (canonicalIndex U.tileSet) occupied
      ⟨mapMove f row.current, row.out, mapMove f row.next⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
  have hS := indexedIncoming_eq_incomingTiles S index hindex
  refine ⟨h1, h2, ?_, fun e he => ?_⟩
  · change indexedIncoming U _ (f row.current.2) row.out = {f row.next.2}
    rw [hU, hinc, ← hS, h3, Finset.image_singleton]
  · rcases h4 e he with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change indexedIncoming U _ (f row.current.2) e = ∅
      rw [hU, hinc, ← hS, h, Finset.image_empty]

/-- **Route transport.**  A route certificate of `S` becomes a route
certificate of `U`, with the canonical index of `U`, for the route with every
tile renamed, provided the receiver sets of all route tiles are preserved. -/
theorem routeOK_transport (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label') :
    ∀ (route : List (PhysicalMove (d := d) (Label := Label))) (occupied : Finset (Position d)),
      (∀ m ∈ route, ∀ e, incomingTiles U (f m.2) e = (incomingTiles S m.2 e).image f) →
      RouteOK S index occupied route →
      RouteOK U (canonicalIndex U.tileSet) occupied (route.map (mapMove f))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, h => by
      obtain ⟨⟨out, hstep⟩, hrest⟩ := h
      refine ⟨⟨out, localStepOK_transport S index hindex U f occupied ⟨current, out, next⟩
        (hinc current (by simp)) hstep⟩, ?_⟩
      exact routeOK_transport S index hindex U f (next :: rest) (insert current.1 occupied)
        (fun m hm => hinc m (List.mem_cons_of_mem _ hm)) hrest

/-! ## Receivers in a stock extending a renamed stock -/

/-- **Receivers of a renamed face.**  Let `U` contain the stock of `S` renamed
by an injective, strength preserving `ι`, plus extra tiles `X`.  If no extra
tile outside the renamed stock bonds to the face `e` of `a`, the receivers in
`U` of that face are exactly the renamed receivers in `S`. -/
theorem incomingTiles_liftTile (S : System d Label) (U : System d Label')
    (ι : Label → Label') (hι : Function.Injective ι)
    (hstrength : ∀ g, U.glue.strength (ι g) = S.glue.strength g)
    (X : Finset (PhysicalTile d Label'))
    (hU : U.tileSet = S.tileSet.image (GlueLift.liftTile ι) ∪ X)
    (a : PhysicalTile d Label) (e : Direction d)
    (hseal : ∀ u ∈ X, u ∉ S.tileSet.image (GlueLift.liftTile ι) →
      U.glue.interactionLaw.strength (u e.opposite) (GlueLift.liftTile ι a e) = 0) :
    incomingTiles U (GlueLift.liftTile ι a) e =
      (incomingTiles S a e).image (GlueLift.liftTile ι) := by
  have hbond : ∀ t : PhysicalTile d Label,
      U.glue.interactionLaw.strength (GlueLift.liftTile ι t e.opposite)
          (GlueLift.liftTile ι a e) =
        S.glue.interactionLaw.strength (t e.opposite) (a e) := fun t =>
    GlueLift.bond_map S.glue U.glue ι hι hstrength _ _
  ext u
  simp only [mem_incomingTiles, Finset.mem_image, hU, Finset.mem_union]
  constructor
  · rintro ⟨hu | hu, hpos⟩
    · obtain ⟨t, ht, rfl⟩ := hu
      exact ⟨t, ⟨ht, by rwa [hbond] at hpos⟩, rfl⟩
    · by_cases hin : u ∈ S.tileSet.image (GlueLift.liftTile ι)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hin
        exact ⟨t, ⟨ht, by rwa [hbond] at hpos⟩, rfl⟩
      · rw [hseal u hu hin] at hpos
        exact absurd hpos (lt_irrefl 0)
  · rintro ⟨t, ⟨ht, hpos⟩, rfl⟩
    exact ⟨Or.inl ⟨t, ht, rfl⟩, by rwa [hbond]⟩

end Tile.Checker.FiniteSingletonTrace

#print axioms Tile.Checker.FiniteSingletonTrace.canonicalIndex_checkB
#print axioms Tile.Checker.FiniteSingletonTrace.routeOK_transport
#print axioms Tile.Checker.FiniteSingletonTrace.incomingTiles_liftTile
