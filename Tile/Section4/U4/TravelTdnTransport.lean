/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Pass drivers carried to a joint inventory (TRAVEL/TDN families, U4)

A pass driver (`PassDriver.Driver`) proved on a family stock `S` (its own labels)
runs in the joint system `U` of the inventory (joint labels) after renaming its
tiles by the family's lift `f` (`GlueLift.liftTile ι`).  The positional
obligations do not see tiles; the route obligation reads the stock only through
receiver sets, so it transports along `routeOK_transport` whenever the receivers
in `U` of every template tile are the renamed receivers in `S`
(`RouteTransport.incomingTiles_liftTile` from a face seal, or
`U4.Inventory.incomingTiles_eq_fibre` plus a family fibre law).

* `Driver.mapTiles f`: the renamed driver (same states, positions, blockers);
* `routeOK_transport'`: the route certificate for every route whose non-exit tiles
  have preserved receivers (the exit is checked for its position and label only);
* `Obligations.mapTiles`: the obligations of the renamed driver in `U`, against
  the canonical index of `U`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTdnTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver

variable {d : ℕ} {Label Label' : Type*} [DecidableEq Label] [DecidableEq Label']

/-- **Route transport, exit excluded.**  Only the tiles whose faces are read
(all but the last) need preserved receivers. -/
theorem routeOK_transport' (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label') :
    ∀ (route : List (PhysicalMove (d := d) (Label := Label))) (occupied : Finset (Position d)),
      (∀ m ∈ route.dropLast, ∀ e, incomingTiles U (f m.2) e = (incomingTiles S m.2 e).image f) →
      RouteOK S index occupied route →
      RouteOK U (canonicalIndex U.tileSet) occupied (route.map (mapMove f))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, h => by
      obtain ⟨⟨out, hstep⟩, hrest⟩ := h
      refine ⟨⟨out, localStepOK_transport S index hindex U f occupied ⟨current, out, next⟩
        (hinc current (by simp [List.dropLast_cons_cons])) hstep⟩, ?_⟩
      exact routeOK_transport' S index hindex U f (next :: rest) (insert current.1 occupied)
        (fun m hm e => hinc m (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hm) e)
        hrest

/-- **One step, with exceptions.**  Faces in the exception set `X` need no
receiver equality, provided their neighbour is occupied (at a seam, the
downstream launch's `-z` face sees the upstream gate, which a joint stock
presents with more producers than the family stock). -/
theorem localStepOK_transportX (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label')
    (X : PhysicalTile d Label → Direction d → Prop)
    (occupied : Finset (Position d)) (row : SingletonRow d Label)
    (hinc : ∀ e, ¬ X row.current.2 e →
      incomingTiles U (f row.current.2) e = (incomingTiles S row.current.2 e).image f)
    (hX : ∀ e, X row.current.2 e → nbr row.current.1 e ∈ occupied)
    (h : LocalStepOK S index occupied row) :
    LocalStepOK U (canonicalIndex U.tileSet) occupied
      ⟨mapMove f row.current, row.out, mapMove f row.next⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
  have hS := indexedIncoming_eq_incomingTiles S index hindex
  have hout : ¬ X row.current.2 row.out := fun hx => h2 (h1 ▸ hX _ hx)
  refine ⟨h1, h2, ?_, fun e he => ?_⟩
  · change indexedIncoming U _ (f row.current.2) row.out = {f row.next.2}
    rw [hU, hinc _ hout, ← hS, h3, Finset.image_singleton]
  · by_cases hx : X row.current.2 e
    · exact Or.inl (hX e hx)
    · rcases h4 e he with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        change indexedIncoming U _ (f row.current.2) e = ∅
        rw [hU, hinc e hx, ← hS, h, Finset.image_empty]

/-- **Route transport with exceptions** (`localStepOK_transportX` along the
route; the occupied set only grows). -/
theorem routeOK_transportX (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label')
    (X : PhysicalTile d Label → Direction d → Prop) :
    ∀ (route : List (PhysicalMove (d := d) (Label := Label))) (occupied : Finset (Position d)),
      (∀ m ∈ route.dropLast, ∀ e, ¬ X m.2 e →
        incomingTiles U (f m.2) e = (incomingTiles S m.2 e).image f) →
      (∀ m ∈ route.dropLast, ∀ e, X m.2 e → nbr m.1 e ∈ occupied) →
      RouteOK S index occupied route →
      RouteOK U (canonicalIndex U.tileSet) occupied (route.map (mapMove f))
  | [], _, _, _, _ => trivial
  | [_], _, _, _, _ => trivial
  | current :: next :: rest, occupied, hinc, hX, h => by
      obtain ⟨⟨out, hstep⟩, hrest⟩ := h
      have hmem : current ∈ (current :: next :: rest).dropLast := by
        simp [List.dropLast_cons_cons]
      refine ⟨⟨out, localStepOK_transportX S index hindex U f X occupied ⟨current, out, next⟩
        (hinc current hmem) (hX current hmem) hstep⟩, ?_⟩
      have hsub : ∀ m ∈ (next :: rest).dropLast, m ∈ (current :: next :: rest).dropLast :=
        fun m hm => by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hm
      exact routeOK_transportX S index hindex U f X (next :: rest) (insert current.1 occupied)
        (fun m hm e => hinc m (hsub m hm) e)
        (fun m hm e hx => Finset.mem_insert_of_mem (hX m (hsub m hm) e hx)) hrest

/-- The renamed driver: tiles renamed by `f`, everything else unchanged. -/
def _root_.Tile.Section4.Round3.PassDriver.Driver.mapTiles (D : Driver d Label) (f : PhysicalTile d Label → PhysicalTile d Label') :
    Driver d Label' where
  State := D.State
  step := D.step
  shift := D.shift
  template := fun s b => (D.template s b).map (mapMove f)
  first := fun s b => mapMove f (D.first s b)
  exit := fun s b final => mapMove f (D.exit s b final)
  carried := D.carried
  parent := D.parent
  live := D.live

omit [DecidableEq Label] [DecidableEq Label'] in
theorem translateMove_mapMove (f : PhysicalTile d Label → PhysicalTile d Label')
    (v : Position d) (m : PhysicalMove (d := d) (Label := Label)) :
    translateMove v (mapMove f m) = mapMove f (translateMove v m) := rfl

theorem mapTiles_origin (D : Driver d Label) (f : PhysicalTile d Label → PhysicalTile d Label')
    (k : ℕ) : (D.mapTiles f).origin k = D.origin k := by
  funext a
  rw [Driver.origin_apply, Driver.origin_apply]
  rfl

/-- **The obligations of a renamed driver** in the joint system `U`, against the
canonical index of `U`, from the obligations in `S` and the receivers of every
template tile preserved. -/
theorem Obligations.mapTiles {D : Driver d Label} {S : System d Label}
    {index : PortIndex d Label} (O : D.Obligations S index)
    (hindex : index.checkB S.tileSet = true) (U : System d Label')
    (f : PhysicalTile d Label → PhysicalTile d Label')
    (X : PhysicalTile d Label → Direction d → Prop)
    (hinc : ∀ s b, ∀ m ∈ D.template s b, ∀ e, ¬ X m.2 e →
      incomingTiles U (f m.2) e = (incomingTiles S m.2 e).image f)
    (hX : ∀ s b final, ∀ m ∈ D.template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ D.carried s b final ∪ D.parent s b final) :
    (D.mapTiles f).Obligations U (canonicalIndex U.tileSet) where
  head_first s b := by
    show ((D.template s b).map (mapMove f)).head? = some (mapMove f (D.first s b))
    rw [List.head?_map, O.head_first s b]; rfl
  nodup s b final hlive := by
    show (((D.template s b).map (mapMove f) ++ [mapMove f (D.exit s b final)]).map Prod.fst).Nodup
    have h := O.nodup s b final hlive
    have : ((D.template s b).map (mapMove f) ++ [mapMove f (D.exit s b final)]).map Prod.fst =
        (D.template s b ++ [D.exit s b final]).map Prod.fst := by
      simp [mapMove, List.map_map, Function.comp_def]
    rw [this]; exact h
  route s b final hlive := by
    have h := routeOK_transportX S index hindex U f X _ _ (fun m hm e hx => by
      rw [List.dropLast_concat] at hm
      exact hinc s b m hm e hx) (fun m hm e hx => by
      rw [List.dropLast_concat] at hm
      exact hX s b final m hm e hx) (O.route s b final hlive)
    rw [List.map_append] at h
    exact h
  exit_nonfinal s b b' := by
    show mapMove f (D.first (D.step s b) b') = translateMove D.shift (mapMove f (D.exit s b false))
    rw [O.exit_nonfinal s b b']; rfl
  parent_produced s b b' final p hp := by
    obtain ⟨q, hq, rfl⟩ := O.parent_produced s b b' final p hp
    exact ⟨mapMove f q, List.mem_map_of_mem hq, rfl⟩
  separated j hj s b s' b' q hq q' hq' := by
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hq'
    rw [mapTiles_origin]
    exact O.separated j hj s b s' b' q0 hq0 q1 hq1
  exit_separated j hj s b s' b' hlive q hq := by
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    rw [mapTiles_origin]
    exact O.exit_separated j hj s b s' b' hlive q0 hq0

#print axioms routeOK_transport'
#print axioms Obligations.mapTiles
#print axioms routeOK_transportX

end Tile.Section4.U4.TravelTdnTransport
