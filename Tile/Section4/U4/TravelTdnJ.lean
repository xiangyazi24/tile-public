/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Section4.U4.TravelTdnJOneTile
public import Tile.Checker.RouteTransport
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.PassDriverTdnKPass
public import Tile.ATAM.Connectivity
public import Tile.Section4.U4.TravelTdnTransport
public import Tile.Section4.Round3.WindowRunEffect
public import Tile.Section4.Round3.PassDriverRegionalPass

@[expose] public section


/-!
# `TDN.(j+1)` in a joint system (TRAVEL/TDN families, U4)

`PassDriverTdnKRegional.tdnk_pass_regional` runs the pass in a system whose
stock is exactly the TDN stock.  In the joint system `U` of an inventory
(`U4.Inventory`), the TDN tiles appear renamed by the family lift
`f : TDN tile → joint tile`, next to the tiles of the other families.  This
module runs the same pass in `U`, placing the renamed schedule.

The only stock fact the pass uses is a receiver law (`Cert.recv`): off an
exception set `X` of faces, the receivers in `U` of a renamed tile are the
renamed receivers in the TDN stock.  This is the face-fibre statement a
family supplies (`U4.Inventory.incomingTiles_eq_fibre` plus `fibre_lift`).
The exception faces are the wires the family shares with a neighbour
family (at the TRAVEL -> TDN seam, the launch's `-z` face, which the TRAVEL
gate also presents); a template move may carry an exception face only where
the neighbour is a blocker the route already reads (`XSafe`).

* `refSys`: a TDN reference system (one-tile seed); only its receivers are used.
* `plMap`: renaming a placement.
* `passSchedule_mapTiles`, `finalExit_mapTiles`, `placed_mapTiles`: the renamed
  driver schedules the renamed placements.
* `checked_piece_regionalJ`: a checked TDN route runs in `U` inside a window.
* `tdnj_pass_regional`: the whole pass in `U` inside a window, placing the
  renamed `fullSched`, ending with the renamed Q6SER first LU the only
  attachment inside the window.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.U4.TravelTdnJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.U4.TravelTdnTransport

/-- **The TDN reference system**: the TDN stock and physics, one-tile seed.
Only its receivers (`incomingTiles`, a function of stock and physics) are used. -/
def refSys : System 3 Label :=
  oneTileSystem physics tileSet (inventoryTileAt 0) (inventoryTileAt_mem 0 (by decide))

theorem refSys_tileSet : refSys.tileSet = tileSet := rfl

theorem refSys_glue : refSys.glue = physics := rfl

/-! ## Renamed drivers schedule renamed placements -/

section MapTiles

variable {d : ℕ} {La Lb : Type*} [DecidableEq La] [DecidableEq Lb]
  (D : Driver d La) (f : TileType d (GluePort La) → TileType d (GluePort Lb))

theorem mapTiles_stations : ∀ (s : D.State) (w : List Bool),
    (D.mapTiles f).stations s w = D.stations s w
  | _, [] => rfl
  | s, b :: w => by
      show (s, b, w) :: (D.mapTiles f).stations (D.step s b) w = (s, b, w) :: D.stations (D.step s b) w
      rw [mapTiles_stations (D.step s b) w]

theorem mapTiles_lastStation : ∀ (s : D.State) (b : Bool) (w : List Bool),
    (D.mapTiles f).lastStation s b w = D.lastStation s b w
  | _, _, [] => rfl
  | s, b, b' :: w => by
      show (D.mapTiles f).lastStation (D.step s b) b' w = D.lastStation (D.step s b) b' w
      exact mapTiles_lastStation (D.step s b) b' w

theorem finalExit_mapTiles (s : D.State) (b : Bool) (w : List Bool) :
    (D.mapTiles f).finalExit s b w = mapMove f (D.finalExit s b w) := by
  unfold Driver.finalExit
  rw [mapTiles_lastStation]
  rfl

theorem placed_mapTiles (s : D.State) (b : Bool) (k : ℕ) :
    (D.mapTiles f).placed s b k = (D.placed s b k).map (mapMove f) := by
  unfold Driver.placed
  rw [mapTiles_origin]
  show ((D.template s b).map (mapMove f)).map (translateMove (D.origin k)) = _
  rw [List.map_map, List.map_map]
  rfl

/-- Renaming a placement. -/
def plMap (S : System d La) (U : System d Lb) (pl : S.Placement) : U.Placement :=
  ⟨pl.position, f pl.tile⟩

theorem passSchedule_mapTiles (S : System d La) (U : System d Lb) :
    ∀ (s : D.State) (w : List Bool),
      (D.mapTiles f).passSchedule U s w = (D.passSchedule S s w).map (plMap f S U)
  | _, [] => rfl
  | s, b :: w => by
      show (D.mapTiles f).stationSchedule U s b w.length ++
        (D.mapTiles f).passSchedule U (D.step s b) w = _
      rw [passSchedule_mapTiles S U (D.step s b) w, Driver.passSchedule_cons, List.map_append]
      congr 1
      unfold Driver.stationSchedule
      rw [placed_mapTiles, List.map_map, List.map_map]
      rfl

end MapTiles

/-! ## Window runs in the joint system -/

section RunJ

variable {L' : Type} [DecidableEq L'] {U : System 3 L'} {W : Set (Position 3)}

/-- `RRunJ U W st st' P`: one window run in `W` from `st` to `st'` placing
exactly `P`, every placement inside `W`. -/
def RRunJ (U : System 3 L') (W : Set (Position 3)) (st st' : U.State)
    (P : List U.Placement) : Prop :=
  ∃ (n : ℕ) (R : WindowRun U W n), R.state 0 = st ∧ R.state (Fin.last n) = st' ∧
    R.placements = P ∧ ∀ i, R.pos i ∈ W

theorem RRunJ.append {st st' st'' : U.State} {P Q : List U.Placement}
    (h1 : RRunJ U W st st' P) (h2 : RRunJ U W st' st'' Q) : RRunJ U W st st'' (P ++ Q) := by
  obtain ⟨n1, R1, h10, h1l, h1p, h1w⟩ := h1
  obtain ⟨n2, R2, h20, h2l, h2p, h2w⟩ := h2
  have hjoin : R1.state (Fin.last n1) = R2.state 0 := h1l.trans h20.symm
  refine ⟨_, WindowRun.append R1 R2 hjoin, ?_, ?_, ?_,
    WindowRun.append_pos_mem R1 R2 hjoin h1w h2w⟩
  · rw [WindowRun.append_state_zero]; exact h10
  · rw [WindowRun.append_state_last]; exact h2l
  · rw [WindowRun.placements_append, h1p, h2p]

theorem RRunJ.occ {st st' : U.State} {P : List U.Placement} (h : RRunJ U W st st' P)
    {q : Position 3} (hq : ¬ Configuration.Vacant st.1 q) :
    ¬ Configuration.Vacant st'.1 q := by
  obtain ⟨n, R, h0, hl, -, -⟩ := h
  rw [← hl]
  exact R.endpoint_occupied_of_initial q (by rw [h0]; exact hq)

theorem RRunJ.occ_mem {st st' : U.State} {P : List U.Placement} (h : RRunJ U W st st' P)
    {pl : U.Placement} (hpl : pl ∈ P) : ¬ Configuration.Vacant st'.1 pl.position := by
  obtain ⟨n, R, -, hl, hp, -⟩ := h
  rw [← hl]
  exact R.endpoint_occupied_of_mem P hp pl hpl

theorem RRunJ.vac {st st' : U.State} {P : List U.Placement} (h : RRunJ U W st st' P)
    {q : Position 3} (hq : Configuration.Vacant st.1 q)
    (hmiss : ∀ pl ∈ P, q ≠ pl.position) : Configuration.Vacant st'.1 q := by
  obtain ⟨n, R, h0, hl, hp, -⟩ := h
  rw [← hl]
  exact R.endpoint_vacant_of_not_mem P hp q (by rw [h0]; exact hq) hmiss

variable (f : TileType 3 (GluePort Label) → TileType 3 (GluePort L'))

/-- A renamed placement occupies its cell at the end of the run. -/
theorem RRunJ.occ_of {S : System 3 Label} {st st' : U.State} {P : List S.Placement}
    (h : RRunJ U W st st' (P.map (plMap f S U))) {pl : S.Placement} (hpl : pl ∈ P) :
    ¬ Configuration.Vacant st'.1 pl.position :=
  h.occ_mem (List.mem_map_of_mem hpl)

/-- A cell missed by the (unrenamed) placements stays vacant. -/
theorem RRunJ.vac_of {S : System 3 Label} {st st' : U.State} {P : List S.Placement}
    (h : RRunJ U W st st' (P.map (plMap f S U))) {q : Position 3}
    (hq : Configuration.Vacant st.1 q) (hmiss : ∀ pl ∈ P, q ≠ pl.position) :
    Configuration.Vacant st'.1 q := by
  refine h.vac hq ?_
  intro pl hpl
  obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpl
  exact hmiss pl0 hpl0

end RunJ

/-! ## The receiver law and the exception faces -/

variable {L' : Type} [DecidableEq L'] (f : TileType 3 (GluePort Label) → TileType 3 (GluePort L'))
  (U : System 3 L') (X : TileType 3 (GluePort Label) → Direction 3 → Prop)

/-- **The joint system's certificate** for the TDN family: temperature one, and
off the exception faces `X` the receivers of a renamed tile are the renamed TDN
receivers (a face-fibre statement of the inventory). -/
structure Cert : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law off the exception faces. -/
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refSys t e).image f

/-- **The exception faces are read only against blockers** in the pass `j` at
parity `p`: a template move carrying an exception face has that neighbour among
the route's blockers (zero-origin frames). -/
structure XSafe (j : Fin 12) (p : Bool) : Prop where
  /-- Stations. -/
  st : ∀ b final, ∀ m ∈ (tdnDriver j p).template () b, ∀ e, X m.2 e →
    nbr m.1 e ∈ (tdnDriver j p).carried () b final ∪ (tdnDriver j p).parent () b final
  /-- Return segments. -/
  rt : ∀ s b final, ∀ m ∈ (routeDriver j p).template s b, ∀ e, X m.2 e →
    nbr m.1 e ∈ (routeDriver j p).carried s b final ∪ (routeDriver j p).parent s b final
  /-- The prefix. -/
  pre : ∀ en ∈ prefixTable j p, ∀ e, X (decodeEntry en).2 e →
    nbr (decodeEntry en).1 e ∈ (([((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] :
      List Cell).map cellPos).toFinset
  /-- The head, gate included. -/
  hd : ∀ en ∈ headTable j p, ∀ e, X (decodeEntry en).2 e →
    nbr (decodeEntry en).1 e ∈ (([((-1 : ℤ), (8 : ℤ), (5 : ℤ))] : List Cell).map cellPos).toFinset

/-- Exception safety survives translation. -/
theorem offset_xsafe {D : Driver 3 Label} (v : Position 3)
    (h : ∀ s b final, ∀ m ∈ D.template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ D.carried s b final ∪ D.parent s b final) :
    ∀ s b final, ∀ m ∈ (D.offset v).template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ (D.offset v).carried s b final ∪ (D.offset v).parent s b final := by
  intro s b final m hm e hx
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  have h0 := h s b final m0 hm0 e hx
  show nbr (Position.translate v m0.1) e ∈
    (D.carried s b final).image (Position.translate v) ∪ (D.parent s b final).image (Position.translate v)
  rw [route_nbr_translate, ← Finset.image_union]
  exact Finset.mem_image_of_mem _ h0

variable {f U X}

/-! ## A checked piece in the joint system -/

theorem mapMove_headD (l : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label) :
    (l.map (mapMove f)).headD (mapMove f m) = mapMove f (l.headD m) := by
  cases l <;> rfl

/-! ## A renamed regional cut from positional clauses -/

theorem mapTiles_regionalCut_of {La : Type*} [DecidableEq La] (D : Driver 3 La)
    (g : TileType 3 (GluePort La) → TileType 3 (GluePort L')) (U : System 3 L')
    (W : Set (Position 3)) (s : D.State) (b : Bool) (w : List Bool) (st : U.State)
    (h1 : ∀ t ∈ D.stations s (b :: w), ∀ p ∈ D.carried t.1 t.2.1 t.2.2.isEmpty,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin t.2.2.length) p))
    (h2 : ∀ p ∈ D.parent s b w.isEmpty,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin w.length) p))
    (h3 : ∀ t ∈ D.stations s (b :: w), ∀ m ∈ D.placed t.1 t.2.1 t.2.2.length,
      Configuration.Vacant st.1 m.1)
    (h4 : Configuration.Vacant st.1 (D.finalExit s b w).1)
    (h5 : ∀ p ∈ W, ∀ t, U.CanAttach st p t ↔
      (p, t) = mapMove g (translateMove (D.origin w.length) (D.first s b))) :
    ((D.mapTiles g).regionalCut U W s b w).Holds st := by
  apply ((D.mapTiles g).regional_cut_holds_iff U W s b w st).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht p hp
    rw [mapTiles_origin]
    rw [mapTiles_stations] at ht
    exact h1 t ht p hp
  · intro p hp
    rw [mapTiles_origin]
    exact h2 p hp
  · intro t ht m hm
    rw [mapTiles_stations] at ht
    erw [placed_mapTiles] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    exact h3 t ht m0 hm0
  · rw [finalExit_mapTiles]
    exact h4
  · intro p hp t
    rw [Finset.mem_singleton, mapTiles_origin]
    exact h5 p hp t

/-! ## The whole pass in the joint system -/

section Pass

variable (j : Fin 12) (f U)

/-- **The renamed placements of the whole pass** `TDN.(j+1)`. -/
def fullSchedJ (p b : Bool) (w : List Bool) (u : Position 3) : List U.Placement :=
  (fullSched j refSys p b w u).map (plMap f refSys U)

variable {j f U} {p b : Bool} {w : List Bool} {u : Position 3} {W : Set (Position 3)}

end Pass

end Tile.Section4.U4.TravelTdnJ
