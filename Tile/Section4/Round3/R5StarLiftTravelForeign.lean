/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarLabelHead
public import Tile.Section4.Round3.R5StarOutgoingSource
public import Tile.Section4.Round3.R5SelExhaustion
public import Tile.Section4.Round3.R5ForeignLabelCensusHard

@[expose] public section


/-!
# LIFT_1, LFT.2/3 copy and TRAVEL outgoing pieces carry only foreign labels

Every tile of the outgoing source pieces `lift1`, `copy`, `travelStation` and `travelRoute`
(`R5StarOutgoingSource.SourcePiece.moves`) carries only foreign labels
(`R5StarLabelHead.FgTile`): each face label begins with a literal stem that separates from
the BF namespace (the walks of `R5SelExhaustion`, sections `FLCLft`/`FLCTrv`) and from the
SEED bonds (the parallel walks of `R5ForeignLabelCensusHard`).  No stock is enumerated: the
proofs walk the actual source constructors (`LiftLft1R5Shear.shearedPass`,
`LiftCopyR5Family.shearedPass`, `TravelTrvR5Station.stationPiece`, `R5TravelJ.trvRoute`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLiftTravelForeign

open Tile.ATAM Tile.Geometry Tile.Section4.U4
open Tile.Section4.Round3.R5StarOutgoingSource
open Tile.Section4.Round3.R5StarLabelHead

/-- Every placed tile of a list carries only labels satisfying `P`. -/
def AllP (P : String → Prop) (xs : List (Position 3 × TileType 3 (GluePort String))) : Prop :=
  ∀ x ∈ xs, ∀ e l, x.2 e = some l → P l

theorem allP_append {P : String → Prop} {xs ys : List (Position 3 × TileType 3 (GluePort String))}
    (hx : AllP P xs) (hy : AllP P ys) : AllP P (xs ++ ys) := by
  intro x hm
  rcases List.mem_append.mp hm with h | h
  · exact hx x h
  · exact hy x h

/-- Two separate stem walks combine to foreign labels. -/
theorem fgMoves_of (xs : List (Position 3 × TileType 3 (GluePort String)))
    (h1 : AllP R5BFNamespaceCensus.Stem xs) (h2 : AllP R5SeedRootedNative.Stem xs) :
    ∀ x ∈ xs, FgTile x.2 :=
  fun x hx e l hl => Fg.of_stems (h1 x hx e l hl) (h2 x hx e l hl)

/-- The outer F frame keeps foreign labels on every moved tile. -/
theorem fgMoves_plain (j : Fin 4) (xs : List (Position 3 × TileType 3 (GluePort String)))
    (h : ∀ x ∈ xs, FgTile x.2) :
    FgMoves (xs.map fun m => (m.1, plainTile j m.2)) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  dsimp only
  rw [plainTile_eq]
  exact (h x hx).frame j

/-! ## LIFT_1 -/

theorem stationRun_allP (P : String → Prop) (p : DelayStructuralControl.Parity)
    (hst : ∀ s b, AllP P (LiftLft1R5Station.stationPiece p s b)) :
    ∀ (bits : List Bool) (s : LiftLft1R5Control.State) (i : Nat),
      AllP P (LiftLft1R5Shear.stationRun p s i bits).1
  | [], _, _ => by intro x hx; simp [LiftLft1R5Shear.stationRun] at hx
  | b :: bs, s, i => by
      simp only [LiftLft1R5Shear.stationRun]
      refine allP_append ?_ (stationRun_allP P p hst bs _ _)
      intro x hx
      unfold LiftLft1R5Shear.stationAt at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hst s b y hy

theorem lift1_bf (p : DelayStructuralControl.Parity) (k : LiftLft1R5Route.RouteKey)
    (bits : List Bool) : AllP R5BFNamespaceCensus.Stem (LiftLft1R5Shear.shearedPass p k bits) := by
  have hord : R5BFNamespaceCensus.FLCLft.AllIn R5BFNamespaceCensus.FLCLft.LStem
      (LiftLft1R5Shear.orderedPass p k bits) := by
    unfold LiftLft1R5Shear.orderedPass
    refine allP_append ?_ (R5BFNamespaceCensus.FLCLft.allIn_routePieceN p k _)
    exact stationRun_allP _ p (fun s b => R5BFNamespaceCensus.FLCLft.allIn_stationPiece p s b)
      bits _ 0
  have hsh := R5BFNamespaceCensus.FLCLft.allIn_shearMoves
    R5BFNamespaceCensus.FLCLft.shearLabel_lstem _ hord
  intro x hx e l hl
  exact (hsh x hx e l hl).stem

theorem lift1_seed (p : DelayStructuralControl.Parity) (k : LiftLft1R5Route.RouteKey)
    (bits : List Bool) : AllP R5SeedRootedNative.Stem (LiftLft1R5Shear.shearedPass p k bits) := by
  have hord : R5SeedRootedNative.FLCLft.AllIn R5SeedRootedNative.FLCLft.LStem
      (LiftLft1R5Shear.orderedPass p k bits) := by
    unfold LiftLft1R5Shear.orderedPass
    refine allP_append ?_ (R5SeedRootedNative.FLCLft.allIn_routePieceN p k _)
    exact stationRun_allP _ p (fun s b => R5SeedRootedNative.FLCLft.allIn_stationPiece p s b)
      bits _ 0
  have hsh := R5SeedRootedNative.FLCLft.allIn_shearMoves
    R5SeedRootedNative.FLCLft.shearLabel_lstem _ hord
  intro x hx e l hl
  exact (hsh x hx e l hl).stem

/-- **LIFT_1 passes are foreign.** -/
theorem lift1_fg (j : Fin 4) (word : WordVersion) (p : DelayStructuralControl.Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey (Engine.finalState .lift1 word.bits) = some key) :
    FgMoves ((SourcePiece.lift1 word p key live).moves j) :=
  fgMoves_plain j _ (fgMoves_of _ (lift1_bf p key word.bits) (lift1_seed p key word.bits))

/-! ## LFT.2/3 copy -/

theorem copy_bf (p : DelayStructuralControl.Parity) (pass : LiftCopyR5Family.Pass)
    (mode : LiftCopyR5Family.Mode) (bits : List Bool) :
    AllP R5BFNamespaceCensus.Stem (LiftCopyR5Family.shearedPass p pass mode bits) :=
  R5BFNamespaceCensus.FLCLft.allIn_shearMoves
    (fun g k => (R5BFNamespaceCensus.FLCLft.shearLabel_lstem g k).stem) _
    (R5BFNamespaceCensus.FLCLft.allIn_copyOrderedPass p pass mode bits)

theorem copy_seed (p : DelayStructuralControl.Parity) (pass : LiftCopyR5Family.Pass)
    (mode : LiftCopyR5Family.Mode) (bits : List Bool) :
    AllP R5SeedRootedNative.Stem (LiftCopyR5Family.shearedPass p pass mode bits) :=
  R5SeedRootedNative.FLCLft.allIn_shearMoves
    (fun g k => (R5SeedRootedNative.FLCLft.shearLabel_lstem g k).stem) _
    (R5SeedRootedNative.FLCLft.allIn_copyOrderedPass p pass mode bits)

/-- **LFT.2/3 copy passes are foreign.** -/
theorem copy_fg (j : Fin 4) (word : WordVersion) (p : DelayStructuralControl.Parity)
    (pass : Fin 2) (mode : Bool) :
    FgMoves ((SourcePiece.copy word p pass mode).moves j) :=
  fgMoves_plain j _ (fgMoves_of _ (copy_bf p pass mode word.bits) (copy_seed p pass mode word.bits))

/-! ## TRAVEL stations -/

/-- **TRAVEL stations are foreign.** -/
theorem travelStation_fg (j : Fin 4) (word : WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (c : Fin word.bits.length) :
    FgMoves ((SourcePiece.travelStation word p mode c).moves j) := by
  apply fgMoves_plain
  apply fgMoves_of
  · intro x hx
    unfold shiftMoves at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact R5BFNamespaceCensus.FLCTrv.trv_stationPiece_stem p _ _ y hy
  · intro x hx
    unfold shiftMoves at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact R5SeedRootedNative.FLCTrv.trv_stationPiece_stem p _ _ y hy

/-! ## TRAVEL keyed return routes -/

theorem spellRL_fg (p : TravelTrvR5Spelling.Parity) (k : TravelTrvR5Key.Key) (a : R5TravelJ.RL) :
    Fg (R5TravelJ.spellRL p k a) := by
  cases a with
  | rst => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_resetStart_stem p k) (R5SeedRootedNative.FLCTrv.trv_resetStart_stem p k)
  | tailE i => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_tailEdge_stem p k i) (R5SeedRootedNative.FLCTrv.trv_tailEdge_stem p k i)
  | tailF => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_tailFork_stem p k) (R5SeedRootedNative.FLCTrv.trv_tailFork_stem p k)
  | lowerS f => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_lowerStart_stem p k f) (R5SeedRootedNative.FLCTrv.trv_lowerStart_stem p k f)
  | lowerE f i => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_lowerEdge_stem p k f i) (R5SeedRootedNative.FLCTrv.trv_lowerEdge_stem p k f i)
  | westI => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_westIn_stem p k) (R5SeedRootedNative.FLCTrv.trv_westIn_stem p k)
  | westE i => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_westEdge_stem p k i) (R5SeedRootedNative.FLCTrv.trv_westEdge_stem p k i)
  | westA => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_westArrive_stem p k) (R5SeedRootedNative.FLCTrv.trv_westArrive_stem p k)
  | upperS => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_upperStart_stem p k) (R5SeedRootedNative.FLCTrv.trv_upperStart_stem p k)
  | headE i => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_headEdge_stem p k i) (R5SeedRootedNative.FLCTrv.trv_headEdge_stem p k i)
  | launch => exact Fg.of_stems (R5BFNamespaceCensus.FLCTrv.trv_nextLaunch_stem p k) (R5SeedRootedNative.FLCTrv.trv_nextLaunch_stem p k)

/-- **TRAVEL keyed return routes are foreign**, for every station count. -/
theorem travelRoute_fg (j : Fin 4) (word : WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live key)) :
    FgMoves ((SourcePiece.travelRoute word p mode key live).moves j) := by
  apply fgMoves_plain
  intro x hx e l hl
  unfold R5TravelJ.trvRoute at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  simp only [R5Lift1J.relabelMove, R5Lift1J.relabel] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact spellRL_fg p key a

#print axioms lift1_fg
#print axioms copy_fg
#print axioms travelStation_fg
#print axioms travelRoute_fg

end Tile.Section4.Round3.R5StarLiftTravelForeign
