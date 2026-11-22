/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.LabelHead
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Labels.SelExhaustion
public import Tile.Construction.Seed.ForeignLabelCensusHard

@[expose] public section


/-!
# LIFT_1, LFT.2/3 copy and TRAVEL outgoing pieces carry only foreign labels

Every tile of the outgoing source pieces `lift1`, `copy`, `travelStation` and `travelRoute`
(`Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves`) carries only foreign labels
(`Tile.Construction.Labels.LabelHead.FgTile`): each face label begins with a literal stem that
separates from the BF namespace (the walks of `Tile.Construction.Labels.SelExhaustion`, sections
`FLCLft`/`FLCTrv`) and from the SEED bonds (the parallel walks of
`Tile.Construction.Seed.ForeignLabelCensusHard`).  No stock is enumerated: the proofs walk the
actual source constructors (`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass`,
`Tile.Construction.Passes.Lift.CopyFamily.shearedPass`,
`Tile.Construction.Travel.TrvStation.stationPiece`, `Tile.Construction.Travel.J.trvRoute`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TravelForeign

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Labels.LabelHead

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
    (h1 : AllP Tile.Construction.Labels.BFNamespaceCensus.Stem xs)
        (h2 : AllP Tile.Construction.Seed.RootedNative.Stem xs) :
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

theorem stationRun_allP (P : String → Prop) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (hst : ∀ s b, AllP P (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b)) :
    ∀ (bits : List Bool) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i : Nat),
      AllP P (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p s i bits).1
  | [], _, _ => by intro x hx; simp [Tile.Construction.Passes.Lift.Lft1Shear.stationRun] at hx
  | b :: bs, s, i => by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.stationRun]
      refine allP_append ?_ (stationRun_allP P p hst bs _ _)
      intro x hx
      unfold Tile.Construction.Passes.Lift.Lft1Shear.stationAt at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hst s b y hy

theorem lift1_bf (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) : AllP Tile.Construction.Labels.BFNamespaceCensus.Stem
        (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits) := by
  have hord : Tile.Construction.Labels.BFNamespaceCensus.FLCLft.AllIn
      Tile.Construction.Labels.BFNamespaceCensus.FLCLft.LStem
      (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p k bits) := by
    unfold Tile.Construction.Passes.Lift.Lft1Shear.orderedPass
    refine allP_append ?_ (Tile.Construction.Labels.BFNamespaceCensus.FLCLft.allIn_routePieceN p k
        _)
    exact stationRun_allP _ p
        (fun s b => Tile.Construction.Labels.BFNamespaceCensus.FLCLft.allIn_stationPiece p s b)
      bits _ 0
  have hsh := Tile.Construction.Labels.BFNamespaceCensus.FLCLft.allIn_shearMoves
    Tile.Construction.Labels.BFNamespaceCensus.FLCLft.shearLabel_lstem _ hord
  intro x hx e l hl
  exact (hsh x hx e l hl).stem

theorem lift1_seed (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) : AllP Tile.Construction.Seed.RootedNative.Stem
        (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits) := by
  have hord : Tile.Construction.Seed.RootedNative.FLCLft.AllIn
      Tile.Construction.Seed.RootedNative.FLCLft.LStem
      (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p k bits) := by
    unfold Tile.Construction.Passes.Lift.Lft1Shear.orderedPass
    refine allP_append ?_ (Tile.Construction.Seed.RootedNative.FLCLft.allIn_routePieceN p k _)
    exact stationRun_allP _ p
        (fun s b => Tile.Construction.Seed.RootedNative.FLCLft.allIn_stationPiece p s b)
      bits _ 0
  have hsh := Tile.Construction.Seed.RootedNative.FLCLft.allIn_shearMoves
    Tile.Construction.Seed.RootedNative.FLCLft.shearLabel_lstem _ hord
  intro x hx e l hl
  exact (hsh x hx e l hl).stem

/-- **LIFT_1 passes are foreign.** -/
theorem lift1_fg (j : Fin 4) (word : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key) :
    FgMoves ((SourcePiece.lift1 word p key live).moves j) :=
  fgMoves_plain j _ (fgMoves_of _ (lift1_bf p key word.bits) (lift1_seed p key word.bits))

/-! ## LFT.2/3 copy -/

theorem copy_bf (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllP Tile.Construction.Labels.BFNamespaceCensus.Stem
        (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode bits) :=
  Tile.Construction.Labels.BFNamespaceCensus.FLCLft.allIn_shearMoves
    (fun g k => (Tile.Construction.Labels.BFNamespaceCensus.FLCLft.shearLabel_lstem g k).stem) _
    (Tile.Construction.Labels.BFNamespaceCensus.FLCLft.allIn_copyOrderedPass p pass mode bits)

theorem copy_seed (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllP Tile.Construction.Seed.RootedNative.Stem
        (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode bits) :=
  Tile.Construction.Seed.RootedNative.FLCLft.allIn_shearMoves
    (fun g k => (Tile.Construction.Seed.RootedNative.FLCLft.shearLabel_lstem g k).stem) _
    (Tile.Construction.Seed.RootedNative.FLCLft.allIn_copyOrderedPass p pass mode bits)

/-- **LFT.2/3 copy passes are foreign.** -/
theorem copy_fg (j : Fin 4) (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) :
    FgMoves ((SourcePiece.copy word p pass mode).moves j) :=
  fgMoves_plain j _ (fgMoves_of _ (copy_bf p pass mode word.bits) (copy_seed p pass mode word.bits))

/-! ## TRAVEL stations -/

/-- **TRAVEL stations are foreign.** -/
theorem travelStation_fg (j : Fin 4) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length) :
    FgMoves ((SourcePiece.travelStation word p mode c).moves j) := by
  apply fgMoves_plain
  apply fgMoves_of
  · intro x hx
    unfold shiftMoves at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_stationPiece_stem p _ _ y hy
  · intro x hx
    unfold shiftMoves at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Tile.Construction.Seed.RootedNative.FLCTrv.trv_stationPiece_stem p _ _ y hy

/-! ## TRAVEL keyed return routes -/

theorem spellRL_fg (p : Tile.Construction.Travel.TrvSpelling.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (a : Tile.Construction.Travel.J.RL) :
    Fg (Tile.Construction.Travel.J.spellRL p k a) := by
  cases a with
  | rst => exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_resetStart_stem
              p k) (Tile.Construction.Seed.RootedNative.FLCTrv.trv_resetStart_stem p k)
  | tailE i =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_tailEdge_stem p k i)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_tailEdge_stem p k i)
  | tailF => exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_tailFork_stem
              p k) (Tile.Construction.Seed.RootedNative.FLCTrv.trv_tailFork_stem p k)
  | lowerS f =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_lowerStart_stem p k
          f) (Tile.Construction.Seed.RootedNative.FLCTrv.trv_lowerStart_stem p k f)
  | lowerE f i =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_lowerEdge_stem p k f
          i) (Tile.Construction.Seed.RootedNative.FLCTrv.trv_lowerEdge_stem p k f i)
  | westI => exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_westIn_stem p
              k) (Tile.Construction.Seed.RootedNative.FLCTrv.trv_westIn_stem p k)
  | westE i =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_westEdge_stem p k i)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_westEdge_stem p k i)
  | westA =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_westArrive_stem p k)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_westArrive_stem p k)
  | upperS =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_upperStart_stem p k)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_upperStart_stem p k)
  | headE i =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_headEdge_stem p k i)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_headEdge_stem p k i)
  | launch =>
      exact Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.trv_nextLaunch_stem p k)
          (Tile.Construction.Seed.RootedNative.FLCTrv.trv_nextLaunch_stem p k)

/-- **TRAVEL keyed return routes are foreign**, for every station count. -/
theorem travelRoute_fg (j : Fin 4) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) word.bits) = some (.live key)) :
    FgMoves ((SourcePiece.travelRoute word p mode key live).moves j) := by
  apply fgMoves_plain
  intro x hx e l hl
  unfold Tile.Construction.Travel.J.trvRoute at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  simp only [Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Lift.Lift1J.relabel] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact spellRL_fg p key a

#print axioms lift1_fg
#print axioms copy_fg
#print axioms travelStation_fg
#print axioms travelRoute_fg

end Tile.Construction.Passes.Lift.TravelForeign
