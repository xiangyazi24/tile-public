/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ProbeTailRouteProbeChain

@[expose] public section


/-! # The typed PROBE station is a chain of shared labels

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7, positive parents of the intake). The typed
PROBE station `Tile.Construction.Prefix.ProbeStation.stationPiece p s b` in its normal form
(`Tile.Construction.FrameZero.ProbeTailRouteProbeChain.station_eq`)

`reader ++ start ++ run ++ storeBridge :: term ++ retA ++ returnBridge :: retB ++ lo ++ guide ++
[fork]`

has every move adjacent to its predecessor through the predecessor's output face, with the
same label on the two facing faces (`FLink`). The geometry is the existing closed checks of
`Tile.Construction.Prefix.ProbeTailRouteProbeGeom` (return path, bridges, guide); the labels are
read off the normal forms. No shared label is the terminal reset key (`NonTerm`), so the
terminal-fork repair never touches a station bond. -/
set_option autoImplicit false
namespace Tile.Construction.Probe.StationChain
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)
open Tile.Construction.Prefix.ProbeTailRouteProbeGeom
open Tile.Construction.Probe.TailRouteProbeDecoder
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition
  transition rawTile readerPiece readerPos)
open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile
  bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)
open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)
open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing
  thisPoint)
open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece)

abbrev TMove := Position 3 × PhysicalTile 3 Label

/-- A shared label other than the terminal reset key. -/
def NonTerm (l : Label) : Prop := ∀ q, l ≠ .resetStart q .terminalKey

theorem nt_north (n : NorthPort) : NonTerm (.north n) := fun _ h => by cases h
theorem nt_guide (p : Parity) (q : State) (g : GuidePort) : NonTerm (.guide p q g) :=
  fun _ h => by cases h

/-- `c` is adjacent to `a` through the face `o` of `a`, with one label on the two
facing faces. -/
def FLink (a c : TMove) : Prop :=
  ∃ o : Direction 3, nbr a.1 o = c.1 ∧
    ∃ l : Label, a.2 o = some l ∧ c.2 o.opposite = some l ∧ NonTerm l

theorem fl {a c : TMove} (o : Direction 3) (l : Label) (h1 : nbr a.1 o = c.1)
    (h2 : a.2 o = some l) (h3 : c.2 o.opposite = some l) (h4 : NonTerm l) : FLink a c :=
  ⟨o, h1, l, h2, h3, h4⟩

theorem chain_join {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} (x y : α)
    (h₁ : List.IsChain R l₁) (h₂ : List.IsChain R l₂)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hxy : R x y) :
    List.IsChain R (l₁ ++ l₂) := by
  refine List.isChain_append.mpr ⟨h₁, h₂, fun a ha b hb => ?_⟩
  rw [hx, Option.mem_def, Option.some.injEq] at ha
  rw [hy, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  exact hxy

theorem range_chain {α : Type} {R : α → α → Prop} (n : ℕ) (f : ℕ → α)
    (h : ∀ i, i + 1 < n → R (f i) (f (i + 1))) : List.IsChain R ((List.range n).map f) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact h i hi

theorem last_range_map {α : Type} (n : ℕ) (hn : 0 < n) (f : ℕ → α) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  rw [List.getLast?_map, List.getLast?_range]
  simp [show n ≠ 0 by omega]

theorem head_range_map {α : Type} (n : ℕ) (hn : 0 < n) (f : ℕ → α) :
    ((List.range n).map f).head? = some (f 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map]
  rfl

theorem opp_xp : (xp : Direction 3).opposite = xm := rfl
theorem opp_xm : (xm : Direction 3).opposite = xp := rfl
theorem opp_yp : (yp : Direction 3).opposite = ym := rfl
theorem opp_ym : (ym : Direction 3).opposite = yp := rfl
theorem opp_zp : (zp : Direction 3).opposite = zm := rfl
theorem opp_zm : (zm : Direction 3).opposite = zp := rfl

theorem tile2_in (d₁ d₂ : Direction 3) (g₁ g₂ : Label) : tile2 d₁ g₁ d₂ g₂ d₁ = some g₁ := by
  simp [tile2]

theorem tile2_out' (d₁ d₂ : Direction 3) (g₁ g₂ : Label) (h : d₂ ≠ d₁) :
    tile2 d₁ g₁ d₂ g₂ d₂ = some g₂ := by
  simp [tile2, h]

section Station
variable (p : Parity) (s : State) (b : Bool)

/-! ## 1. The reader -/

theorem reader_chain : List.IsChain FLink (readerPiece p s b) := by
  simp only [readerPiece, List.map_cons, List.map_nil]
  refine List.isChain_cons_cons.mpr ⟨fl xp (.north (.ln p s 0)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xp (.north (.ln p s 1)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl zm (.north (.bi p s)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xp (.north (.cp p s)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl (if b then yp else ym) (.north (.branch p s b)) ?_ ?_ ?_
      (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xm (.north (.q p s b)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl (if b then yp else ym) (.north (.d p s b)) ?_ ?_ ?_
      (nt_north _),
    List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩
  all_goals cases b
  all_goals first
    | (simp only [readerPos, Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY,
         Bool.false_eq_true, ↓reduceIte]
       first
        | (rw [nbr_xp]; norm_num) | (rw [nbr_xm]; norm_num) | (rw [nbr_yp]; norm_num)
        | (rw [nbr_ym]; norm_num) | (rw [nbr_zp]; norm_num) | (rw [nbr_zm]; norm_num))
    | (simp [rawTile, xp, xm, yp, ym, zp, zm, Direction.opposite, AxisSign.opposite])

end Station

#print axioms Tile.Construction.Probe.StationChain.reader_chain

end Tile.Construction.Probe.StationChain
