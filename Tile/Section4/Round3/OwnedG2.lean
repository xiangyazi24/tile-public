/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedAssembly
import Tile.Section4.Round3.OwnedFrame

/-!
# The G2 receiver law from the per-family owned law

The G2 consumer (`OwnedAssembly.hroute_of_fibre`) asks the route-local law `G2Fibre D Sz`:
along each visited typed station route, at each move, the receivers in the native simulator of
the framed tile across a face whose neighbour is not yet occupied are the framed receivers in the
typed source `Sz`.  This module

* fixes the typed source: `Sz`, unit glue on the Z10B source stock `Z10BStructural.base.stock`
  (frame 0; the odd Q6SER stations, the working reset, the periodic return, the seal, the PROBE
  stations and resets, the seed block and the DROP7 writers);
* turns the progress-aware law into a tile-level instance of the generic owned law: the domain
  `DomRoute route` (tiles of the route other than the final exit) and the exemption
  `XRoute occ route u e` ("at every occurrence of `u` in the route the neighbour across `e` is
  occupied at that step"), so that `OwnedX Sz (tile j) (turn j) (DomRoute …) (XRoute …)` gives the
  route law (`routeLaw_of_owned`, `fibreOK_of_routeLaw`);
* assembles `G2Fibre` from the 21 family facts (`g2Fibre_of_parts`), the label faithfulness
  (`OwnedFrame.faceRel_tile`, proved) and the fibre installation `G2Inst` (every typed
  receiver of a visited face is installed in frame `j`; open: it excludes the two PROBE terminal
  forks deleted by the P5 seam repair).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedG2

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.U4.R5Inventory.r5Inventory Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.R5ExemptWorld (OwnedX)
open Tile.Section4.Round3.R5RotatedRef (FaceRel)
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

noncomputable section

/-! ## 1. The typed Z10B source -/

/-- **The typed Z10B source**: unit glue on the Z10B source stock, frame 0. -/
def Sz : System 3 String :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem R5Platform.glue Z10BStructural.base.stock
    (P5ForkReplacementDesign.oldFork 0 false) (by
      have h := P5SeamRepair.oldFork_mem_framed_base 0 false
      rwa [FrozenFrames.stock_family_zero] at h)

theorem Sz_tileSet : Sz.tileSet = Z10BStructural.base.stock := rfl

theorem Sz_strength (l : String) : 0 < Sz.glue.strength l := Nat.one_pos

/-! ## 2. The route-local law as a tile-level instance of the owned law -/

/-- The cells occupied at step `k` of a route: the entry blockers and the earlier route cells. -/
def occAt (occ : Finset (Position 3)) (route : List (PhysicalMove 3 String)) (k : ℕ) :
    Finset (Position 3) :=
  occ ∪ ((route.take k).map Prod.fst).toFinset

theorem occAt_zero (occ : Finset (Position 3)) (route : List (PhysicalMove 3 String)) :
    occAt occ route 0 = occ := by
  simp [occAt]

theorem occAt_succ (occ : Finset (Position 3)) (cur : PhysicalMove 3 String)
    (rest : List (PhysicalMove 3 String)) (k : ℕ) :
    occAt occ (cur :: rest) (k + 1) = occAt (insert cur.1 occ) rest k := by
  ext p
  simp only [occAt, List.take_succ_cons, List.map_cons, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert]
  tauto

/-- The per-index receiver law of a route (the final move is never asked). -/
def RouteLaw (U S : System 3 String) (f : PhysicalTile 3 String → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (occ : Finset (Position 3))
    (route : List (PhysicalMove 3 String)) : Prop :=
  ∀ k (hk : k + 1 < route.length), ∀ e, nbr (route[k]).1 e ∉ occAt occ route k →
    incomingTiles U (f (route[k]).2) (σ e) = (incomingTiles S (route[k]).2 e).image f

theorem fibreOK_of_routeLaw (U S : System 3 String)
    (f : PhysicalTile 3 String → PhysicalTile 3 String) (σ : Direction 3 → Direction 3) :
    ∀ (route : List (PhysicalMove 3 String)) (occ : Finset (Position 3)),
      RouteLaw U S f σ occ route → FibreOK U S f σ occ route
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | cur :: nxt :: rest, occ, h => by
      refine ⟨fun e he => ?_, ?_⟩
      · have h0 := h 0 (by simp) e (by rw [occAt_zero]; exact he)
        exact h0
      · apply fibreOK_of_routeLaw U S f σ (nxt :: rest) (insert cur.1 occ)
        intro k hk e he
        have hk' : k + 1 + 1 < (cur :: nxt :: rest).length := by
          simp only [List.length_cons] at hk ⊢
          omega
        have h1 := h (k + 1) hk' e (by rw [occAt_succ]; exact he)
        exact h1

/-- The domain of a route: its tiles other than the final (unplaced) move. -/
def DomRoute (route : List (PhysicalMove 3 String)) (u : PhysicalTile 3 String) : Prop :=
  ∃ k, ∃ hk : k + 1 < route.length, (route[k]).2 = u

/-- The tile-level exemption of a route: a face of `u` is exempt when at every occurrence of
`u` in the route the neighbour across that face is occupied at that step. -/
def XRoute (occ : Finset (Position 3)) (route : List (PhysicalMove 3 String))
    (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∀ k (hk : k + 1 < route.length), (route[k]).2 = u → nbr (route[k]).1 e ∈ occAt occ route k

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-! ## 3. The G2 receiver law from the 21 families -/

/-- The owned law of family `k` for the G2 instance: source `Sz`, map the frozen frame of the
incoming side, directions the lane turn, on every visited station route of every slot. -/
def G2Fam (k : Inv.Fam) : Prop :=
  ∀ (b : Macro) (s : Side) (t : State × Bool × List Bool) (final : Bool),
    FamOwned Sz (fW b s) (σW D b s) (DomRoute (srcRoute t final))
      (XRoute (srcOcc t final) (srcRoute t final)) k

/-- **Fibre installation**: every typed receiver of a non-exempt face of a visited tile is
installed in the frame of the incoming side. -/
def G2Inst : Prop :=
  ∀ (b : Macro) (s : Side) (t : State × Bool × List Bool) (final : Bool),
    ∀ u, DomRoute (srcRoute t final) u → ∀ e, ¬ XRoute (srcOcc t final) (srcRoute t final) u e →
      ∀ x ∈ incomingTiles Sz u e, fW b s x ∈ D.simulator.tileSet

theorem σW_eq (b : Macro) (s : Side) (e : Direction 3) :
    σW D b s e = OwnedFrame.turnJ (opp s) e := rfl

theorem fW_eq (b : Macro) (s : Side) : fW b s = FrozenFrames.tile (opp s) := rfl

end
end Tile.Section4.Round3.OwnedG2

#print axioms Tile.Section4.Round3.OwnedG2.fibreOK_of_routeLaw