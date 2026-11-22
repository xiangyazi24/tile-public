/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.KeyedFibre
import Tile.Construction.Return.RetRegistration
import Tile.Construction.Return.KeyedReturnLinks

/-!
# Whole-U* contact of a placed keyed-return body cell

The keyed return of a CBP exit (`CbpExit.returnMoves`, also the dispatch `cbpReturn` pieces) is
the body `Tile.Construction.Passes.Out.BtermLiftJ.bodyM m` of the checked reference route, spelled
by `Tile.Construction.Family.SelectKeyedRoute.spell side odd key` and placed by a native frame of
turn `cbpFrameIndex side`.

`body_contact`: a positive bond of the placed body cell `i` (not the last, which launches the
next LU) with any U* tile `x`, across any face, is

* the next body cell, at its position and with its full tile, or
* a cell of the reference blockers `Tile.Construction.Passes.Out.BtermLiftJ.blockers m` (head cell,
  stop, station guides), placed, or
* an earlier body cell, placed.

## Proof

The route step of `Tile.Construction.Passes.Out.BtermLiftJ.routeOK_ref` at `i` (`routeOK_step_occ`)
gives the exit face with the next reference tile as its only reference receiver, and every other
face looks at an occupied cell of the step (a blocker or an earlier route cell) or has no reference
receiver. The parent face carries a keyed port `π`.  For `π = launch` the reference receiver is the
LU stand-in, which is no body role.  Otherwise the whole-U* fibre
(`Tile.Construction.Return.KeyedFibre.star_fibre`) makes `x` the installed tile of a role receiving
`π` on the facing face, or (`π = tailEdge 0` on `+z`) a station key head, whose reference stand-in
is the `stand` tile; either one is a reference receiver of that face.  No stock enumeration.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)
open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers
  luTile standTile inDir recvR)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)
open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The placed spelled move of a reference body move. -/
def placeMove (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (a : PhysicalMove 3 Port) : Position 3 × PhysicalTile 3 String :=
  (f.place a.1, Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (spell side odd key) a.2))

/-- No body role carries `launch` on `-z` (only the LU stand-in does). -/
theorem role_zm_ne_launch : ∀ r : Role, sourceFaces r Tile.Construction.Family.SelectKeyedRoute.zm ≠
    some .launch := by
  decide +kernel

/-- No body role carries `tailEdge 0` on `+z` (only the stand-in head does). -/
theorem role_zp_ne_tail0 : ∀ r : Role, sourceFaces r Tile.Construction.Family.SelectKeyedRoute.zp ≠
    some (.tailEdge 0) := by
  decide +kernel

theorem role_ne_lu (r : Role) : sourceFaces r ≠ luTile := by
  intro h
  exact role_zm_ne_launch r (by rw [h]; rfl)

theorem role_ne_stand (r : Role) : sourceFaces r ≠ standTile := by
  intro h
  exact role_zp_ne_tail0 r (by rw [h]; rfl)

/-- A role's `launch` face is `+z`. -/
theorem launch_face (r : Role) (e : Direction 3) (h : sourceFaces r e = some .launch) :
    e = Tile.Construction.Family.SelectKeyedRoute.zp := by
  rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e .launch h with ⟨h1, -⟩ | h2
  · cases h1
  · exact h2

theorem mem_incoming (a w : PhysicalTile 3 Port) (e : Direction 3) (π : Port)
    (ha : a e = some π) (hw : w ∈ refStock) (hwe : w e.opposite = some π) :
    w ∈ incomingTiles refSys a e := by
  rw [mem_incomingTiles, ha, Tile.Construction.Passes.Out.BtermLiftJ.bond_pos_iff]
  exact ⟨hw, hwe⟩

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

theorem routeM_get (m i : ℕ) (hi : i < (bodyM m).length) :
    (routeM m)[i]'(by rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,
                        List.length_append]; omega) =
      (bodyM m)[i] := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
  rw [List.getElem_append_left hi]

/-- A reference receiver of a face of a body role that a U* tile positively meets. -/
theorem ref_witness (side : Fin 4) (odd : Bool) (key : Key) (r : Role) (e : Direction 3)
    (π : Port) (hr : sourceFaces r e = some π)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxe : x (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e).opposite =
      some (Tile.Construction.Return.KeyedFibre.keyedLabel side odd key π)) :
    ∃ w ∈ incomingTiles refSys (sourceFaces r) e,
      (π ≠ .launch ∧ ∃ r', w = sourceFaces r' ∧ x = Tile.Construction.Return.KeyedFibre.keyedTile
          side odd key r') ∨
        w = luTile ∨ w = standTile := by
  by_cases hπ : π = .launch
  · subst hπ
    have he := launch_face r e hr
    subst he
    exact ⟨luTile, mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem .lu)
        rfl,
      Or.inr (Or.inl rfl)⟩
  · have hopp : (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e).opposite =
        turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e.opposite :=
      (Tile.Construction.Family.OwnedFrame.turnJ_opp _ _).symm
    rw [hopp] at hxe
    have hc := Tile.Construction.Return.KeyedFibre.star_fibre side odd key π hπ x hx _ hxe
    have hs : (Tile.Construction.Return.KeyedFibre.σ side).symm
        (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e.opposite) =
        e.opposite := Equiv.symm_apply_apply _ _
    rw [Tile.Construction.Return.KeyedFibre.Concl, hs] at hc
    rcases hc with ⟨r', hr', hxr⟩ | ⟨rfl, hz⟩
    · exact
        ⟨sourceFaces r', mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem
        (.role r')) hr',
        Or.inl ⟨hπ, r', rfl, hxr⟩⟩
    · refine
        ⟨standTile,
        mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem .stand) ?_,
        Or.inr (Or.inr rfl)⟩
      rw [hz]
      rfl

/-- **Whole-U* contact of a placed keyed-return body cell** (any frame of the CBP turn). -/
theorem body_contact (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (m i : ℕ)
        (hi : i + 1 < (bodyM m).length)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (placeMove side odd key f ((bodyM m)[i]'(by omega))).2 x d) :
    (nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d =
        (placeMove side odd key f ((bodyM m)[i + 1]'hi)).1 ∧
      x = (placeMove side odd key f ((bodyM m)[i + 1]'hi)).2) ∨
    (∃ q ∈ blockers m, nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) ∨
    (∃ q ∈ ((bodyM m).take i).map Prod.fst,
      nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) := by
  have hiR : i + 1 < (routeM m).length := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq, List.length_append]; omega
  obtain ⟨occ', out, hstep, hocc⟩ := Tile.Construction.Return.RetRegistration.routeOK_step_occ _ _ i
      hiR
    (Tile.Construction.Passes.Out.BtermLiftJ.routeOK_ref m)
  rw [routeM_get m i (by omega), routeM_get m (i + 1) hi] at hstep
  have hinc : ∀ (t : PhysicalTile 3 Port) (dir : Direction 3),
      indexedIncoming refSys (canonicalIndex refSys.tileSet) t dir = incomingTiles refSys t dir :=
    fun t dir => indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _) t dir
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role m ((bodyM m)[i]'(by omega))
      (List.getElem_mem _)
  obtain ⟨rb, hrb⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role m ((bodyM m)[i + 1]'hi)
      (List.getElem_mem _)
  -- the reference face
  obtain ⟨e, rfl⟩ : ∃ e, turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e = d :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  simp only [placeMove] at hX
  rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
  erw [hr] at hX
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨w, hw, hwx⟩ := ref_witness side odd key r e π hπ x hx hT
  have hpl : nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1
      (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e) =
      f.place (nbr ((bodyM m)[i]'(by omega)).1 e) := by
    rw [← hf]
    exact place_nbr f _ e
  by_cases hout : e = out
  · subst hout
    left
    have hsingle := hstep.2.2.1
    rw [hinc, hr, hrb] at hsingle
    rw [hsingle] at hw
    have hwb := Finset.mem_singleton.mp hw
    rcases hwx with ⟨-, r', rfl, hxr⟩ | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [hpl]
        exact congrArg f.place hstep.1
      · rw [hxr]
        simp only [placeMove, hrb, ← hwb]
        rfl
    · exact absurd hwb.symm (role_ne_lu rb)
    · exact absurd hwb.symm (role_ne_stand rb)
  · right
    rcases hstep.2.2.2 e hout with hocc' | hempty
    · rcases hocc _ hocc' with hb | hpr
      · exact Or.inl ⟨_, hb, hpl⟩
      · right
        refine ⟨_, ?_, hpl⟩
        have htake : (routeM m).take i = (bodyM m).take i := by
          rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,
              List.take_append_of_le_length (by omega)]
        rw [htake] at hpr
        exact hpr
    · rw [hinc, hr] at hempty
      rw [hempty] at hw
      exact absurd hw (Finset.notMem_empty _)

end Tile.Construction.Return.KeyedReturnContact

#print axioms Tile.Construction.Return.KeyedReturnContact.role_zm_ne_launch
#print axioms Tile.Construction.Return.KeyedReturnContact.role_zp_ne_tail0
#print axioms Tile.Construction.Return.KeyedReturnContact.ref_witness
#print axioms Tile.Construction.Return.KeyedReturnContact.body_contact
