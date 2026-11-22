/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ProbeTailRouteChainTyped
import Tile.Construction.Prefix.ProbeTailRoutePt
import Tile.Construction.Probe.Lu
import Tile.Checker.RouteTransport
import Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep toward_swap)
open Tile.Construction.Prefix.ProbeTailRouteChainWire
open Tile.Construction.Prefix.ProbeTailRouteChainTyped
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

abbrev TileS := PhysicalTile 3 String
abbrev Role := Tile.Construction.Passes.Lift.ChainStock.Role

/-- A receiver node is either one of the three CHAIN-family roles or the
actual initial PROBE LU appended to that stock. -/
inductive Node where
  | role (r : Role)
  | exit
  deriving DecidableEq

/-- The actual source PROBE LU which receives the seal launch wire. -/
def exitTileT : TileS := Tile.Construction.Probe.Lu.sourceLu false .head false

/-- The physical tile of a receiver node. -/
def nodeTile : Node → TileS
  | .role r => Tile.Construction.Passes.Lift.ChainStock.faces r
  | .exit => exitTileT

/-- Input face of a receiver node. -/
def nodeInF : Node → Direction 3
  | .role r => inF r
  | .exit => zm

/-- Input wire of a receiver node. -/
def nodeInW : Node → W
  | .role r => inW r
  | .exit => .launch

/-- Exactly the source image of the working-reset, return and seal roles. -/
def chainStock : Finset TileS :=
  (Finset.univ : Finset Role).image Tile.Construction.Passes.Lift.ChainStock.faces

/-- The corrected stock for the complete route. -/
def chainExitStock : Finset TileS := insert exitTileT chainStock

@[simp] theorem role_mem_chainStock (r : Role) :
    Tile.Construction.Passes.Lift.ChainStock.faces r ∈ chainStock :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩

@[simp] theorem nodeTile_mem (q : Node) : nodeTile q ∈ chainExitStock := by
  cases q with
  | role r => exact Finset.mem_insert_of_mem (role_mem_chainStock r)
  | exit => exact Finset.mem_insert_self _ _

/-- Every stock member has a semantic receiver node.  Physical duplicates do
not matter: only existence is used below. -/
theorem node_of_mem {t : TileS} (ht : t ∈ chainExitStock) :
    ∃ q : Node, nodeTile q = t := by
  rw [chainExitStock, Finset.mem_insert] at ht
  rcases ht with rfl | ht
  · exact ⟨.exit, rfl⟩
  · obtain ⟨r, -, hr⟩ := Finset.mem_image.mp ht
    exact ⟨.role r, hr⟩

@[simp] theorem xm_opposite : (xm : Direction 3).opposite = xp := rfl
@[simp] theorem xp_opposite : (xp : Direction 3).opposite = xm := rfl
@[simp] theorem ym_opposite : (ym : Direction 3).opposite = yp := rfl
@[simp] theorem yp_opposite : (yp : Direction 3).opposite = ym := rfl
@[simp] theorem zm_opposite : (zm : Direction 3).opposite = zp := rfl
@[simp] theorem zp_opposite : (zp : Direction 3).opposite = zm := rfl

theorem direction_ne_opposite (d : Direction 3) : d ≠ d.opposite := by
  intro h
  have hs := congrArg Direction.sign h
  cases hd : d.sign <;> simp [Direction.opposite, hd, AxisSign.opposite] at hs

/-! ## Geometry from the symbolic source segment chains -/

/-- A geometric neighbour equation is one of the six coordinate unit steps.
Only the six direction constructors are split, independently of any path. -/
private theorem unitStep_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp a) e =
        Tile.Construction.Prefix.ProbeTailRoutePt.cp b) : UnitStep a b := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byy, bz⟩
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [Tile.Construction.Prefix.ProbeTailRoutePt.cp, Tile.Checker.TreeStock.pos, nbr,
      Position.translate, Direction.step, AxisSign.coefficient] at hx hy hz
  all_goals simp_all [UnitStep] <;> omega

/-- Internal adjacency is inherited from the symbolic chain of the source
path with its producer and final outward neighbour. -/
private theorem unit_next_of_extended_chain (xs : List Pt) (a z : Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain (a :: (xs ++ [z])))
    (i : Nat) (hi : i + 1 < xs.length) :
    UnitStep (xs[i]'(by omega)) xs[i+1] := by
  have h := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed _ hc (i+1)
    (by simp only [List.length_cons, List.length_append, List.length_singleton]; omega)
  have hg : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp
      ((a :: (xs ++ [z]))[i+1]'(by simp; omega)))
      (toward ((a :: (xs ++ [z]))[i+1]'(by simp; omega))
        ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega))) =
      Tile.Construction.Prefix.ProbeTailRoutePt.cp ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega)) :=
          h.geometry
  have hu := unitStep_of_nbr _ _ _ hg
  simpa only [List.getElem_cons_succ,
    List.getElem_append_left (show i < xs.length by omega),
    List.getElem_append_left hi] using hu

theorem reset_length_pos (p : ResetPhase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

theorem seal_length_pos (p : Tile.Construction.Prefix.SealLN.Phase) :
    0 < (Tile.Construction.Prefix.SealLN.points p).length := by
  cases p <;> exact Nat.succ_pos _

theorem reset_unit_next (p : ResetPhase) (i : ℕ)
    (h : i + 1 < (points p).length) :
    UnitStep ((points p)[i]'(by omega)) (points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _
    (Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_chain p) i h

theorem seal_unit_next (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
    (h : i + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    UnitStep ((Tile.Construction.Prefix.SealLN.points p)[i]'(by omega))
      (Tile.Construction.Prefix.SealLN.points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _ (Tile.Construction.Prefix.ProbeTailSealGeometry.extended_chain
      p) i h

/-- Consecutive reset roles have opposite output/input faces. -/
theorem rInF_succ (p : ResetPhase) (i : Fin (points p).length)
    (h : i.val + 1 < (points p).length) :
    rInF p ⟨i.val + 1, h⟩ = (rOutF p i).opposite := by
  have hu := reset_unit_next p i.val h
  simp only [rInF, rPrev, rOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- Consecutive seal roles have opposite output/input faces. -/
theorem sInF_succ (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length)
    (h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    sInF p ⟨i.val + 1, h⟩ = (sOutF p i).opposite := by
  have hu := seal_unit_next p i.val h
  simp only [sInF, sPrev, sOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-! ## An explicit inverse of the input-wire map -/

def resetSerialNode (p : ResetPhase) (i : Fin (points p).length) : Node :=
  .role (.inl (.inl ⟨p, i⟩))

def resetForkNode (b : Bool) : Node := .role (.inl (.inr b))
def returnNode (r : Tile.Construction.Prefix.Return.Role) : Node := .role (.inr (.inl r))
def sealNode (r : Tile.Construction.Prefix.SealLN.Role) : Node := .role (.inr (.inr r))

/-- The receiving node named by a typed CHAIN wire.  This is semantic pattern
matching, not parsing a String and not scanning a stock. -/
def recv : W → Option Node
  | .rEdge p k =>
      if h : k + 1 < (points p).length then
        some (resetSerialNode p ⟨k + 1, h⟩)
      else none
  | .rLower true =>
      some (resetSerialNode .lowerFirst ⟨0, reset_length_pos .lowerFirst⟩)
  | .rLower false =>
      some (resetSerialNode .lowerMiddle ⟨0, reset_length_pos .lowerMiddle⟩)
  | .rWestIn => some (resetSerialNode .west ⟨0, reset_length_pos .west⟩)
  | .rUpper => some (resetSerialNode .head ⟨0, reset_length_pos .head⟩)
  | .rTailFork => some (resetForkNode true)
  | .rArrive => some (resetForkNode false)
  | .resetEntry => some (resetSerialNode .tail ⟨0, reset_length_pos .tail⟩)
  | .fromHead => some (returnNode (.entrance ⟨0, by decide⟩))
  | .toQ0 => some (sealNode (.cap ⟨0, by decide⟩))
  | .retE i =>
      if h : 0 < i ∧ i < 35 then some (returnNode (.entrance ⟨i, h.2⟩))
      else none
  | .retM i =>
      if h : 0 < i ∧ i < 35 then some (returnNode (.middle ⟨i, h.2⟩))
      else none
  | .retT i =>
      if h : 0 < i ∧ i < 36 then some (returnNode (.terminal ⟨i, h.2⟩))
      else none
  | .retFork => some (returnNode .fork)
  | .retCont => some (returnNode (.middle ⟨0, by decide⟩))
  | .retStop => some (returnNode (.terminal ⟨0, by decide⟩))
  | .sEdge .cap i =>
      if h : 14 ≤ i ∧ i + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length then
        some (sealNode (.cap ⟨i + 1 - 14, by omega⟩))
      else none
  | .sEdge .west i =>
      if h : i + 1 < (Tile.Construction.Prefix.SealLN.points .west).length then
        some (sealNode (.west ⟨i + 1, h⟩))
      else none
  | .sEdge .head i =>
      if h : i + 1 < (Tile.Construction.Prefix.SealLN.points .head).length then
        some (sealNode (.head ⟨i + 1, h⟩))
      else none
  | .sFork => some (sealNode .fork)
  | .sCont => some (sealNode (.west ⟨0, seal_length_pos .west⟩))
  | .sStop => some (sealNode (.head ⟨0, seal_length_pos .head⟩))
  | .launch => some .exit

/-- `recv` is a left inverse of every role input. -/
theorem recv_inW (r : Role) : recv (inW r) = some (.role r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · by_cases h0 : i.val = 0
    · have hi : i = ⟨0, reset_length_pos p⟩ := Fin.ext h0
      subst i
      cases p <;> rfl
    · simp only [inW, rInW, h0, if_false, recv]
      rw [dif_pos (by omega)]
      congr
      omega
  · cases b <;> rfl
  · cases r with
    | entrance i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | middle i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | terminal i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | fork => rfl
  · cases r with
    | cap i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · have h14 : 14 ≤ i.val + 13 := by omega
          have hlen : i.val + 13 + 1 <
              (Tile.Construction.Prefix.SealLN.points .cap).length := by
            have hi := i.isLt
            omega
          simp only [inW, sealInW, h0, if_false, sInW,
            Tile.Construction.Prefix.SealLN.capIndex, recv]
          simp only [show i.val + 14 ≠ 0 by omega, if_false]
          rw [dif_pos ⟨h14, hlen⟩]
          congr
    | west i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .west⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | head i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .head⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | fork => rfl

/-- Package a role once its input wire and face have been identified. -/
private theorem target_role (r : Role) {o : Direction 3} {w : W}
    (hw : inW r = w) (hf : inF r = o.opposite) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  refine ⟨.role r, ?_, ?_, ?_⟩
  · rw [← hw]
    exact recv_inW r
  · exact hw
  · exact hf

private theorem target_exit {o : Direction 3} {w : W}
    (hw : w = .launch) (ho : o = zp) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  subst w
  subst o
  exact ⟨.exit, rfl, rfl, rfl⟩

/-- Output of a reset serial role. -/
theorem reset_output_target (p : ResetPhase) (i : Fin (points p).length) :
    ∃ q, recv (rOutW p i) = some q ∧
      nodeInW q = rOutW p i ∧ nodeInF q = (rOutF p i).opposite := by
  by_cases h : i.val + 1 < (points p).length
  · let j : Fin (points p).length := ⟨i.val + 1, h⟩
    apply target_role (.inl (.inl ⟨p, j⟩))
    · simp [inW, rInW, rOutW, h, j]
    · simpa [inF, j] using rInF_succ p i h
  · cases p with
    | tail =>
        exact target_role (.inl (.inr true)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | lowerFirst =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerFirst i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | lowerMiddle =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerMiddle i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | west =>
        exact target_role (.inl (.inr false)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | head =>
        exact target_role (.inr (.inl (.entrance ⟨0, by decide⟩)))
          (by simp [inW, retInW, rOutW, h, finalW])
          (by simp [inF, retInF, rOutF, h,
            Tile.Construction.Prefix.WorkingReset.finalDirection])

/-- Output of a periodic-return role. -/
theorem return_output_target (r : Tile.Construction.Prefix.Return.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ retOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | entrance i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.entrance j)))
        · simp [inW, retInW, j, h34]
        · by_cases h32 : i.val = 32
          · simp [inF, retInF, j, h34, h32]
          · have hj33 : j.val ≠ 33 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h32, hj33]
  | middle i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.middle j)))
        · simp [inW, retInW, j, h34]
        · by_cases h0 : i.val = 0
          · have hj1 : j.val = 1 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h0, hj1]
          · by_cases h32 : i.val = 32
            · simp [inF, retInF, j, h34, h0, h32]
            · have hj1 : j.val ≠ 1 := by dsimp [j]; omega
              have hj33 : j.val ≠ 33 := by dsimp [j]; omega
              simp [inF, retInF, j, h34, h0, h32, hj1, hj33]
  | terminal i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst i
        exact target_role (.inr (.inr (.cap ⟨0, by decide⟩))) (by rfl) (by rfl)
      · have hn : i.val + 1 < 36 := by omega
        let j : Fin 36 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.terminal j)))
        · simp [inW, retInW, j, h35]
        · by_cases h0 : i.val = 0
          · simp [inF, retInF, j, h35, h0]
          · by_cases h1 : i.val = 1
            · simp [inF, retInF, j, h35, h0, h1]
            · by_cases h3 : i.val ≤ 3
              · have hj : j.val ≤ 4 := by dsimp [j]; omega
                have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                have hj1 : j.val ≠ 1 := by dsimp [j]; omega
                have hj2or : j.val = 2 ∨ 23 ≤ j.val ↔ j.val = 2 := by omega
                have hi34 : i.val ≠ 34 := by omega
                have hi22 : ¬ 22 ≤ i.val := by omega
                simp [inF, retInF, j, h35, h0, h1, h3, hj, hj0, hj1,
                  hj2or, hi34, hi22]
              · by_cases h21 : i.val ≤ 21
                · have hj5 : 5 ≤ j.val := by dsimp [j]; omega
                  have hj22 : j.val ≤ 22 := by dsimp [j]; omega
                  have hi34 : i.val ≠ 34 := by omega
                  have hi22 : ¬ 22 ≤ i.val := by omega
                  have hi4 : ¬ i.val < 4 := by omega
                  simp [inF, retInF, j, h35, h0, h1, h3, h21,
                    hj5, hj22, hi34, hi22, hi4]
                · by_cases h33 : i.val ≤ 33
                  · have hj23 : 23 ≤ j.val := by dsimp [j]; omega
                    have hi34 : i.val ≠ 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hj23, hi34]
                  · have hi34 : i.val = 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hi34]
  | fork =>
      simp only [retOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.middle ⟨0, by decide⟩))) (by rfl) (by rfl)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.terminal ⟨0, by decide⟩))) (by rfl) (by rfl)

/-- Output of one retained cap role. -/
private theorem cap_output_target
    (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14)) :
    ∃ q, recv (sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i)) = some q ∧
      nodeInW q = sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i) ∧
      nodeInF q = (sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i)).opposite := by
  let ii := Tile.Construction.Prefix.SealLN.capIndex i
  by_cases h : ii.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length
  · have hj : i.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length - 14 := by
      dsimp [ii, Tile.Construction.Prefix.SealLN.capIndex] at h ⊢
      omega
    let j : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14) := ⟨i.val + 1, hj⟩
    apply target_role (.inr (.inr (.cap j)))
    · change sealInW (.cap j) = sOutW .cap ii
      simp only [sOutW, if_pos h]
      have hii : ii.val = i.val + 14 := rfl
      simp [sealInW, sInW, j, Tile.Construction.Prefix.SealLN.capIndex, hii] <;> omega
    · have hs := sInF_succ .cap ii h
      simpa [inF, sealInF, j, ii, Tile.Construction.Prefix.SealLN.capIndex] using hs
  · apply target_role (.inr (.inr .fork))
    · change sealInW .fork = sOutW .cap ii
      simp only [sOutW, if_neg h] <;> rfl
    · change sealInF .fork = (sOutF .cap ii).opposite
      rw [sOutF, dif_neg h]
      rfl

/-- Output of an unpatched seal serial role. -/
private theorem seal_serial_output_target
    (p : Tile.Construction.Prefix.SealLN.Phase) (i : Fin
        (Tile.Construction.Prefix.SealLN.points p).length)
    (hp : p = .west ∨ p = .head) :
    ∃ q, recv (sOutW p i) = some q ∧ nodeInW q = sOutW p i ∧
      nodeInF q = (sOutF p i).opposite := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · let j : Fin (Tile.Construction.Prefix.SealLN.points p).length := ⟨i.val + 1, h⟩
    rcases hp with rfl | rfl
    · apply target_role (.inr (.inr (.west j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .west i h
    · apply target_role (.inr (.inr (.head j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .head i h
  · rcases hp with rfl | rfl
    · apply target_role (.inr (.inr .fork))
      · change sealInW .fork = sOutW .west i
        simp only [sOutW, if_neg h] <;> rfl
      · change sealInF .fork = (sOutF .west i).opposite
        rw [sOutF, dif_neg h]
        rfl
    · exact target_exit
        (by simp only [sOutW, if_neg h] <;> rfl)
        (by rw [sOutF, dif_neg h]; rfl)

/-- Output of a retained-seal role. -/
theorem seal_output_target (r : Tile.Construction.Prefix.SealLN.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ sealOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | cap i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact cap_output_target i
  | west i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .west i (Or.inl rfl)
  | head i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .head i (Or.inr rfl)
  | fork =>
      simp only [sealOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.west ⟨0, seal_length_pos .west⟩)))
          (by rfl) (by decide)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.head ⟨0, seal_length_pos .head⟩)))
          (by rfl) (by decide)

/-- Every output wire names its receiver and the receiver lies across that
output face. -/
theorem output_target {r : Role} {o : Direction 3} {w : W}
    (h : (o, w) ∈ outs r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · simp only [outs, List.mem_singleton] at h
    cases h
    exact reset_output_target p i
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact target_role
          (.inl (.inl ⟨.lowerMiddle, ⟨0, reset_length_pos .lowerMiddle⟩⟩))
          (by rfl) (by decide)
      · exact target_role
          (.inl (.inl ⟨.lowerFirst, ⟨0, reset_length_pos .lowerFirst⟩⟩))
          (by rfl) (by decide)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact target_role
        (.inl (.inl ⟨.head, ⟨0, reset_length_pos .head⟩⟩))
        (by rfl) (by decide)
  · exact return_output_target r h
  · exact seal_output_target r h

/-! ## Exact combined-stock receivers -/

/-- Every node really carries its input wire. -/
theorem node_input (q : Node) :
    nodeTile q (nodeInF q) = some (spellW (nodeInW q)) := by
  cases q with
  | role r =>
      rw [nodeTile, nodeInF, nodeInW, faces_eq]
      change (ioT (inF r) (inW r) (outs r) (inF r)).map spellW = _
      rw [ioT_in]
      rfl
  | exit => rfl

@[simp] theorem exit_xm : exitTileT xm = none := rfl
@[simp] theorem exit_xp : exitTileT xp = some lnS := rfl
@[simp] theorem exit_ym : exitTileT ym = none := rfl
@[simp] theorem exit_yp : exitTileT yp = none := rfl
@[simp] theorem exit_zm : exitTileT zm = some launchS := rfl
@[simp] theorem exit_zp : exitTileT zp = none := rfl

/-- The exit tile can carry a CHAIN-wire spelling only on its launch input. -/
theorem exit_wire_face {f : Direction 3} {w : W}
    (h : exitTileT f = some (spellW w)) : f = zm ∧ w = .launch := by
  rcases f with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · change exitTileT xm = _ at h
    simp at h
  · change exitTileT xp = _ at h
    have hh : lnS = spellW w := by simpa only [exit_xp, Option.some.injEq] using h
    exact False.elim (spellW_ne_ln w hh.symm)
  · change exitTileT ym = _ at h
    simp at h
  · change exitTileT yp = _ at h
    simp at h
  · change exitTileT zm = _ at h
    have hh : launchS = spellW w := by simpa only [exit_zm, Option.some.injEq] using h
    refine ⟨rfl, spellW_injective ?_⟩
    simpa only [spellW] using hh.symm
  · change exitTileT zp = _ at h
    simp at h

/-- A tile in `chainExitStock` carrying `spellW w` on the intended input face
is exactly the node selected by `recv`.  This is the substantive uniqueness
fact that the choice-decoder approach left open. -/
theorem node_eq_of_receiver_face {w : W} {q q' : Node}
    (hrecv : recv w = some q)
    (hface : nodeTile q' (nodeInF q) = some (spellW w)) : q' = q := by
  cases q' with
  | role r' =>
      rw [nodeTile, faces_eq] at hface
      change (TW r' (nodeInF q)).map spellW = some (spellW w) at hface
      obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
      have hww : w' = w := spellW_injective hspell
      subst w'
      rcases ioT_cases (inF r') (inW r') (outs r') (nodeInF q) w hw' with hin | hout
      · have hr := recv_inW r'
        rw [← hin.2, hrecv] at hr
        exact (Option.some.inj hr).symm
      · obtain ⟨qr, hr, -, hdir⟩ := output_target hout
        rw [hrecv] at hr
        have heq : q = qr := Option.some.inj hr
        have hs : nodeInF q = (nodeInF q).opposite := by simpa [← heq] using hdir
        exact False.elim (direction_ne_opposite _ hs)
  | exit =>
      obtain ⟨hf, hw⟩ := exit_wire_face hface
      subst w
      have hr : recv (.launch : W) = some (.exit : Node) := rfl
      rw [hrecv] at hr
      exact (Option.some.inj hr).symm
/-- Exact singleton receiver fibre for one structural output. -/
theorem indexedIncoming_eq_node
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    {r : Role} {o : Direction 3} {w : W} {q : Node}
    (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r o = some (spellW w))
    (hrecv : recv w = some q)
    (hwire : nodeInW q = w)
    (hface : nodeInF q = o.opposite) :
    indexedIncoming S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Lift.ChainStock.faces r) o = {nodeTile q} := by
  rw [indexedIncoming_eq_incomingTiles S _
    (canonicalIndex_checkB S.tileSet)]
  ext t
  rw [mem_incomingTiles, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hb⟩
    obtain ⟨q', hq'⟩ := node_of_mem (hstock ▸ ht)
    subst t
    obtain ⟨g, hgq, hgr, -⟩ :=
      (GluePhysics.bond_pos_iff S.glue _ _).mp hb
    rw [hprod] at hgr
    cases hgr
    have hgq' : nodeTile q' (nodeInF q) = some (spellW w) := by
      rw [hface]
      exact hgq
    exact congrArg nodeTile (node_eq_of_receiver_face hrecv hgq')
  · rintro rfl
    refine ⟨hstock ▸ nodeTile_mem q, ?_⟩
    apply (GluePhysics.bond_pos_iff S.glue _ _).mpr
    refine ⟨spellW w, ?_, hprod, hstrength _⟩
    rw [← hface, node_input, hwire]

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver

#print axioms Tile.Construction.Prefix.ProbeTailRouteChainReceiver.recv_inW
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face
#print axioms Tile.Construction.Prefix.ProbeTailRouteChainReceiver.indexedIncoming_eq_node
