/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ProbeTailRouteChainWire
import Tile.Construction.Prefix.ProbeTailSealGeometry
import Tile.Construction.Chain.SourceMembership
import Tile.Construction.Prefix.ProbeTailSealGeometryDirections

/-!
# Typed tiles of the CHAIN families (P5T, step 4, chain part)

Every role of the CHAIN union (`Tile.Construction.Passes.Lift.ChainStock.Role`: working reset,
periodic return, retained seal) is a tile with **one input face and its output faces**:

* `inF r`, `inW r`: the input face and wire; `outs r`: the output faces and wires (one for a
  serial tile, two for a fork);
* `TW r := ioT (inF r) (inW r) (outs r)`: the typed tile over the wires `W`;
* **`faces_eq`**: the String tile `Tile.Construction.Passes.Lift.ChainStock.faces r` is the spelling
  of `TW r`;
The receiver inversion and output/input continuity needed for a source route certificate remain
to be established over the combined stock.

The reset normal form is symbolic in the phase and the index. The return and seal tile equations
are closed checks over their source roles (their own grammar; no stock row or template).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailRouteChainWire
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- The roles of the CHAIN union. -/
abbrev Role := Tile.Construction.Passes.Lift.ChainStock.Role

/-! ## 1. Tiles with one input -/

/-- The outputs of a tile, read on a face. -/
def ioOut : List (Direction 3 × W) → Direction 3 → Option W
  | [], _ => none
  | (o, w) :: rest, e => if e = o then some w else ioOut rest e

/-- A tile with input `(a, wa)` and outputs `outs`. -/
def ioT (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) : PhysicalTile 3 W :=
  fun e => if e = a then some wa else ioOut outs e

theorem ioT_in (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) :
    ioT a wa outs a = some wa := by simp [ioT]

theorem ioOut_mem : ∀ (outs : List (Direction 3 × W)) (e : Direction 3) (w : W),
    ioOut outs e = some w → (e, w) ∈ outs
  | [], _, _, h => by simp [ioOut] at h
  | (o, v) :: rest, e, w, h => by
      unfold ioOut at h
      split_ifs at h with he
      · cases h; subst he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ioOut_mem rest e w h)

/-- A labelled face of a one-input tile is its input or one of its outputs. -/
theorem ioT_cases (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) (e : Direction 3)
    (w : W) (h : ioT a wa outs e = some w) : (e = a ∧ w = wa) ∨ (e, w) ∈ outs := by
  unfold ioT at h
  split_ifs at h with he
  · cases h; exact Or.inl ⟨he, rfl⟩
  · exact Or.inr (ioOut_mem outs e w h)

/-! ## 2. The working reset -/

/-- The point before index `i` of a reset phase (its producer at `0`). -/
def rPrev (p : ResetPhase) (i : Fin (points p).length) : Pt :=
  if h : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
  else (points p)[i.val - 1]'(by omega)

/-- The input wire of the first reset tile of a phase. -/
def firstW : ResetPhase → W
  | .tail => .resetEntry
  | .lowerFirst => .rLower true
  | .lowerMiddle => .rLower false
  | .west => .rWestIn
  | .head => .rUpper

/-- The final output wire of a reset phase. -/
def finalW : ResetPhase → W
  | .tail => .rTailFork
  | .lowerFirst | .lowerMiddle => .rWestIn
  | .west => .rArrive
  | .head => .fromHead

/-- Reset serial input face. -/
def rInF (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  toward (points p)[i.val] (rPrev p i)

/-- Reset serial output face. -/
def rOutF (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  if h : i.val + 1 < (points p).length then toward (points p)[i.val] (points p)[i.val + 1]
  else Tile.Construction.Prefix.WorkingReset.finalDirection p

/-- Reset serial input wire. -/
def rInW (p : ResetPhase) (i : Fin (points p).length) : W :=
  if i.val = 0 then firstW p else .rEdge p (i.val - 1)

/-- Reset serial output wire. -/
def rOutW (p : ResetPhase) (i : Fin (points p).length) : W :=
  if i.val + 1 < (points p).length then .rEdge p i.val else finalW p

/-! ## 3. The periodic return -/

/-- Typed return ports as wires. -/
def retW : Tile.Construction.Prefix.Return.Port → W
  | .entrance i => .retE i
  | .middle i => .retM i
  | .terminal i => .retT i
  | .forkIn => .retFork
  | .continuePort => .retCont
  | .stopPort => .retStop
  | .fromHead => .fromHead
  | .toQ0 => .toQ0

theorem spellW_retW (p : Tile.Construction.Prefix.Return.Port) : spellW (retW p) =
    Tile.Construction.Prefix.Return.spell p := by
  cases p <;> rfl

/-- Return input face. -/
def retInF : Tile.Construction.Prefix.Return.Role → Direction 3
  | .entrance i => if i.val = 0 then zp else if i.val = 33 then ym else xm
  | .middle i => if i.val = 0 then yp else if i.val = 1 then zp else if i.val = 33 then ym else xm
  | .terminal i => if i.val = 0 ∨ i.val = 35 then xp else if i.val = 1 then ym
      else if i.val = 2 ∨ 23 ≤ i.val then zp else if i.val ≤ 4 then xm else yp
  | .fork => zm

/-- Return input wire. -/
def retInW : Tile.Construction.Prefix.Return.Role → W
  | .entrance i => if i.val = 0 then .fromHead else .retE i.val
  | .middle i => if i.val = 0 then .retCont else .retM i.val
  | .terminal i => if i.val = 0 then .retStop else .retT i.val
  | .fork => .retFork

/-- Return outputs. -/
def retOuts : Tile.Construction.Prefix.Return.Role → List (Direction 3 × W)
  | .entrance i => [(if i.val = 32 then yp else if i.val = 34 then zp else xp,
      if i.val = 34 then .retFork else .retE (i.val + 1))]
  | .middle i => [(if i.val = 0 then zm else if i.val = 32 then yp else if i.val = 34 then zp
      else xp, if i.val = 34 then .retFork else .retM (i.val + 1))]
  | .terminal i => [(if i.val = 0 then yp else if i.val = 1 then zm else if i.val ≤ 3 then xp
      else if i.val ≤ 21 then ym else if i.val ≤ 33 then zm else xm,
      if i.val = 35 then .toQ0 else .retT (i.val + 1))]
  | .fork => [(ym, .retCont), (xm, .retStop)]

/-! ## 4. The retained seal -/

/-- Typed seal ports as wires. -/
def sealW : Tile.Construction.Prefix.SealLN.Port → W
  | .edge p i => .sEdge p i
  | .forkIn => .sFork
  | .continuePort => .sCont
  | .stopPort => .sStop
  | .originalReset => .resetEntry
  | .directReturn => .toQ0
  | .launch => .launch

theorem spellW_sealW (p : Tile.Construction.Prefix.SealLN.Port) :
    spellW (sealW p) = Tile.Construction.Prefix.SealLN.spell p := by
  cases p <;> rfl

open Tile.Construction.Prefix.SealLN (Phase) in
/-- The point before index `j` of a seal phase. -/
def sPrev (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Pt :=
  if h : j.val = 0 then Tile.Construction.Prefix.SealLN.producer p
  else (Tile.Construction.Prefix.SealLN.points p)[j.val - 1]'(by omega)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial input face. -/
def sInF (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Direction 3 :=
  toward (Tile.Construction.Prefix.SealLN.points p)[j.val] (sPrev p j)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial output face. -/
def sOutF (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Direction 3 :=
  if h : j.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length then
    toward (Tile.Construction.Prefix.SealLN.points p)[j.val]
        (Tile.Construction.Prefix.SealLN.points p)[j.val + 1]
  else Tile.Checker.TreeStock.zp

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial input wire. -/
def sInW (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : W :=
  if j.val = 0 then sealW (Tile.Construction.Prefix.SealLN.firstPort p) else .sEdge p (j.val - 1)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial output wire. -/
def sOutW (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : W :=
  if j.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length then .sEdge p j.val
  else sealW (Tile.Construction.Prefix.SealLN.finalPort p)

/-- Seal input face. -/
def sealInF : Tile.Construction.Prefix.SealLN.Role → Direction 3
  | .cap i => if i.val = 0 then xp else sInF .cap (Tile.Construction.Prefix.SealLN.capIndex i)
  | .west i => sInF .west i
  | .head i => sInF .head i
  | .fork => zm

/-- Seal input wire. -/
def sealInW : Tile.Construction.Prefix.SealLN.Role → W
  | .cap i => if i.val = 0 then .toQ0 else sInW .cap (Tile.Construction.Prefix.SealLN.capIndex i)
  | .west i => sInW .west i
  | .head i => sInW .head i
  | .fork => .sFork

/-- Seal outputs. -/
def sealOuts : Tile.Construction.Prefix.SealLN.Role → List (Direction 3 × W)
  | .cap i => [(sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i),
      sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i))]
  | .west i => [(sOutF .west i, sOutW .west i)]
  | .head i => [(sOutF .head i, sOutW .head i)]
  | .fork => [(zp, .sCont), (xm, .sStop)]

/-! ## 5. The union -/

/-- **Input face** of a role. -/
def inF : Role → Direction 3
  | .inl (.inl ⟨p, i⟩) => rInF p i
  | .inl (.inr _) => xp
  | .inr (.inl r) => retInF r
  | .inr (.inr r) => sealInF r

/-- **Input wire** of a role. -/
def inW : Role → W
  | .inl (.inl ⟨p, i⟩) => rInW p i
  | .inl (.inr b) => if b then .rTailFork else .rArrive
  | .inr (.inl r) => retInW r
  | .inr (.inr r) => sealInW r

/-- **Outputs** of a role. -/
def outs : Role → List (Direction 3 × W)
  | .inl (.inl ⟨p, i⟩) => [(rOutF p i, rOutW p i)]
  | .inl (.inr b) => [(zm, .rLower b), (zp, .rUpper)]
  | .inr (.inl r) => retOuts r
  | .inr (.inr r) => sealOuts r

/-- **The typed tile of a role.** -/
def TW (r : Role) : PhysicalTile 3 W := ioT (inF r) (inW r) (outs r)

/-- Spelling of a typed tile. -/
def spellTile (t : PhysicalTile 3 W) : PhysicalTile 3 String := fun e => (t e).map spellW

/-! ## 6. The String tiles are the spelled typed tiles -/

theorem spell_firstW (p : ResetPhase) :
    spellW (firstW p) = Tile.Construction.Prefix.WorkingReset.firstLabel p := by cases p <;> rfl

theorem spell_finalW (p : ResetPhase) :
    spellW (finalW p) = Tile.Construction.Prefix.WorkingReset.finalLabel p := by cases p <;> rfl

theorem spell_rEdge (p : ResetPhase) (k : ℕ) :
    spellW (.rEdge p k) = Tile.Construction.Prefix.WorkingReset.edge p k := rfl

/-- The reset serial tile. -/
theorem reset_faces_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.WorkingReset.resetTile p i = spellTile (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile, spellTile, TW, inF, inW, outs, ioT,
      ioOut,
    rInF, rInW, rOutF, rOutW, rPrev]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_finalW, spell_rEdge]

/-- The reset forks. -/
theorem fork_faces_eq (b : Bool) :
    Tile.Construction.Prefix.WorkingReset.resetFork b = spellTile (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.WorkingReset.resetFork, spellTile, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

private theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

private theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

private theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

private theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

/-- **Every CHAIN source tile is the spelling of its typed tile.** -/
theorem faces_eq (r : Role) : Tile.Construction.Passes.Lift.ChainStock.faces r =
    spellTile (TW r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · exact reset_faces_eq p i
  · exact fork_faces_eq b
  · funext e
    show (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← ret_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_retW p).symm
  · funext e
    show (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← seal_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_sealW p).symm

end Tile.Construction.Prefix.ProbeTailRouteChainTyped

#print axioms Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq
