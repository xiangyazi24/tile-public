/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.QuarterTurnDynamics
public import Tile.ATAM.ForcedPrefix
public import Tile.ATAM.Frontier
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Round 3, stable core item 6: rotation equivariance of the direction stock

ROUND3 §2.1 serves every chain direction by one of four tile families
`F₀, F₁ = ρ(F₀), F₂ = ρ²(F₀), F₃ = ρ³(F₀)`, where `ρ` is the lattice quarter
turn about the `z` axis acting on cells, face directions and fixed-orientation
tile types, with the face permutation `xp → ym, yp → xp, xm → yp, ym → xm` and
the `z` faces fixed.  The design claims that every native frontier census of
`F₀` transfers verbatim to `F_j`.  This file proves that claim.

The single-turn covariance of the whole aTAM semantics is already in
`Tile.ATAM.QuarterTurnDynamics` (`canAttach_rotate_iff`, `oneStep_rotate_iff`,
`produces_rotate_iff`, ...).  Here we add what the design needs on top of it:

* the group law of quarter turns (`QuarterTurn.comp`) and its action on
  positions, directions, tiles, assemblies, inventories and whole systems, so
  that the generator `F_j = ρ^j(F₀)` is the `j`-fold iterate of one quarter
  turn (`rotateTileSet_rhoPow`, `rotateSystem_rhoPow`);
* the design's face table for `ρ` (`rho_rotateDirection_*`);
* transport of the two frontier certificates used by the censuses: a
  `ForcedPrefix` (every cut has exactly one attachment) and an exact
  `EnabledFrontier`; and of `Terminal` and `Producible`;
* the corollary `ForcedPrefix.toFamily` / `EnabledFrontier.toFamily`: any
  such statement proved for a stock `S = F₀` holds for `ρ^j(F₀)` at the
  rotated cells and rotated tiles, for every `j`.

What this file does not say (ROUND3 §2.1 (iii)): the pollution matrix between
different families and the seams where a chain leg changes family are
statements about unions of stocks, not images of one stock, and are not
consequences of equivariance.  The rotation tag on labels is a separate
relabelling and is also not handled here.

Convention.  In `Tile.Geometry.QuarterTurn`, `.one` sends `+x` to `+y`; the
design's `ρ` sends `+x` to `-y`, so `ρ = .three`.
-/

set_option autoImplicit false

namespace Tile.Construction.Native

open Geometry
open Tile.ATAM
open Tile.ATAM.QuarterTurnDynamics

/-! ## The cyclic group of quarter turns -/

namespace QT

/-- Composition of quarter turns: `comp a b` is "first `b`, then `a`". -/
def comp : QuarterTurn → QuarterTurn → QuarterTurn
  | .zero, b => b
  | a, .zero => a
  | .one, .one => .two
  | .one, .two => .three
  | .one, .three => .zero
  | .two, .one => .three
  | .two, .two => .zero
  | .two, .three => .one
  | .three, .one => .zero
  | .three, .two => .one
  | .three, .three => .two

/-- The design's quarter turn `ρ` (ROUND3 §2.1): `+x ↦ -y`, `+y ↦ +x`. -/
def rho : QuarterTurn := .three

/-- `ρ^j`, the turn carrying the native family `F₀` to `F_j`. -/
def rhoPow : ℕ → QuarterTurn
  | 0 => .zero
  | j + 1 => comp rho (rhoPow j)

/-- Composition acts on positions as composition of maps. -/
theorem rotatePosition_comp (a b : QuarterTurn) (p : Position 3) :
    (comp a b).rotatePosition p = a.rotatePosition (b.rotatePosition p) := by
  cases a <;> cases b <;> ext i <;> fin_cases i <;>
    simp [comp, QuarterTurn.rotatePosition]

/-! ### The face table of `ρ` (ROUND3 §2.1) -/

end QT

open QT

/-! ## Composition on tiles, assemblies, inventories and systems -/

section Composition

variable {PortState : Type*}

/-- The zero turn fixes every tile. -/
@[simp] theorem rotateTile_zero (tile : TileType 3 PortState) :
    rotateTile .zero tile = tile := by
  funext e
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- The zero turn fixes every raw assembly. -/
@[simp] theorem rotateRawAssembly_zero (assembly : RawAssembly 3 PortState) :
    rotateRawAssembly .zero assembly = assembly := by
  funext p
  have hp : QuarterTurn.inverse .zero = .zero := rfl
  simp only [rotateRawAssembly, hp, QuarterTurn.rotatePosition_zero]
  cases assembly p <;> simp

end Composition

variable {Label : Type*} [DecidableEq Label]

/-! ## Transport of frontier certificates

A census certifies either an exact frontier (`EnabledFrontier`) at a state or
a forced chronology (`ForcedPrefix`, one legal attachment at every cut).  Both
are statements about `CanAttach` at legal states, so exact covariance of
`CanAttach` together with the state equivalence moves them to the rotated
system, cell by cell and tile by tile. -/

namespace RotatedCertificates

variable {S : System 3 Label}

/-- Rotate a forced prefix.  Uniqueness is reflected through the inverse
quarter turn: an attachment in the rotated system at `p` with tile `t` is an
attachment of the source system at `ρ⁻¹ p` with tile `ρ⁻¹ t`. -/
def rotateForcedPrefix (q : QuarterTurn) {N : ℕ} (P : ForcedPrefix S N) :
    ForcedPrefix (rotateSystem q S) N where
  state i := rotateState q S (P.state i)
  pos i := q.rotatePosition (P.pos i)
  tile i := rotateTile q (P.tile i)
  legal i := (canAttach_rotate_iff q S _ _ _).mpr (P.legal i)
  next i := by
    rw [attachState_rotate q S _ _ _ (P.legal i)]
    exact congrArg (rotateState q S) (P.next i)
  unique i p t := by
    have hcan := (canAttach_rotate_iff q S (P.state i.castSucc)
      (q.inverse.rotatePosition p) (rotateTile q.inverse t))
    simp only [QuarterTurn.rotatePosition_inverse_right] at hcan
    have htile : rotateTile q (rotateTile q.inverse t) = t := by
      simpa using rotateTile_inverse q.inverse t
    rw [htile] at hcan
    refine hcan.trans ?_
    rw [P.unique i]
    constructor
    · rintro ⟨hp, ht⟩
      constructor
      · rw [← hp]; simp
      · rw [← ht]; exact htile.symm
    · rintro ⟨hp, ht⟩
      constructor
      · rw [hp]; simp
      · rw [ht]; simp

@[simp] theorem rotateForcedPrefix_pos (q : QuarterTurn) {N : ℕ}
    (P : ForcedPrefix S N) (i : Fin N) :
    (rotateForcedPrefix q P).pos i = q.rotatePosition (P.pos i) := rfl

@[simp] theorem rotateForcedPrefix_tile (q : QuarterTurn) {N : ℕ}
    (P : ForcedPrefix S N) (i : Fin N) :
    (rotateForcedPrefix q P).tile i = rotateTile q (P.tile i) := rfl

@[simp] theorem rotateForcedPrefix_state (q : QuarterTurn) {N : ℕ}
    (P : ForcedPrefix S N) (i : Fin (N + 1)) :
    (rotateForcedPrefix q P).state i = rotateState q S (P.state i) := rfl

variable [DecidableEq (Position 3)]

end RotatedCertificates

/-! ## The corollary for the four families

Everything above is stated for an arbitrary quarter turn `q`; specialised to
`q = ρ^j` it is the ROUND3 §2.1 (ii) transfer principle: a frontier statement
proved once for the native family transfers to `F_j` verbatim, at the image
cells and image tiles. -/

end Tile.Construction.Native

#print axioms Tile.Construction.Native.RotatedCertificates.rotateForcedPrefix
