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

namespace Tile
namespace Section4
namespace Round3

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

/-- Four quarter turns are the identity, so `F_{j+4} = F_j`. -/
theorem rhoPow_add_four (j : ℕ) : rhoPow (j + 4) = rhoPow j := by
  simp only [rhoPow]
  cases rhoPow j <;> rfl

/-- The inverse of a composite is the reversed composite of inverses. -/
theorem inverse_comp (a b : QuarterTurn) :
    (comp a b).inverse = comp b.inverse a.inverse := by
  cases a <;> cases b <;> rfl

/-- Composition acts on positions as composition of maps. -/
theorem rotatePosition_comp (a b : QuarterTurn) (p : Position 3) :
    (comp a b).rotatePosition p = a.rotatePosition (b.rotatePosition p) := by
  cases a <;> cases b <;> ext i <;> fin_cases i <;>
    simp [comp, QuarterTurn.rotatePosition]

/-- Composition acts on oriented face directions as composition of maps. -/
theorem rotateDirection_comp (a b : QuarterTurn) (e : Direction 3) :
    (comp a b).rotateDirection e = a.rotateDirection (b.rotateDirection e) := by
  rcases e with ⟨axis, sign⟩
  cases a <;> cases b <;> fin_cases axis <;> cases sign <;>
    simp [comp, QuarterTurn.rotateDirection, QuarterTurn.rotateAxis,
      QuarterTurn.rotateSign, AxisSign.opposite]

/-! ### The face table of `ρ` (ROUND3 §2.1) -/

/-- `ρ` sends the `+x` face to the `-y` face. -/
theorem rho_rotateDirection_xp :
    rho.rotateDirection ⟨0, .positive⟩ = ⟨1, .negative⟩ := by decide
/-- `ρ` sends the `+y` face to the `+x` face. -/
theorem rho_rotateDirection_yp :
    rho.rotateDirection ⟨1, .positive⟩ = ⟨0, .positive⟩ := by decide
/-- `ρ` sends the `-x` face to the `+y` face. -/
theorem rho_rotateDirection_xm :
    rho.rotateDirection ⟨0, .negative⟩ = ⟨1, .positive⟩ := by decide
/-- `ρ` sends the `-y` face to the `-x` face. -/
theorem rho_rotateDirection_ym :
    rho.rotateDirection ⟨1, .negative⟩ = ⟨0, .negative⟩ := by decide
/-- `ρ` fixes both `z` faces. -/
theorem rho_rotateDirection_z (s : AxisSign) :
    rho.rotateDirection ⟨2, s⟩ = ⟨2, s⟩ := by cases s <;> decide

/-- The glue a source tile shows on face `e` is shown by its `ρ`-image on
face `ρ e`; e.g. the `xp` glue of an `F₀` tile is the `ym` glue of its
`F₁` copy. -/
theorem rotateTile_rho_face {PortState : Type*} (tile : TileType 3 PortState)
    (e : Direction 3) :
    rotateTile rho tile (rho.rotateDirection e) = tile e :=
  rotateTile_apply_rotate rho tile e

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

/-- Tile rotation is an action: rotating by `comp a b` is rotating by `b`,
then by `a`. -/
theorem rotateTile_comp (a b : QuarterTurn) (tile : TileType 3 PortState) :
    rotateTile (comp a b) tile = rotateTile a (rotateTile b tile) := by
  funext e
  simp only [rotateTile, inverse_comp, rotateDirection_comp]

/-- Assembly rotation is an action of the quarter-turn group. -/
theorem rotateRawAssembly_comp (a b : QuarterTurn)
    (assembly : RawAssembly 3 PortState) :
    rotateRawAssembly (comp a b) assembly =
      rotateRawAssembly a (rotateRawAssembly b assembly) := by
  funext p
  simp only [rotateRawAssembly, inverse_comp, rotatePosition_comp,
    Option.map_map]
  congr 1
  funext tile
  exact rotateTile_comp a b tile

/-- Inventory rotation is an action of the quarter-turn group. -/
theorem rotateTileSet_comp [DecidableEq PortState] (a b : QuarterTurn)
    (inventory : Finset (TileType 3 PortState)) :
    rotateTileSet (comp a b) inventory =
      rotateTileSet a (rotateTileSet b inventory) := by
  ext tile
  simp only [rotateTileSet, Finset.mem_map, rotateTileEmbedding,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨source, hsource, rfl⟩
    exact ⟨rotateTile b source, ⟨source, hsource, rfl⟩,
      (rotateTile_comp a b source).symm⟩
  · rintro ⟨mid, ⟨source, hsource, rfl⟩, rfl⟩
    exact ⟨source, hsource, rotateTile_comp a b source⟩

/-- **Stock generator (ROUND3 §2.1 (i)).**  The family `F_j` obtained by
applying `ρ^j` to the native inventory is the `j`-fold iterate of the
one-quarter-turn generator: `F_{j} = ρ(F_{j-1})`. -/
theorem rotateTileSet_rhoPow [DecidableEq PortState] (j : ℕ)
    (inventory : Finset (TileType 3 PortState)) :
    rotateTileSet (rhoPow j) inventory =
      (rotateTileSet rho)^[j] inventory := by
  induction j with
  | zero =>
      ext tile
      simp [rhoPow, rotateTileSet, rotateTileEmbedding, Finset.mem_map]
  | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact rotateTileSet_comp rho (rhoPow j) inventory

end Composition

variable {Label : Type*} [DecidableEq Label]

/-- Two systems with the same glue, inventory, seed and temperature are
equal; the remaining fields are propositions. -/
theorem system_ext {S T : System 3 Label} (hg : S.glue = T.glue)
    (ht : S.tileSet = T.tileSet) (hs : S.seed = T.seed)
    (hθ : S.temperature = T.temperature) : S = T := by
  cases S
  cases T
  simp only at hg ht hs hθ
  subst hg ht hs hθ
  rfl

/-- System rotation is an action of the quarter-turn group: the inventory and
the seed are the only moving parts, and both compose. -/
theorem rotateSystem_comp (a b : QuarterTurn) (S : System 3 Label) :
    rotateSystem (comp a b) S = rotateSystem a (rotateSystem b S) :=
  system_ext rfl (rotateTileSet_comp a b S.tileSet)
    (rotateRawAssembly_comp a b S.seed) rfl

/-- **The families as systems.**  `F_j = ρ^j(F₀)`: rotating the native
system by `rhoPow j` is the `j`-fold iterate of one quarter turn. -/
theorem rotateSystem_rhoPow (j : ℕ) (S : System 3 Label) :
    rotateSystem (rhoPow j) S = (rotateSystem rho)^[j] S := by
  induction j with
  | zero =>
      exact system_ext rfl
        (by simpa using rotateTileSet_rhoPow (PortState := GluePort Label) 0 S.tileSet)
        (rotateRawAssembly_zero S.seed) rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact rotateSystem_comp rho (rhoPow j) S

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

/-- Rotate an exact frontier: the rotated system's attachments at the rotated
state are exactly the rotated source attachments. -/
def rotateEnabledFrontier (q : QuarterTurn) {state : S.State}
    (frontier : EnabledFrontier S state) :
    EnabledFrontier (rotateSystem q S) (rotateState q S state) where
  moves := frontier.moves.image fun move =>
    (q.rotatePosition move.1, rotateTile q move.2)
  exact := by
    intro p t
    constructor
    · intro hmem
      obtain ⟨⟨p₀, t₀⟩, hmove, heq⟩ := Finset.mem_image.mp hmem
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact (canAttach_rotate_iff q S state p₀ t₀).mpr
        ((frontier.exact p₀ t₀).mp hmove)
    · intro htarget
      have hcan := (canAttach_rotate_iff q S state
        (q.inverse.rotatePosition p) (rotateTile q.inverse t))
      have htile : rotateTile q (rotateTile q.inverse t) = t := by
        simpa using rotateTile_inverse q.inverse t
      simp only [QuarterTurn.rotatePosition_inverse_right, htile] at hcan
      apply Finset.mem_image.mpr
      refine ⟨(q.inverse.rotatePosition p, rotateTile q.inverse t),
        (frontier.exact _ _).mpr (hcan.mp htarget), ?_⟩
      simp [htile]

/-- A singleton exact frontier (a forced cut) stays a singleton, at the
rotated cell with the rotated tile. -/
theorem rotateEnabledFrontier_moves_singleton (q : QuarterTurn)
    {state : S.State} (frontier : EnabledFrontier S state)
    (p : Position 3) (t : TileType 3 (GluePort Label))
    (hmoves : frontier.moves = {(p, t)}) :
    (rotateEnabledFrontier q frontier).moves =
      {(q.rotatePosition p, rotateTile q t)} := by
  simp [rotateEnabledFrontier, hmoves]

/-- An empty exact frontier (a terminal cut) stays empty. -/
theorem rotateEnabledFrontier_moves_empty (q : QuarterTurn)
    {state : S.State} (frontier : EnabledFrontier S state)
    (hmoves : frontier.moves = ∅) :
    (rotateEnabledFrontier q frontier).moves = ∅ := by
  simp [rotateEnabledFrontier, hmoves]

end RotatedCertificates

/-- Terminality is exactly invariant under a quarter turn. -/
theorem terminal_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (state : S.State) :
    (rotateSystem q S).Terminal (rotateState q S state) ↔ S.Terminal state := by
  show (∀ next, ¬ (rotateSystem q S).OneStep (rotateState q S state) next) ↔
    ∀ next, ¬ S.OneStep state next
  constructor
  · intro hrot next hstep
    exact hrot (rotateState q S next) ((oneStep_rotate_iff q S _ _).mpr hstep)
  · intro hsrc next hstep
    apply hsrc (unrotateState q S next)
    have := (oneStep_rotate_iff q S state (unrotateState q S next)).mp
    simp only [rotateState_unrotateState] at this
    exact this hstep

/-- Producibility from the anchored seed is exactly invariant under a quarter
turn (the rotated seed is the seed of the rotated system). -/
theorem producible_rotate_iff (q : QuarterTurn) (S : System 3 Label)
    (state : S.State) :
    (rotateSystem q S).Producible (rotateState q S state) ↔ S.Producible state := by
  unfold System.Producible
  rw [← rotateState_seedState q S]
  exact produces_rotate_iff q S _ _

/-! ## The corollary for the four families

Everything above is stated for an arbitrary quarter turn `q`; specialised to
`q = ρ^j` it is the ROUND3 §2.1 (ii) transfer principle: a frontier statement
proved once for the native family transfers to `F_j` verbatim, at the image
cells and image tiles. -/

/-- **Forced prefixes of `F₀` are forced prefixes of `F_j = ρ^j(F₀)`.**
For every `j`, a forced chronology of length `N` of the native system gives a
forced chronology of the same length of the `j`-th family, whose `i`-th
placement is the `ρ^j`-image of the native `i`-th placement. -/
def ForcedPrefix.toFamily {S : System 3 Label} (j : ℕ) {N : ℕ}
    (P : ForcedPrefix S N) : ForcedPrefix (rotateSystem (rhoPow j) S) N :=
  RotatedCertificates.rotateForcedPrefix (rhoPow j) P

/-- **Exact frontiers of `F₀` are exact frontiers of `F_j`.** -/
def EnabledFrontier.toFamily [DecidableEq (Position 3)] {S : System 3 Label}
    (j : ℕ) {state : S.State} (frontier : EnabledFrontier S state) :
    EnabledFrontier (rotateSystem (rhoPow j) S) (rotateState (rhoPow j) S state) :=
  RotatedCertificates.rotateEnabledFrontier (rhoPow j) frontier

/-- **Headline (ROUND3 §10.2 item 6).**  For every `j`, `CanAttach`, one-step
growth, production and terminality of the family `F_j = ρ^j(F₀)` (whose
system is the `j`-fold iterate of one quarter turn) at the image of a state
are exactly those of the native family at the state, with cells and tiles
moved by `ρ^j`. -/
theorem family_equivariance (S : System 3 Label) (j : ℕ) :
    rotateSystem (rhoPow j) S = (rotateSystem rho)^[j] S ∧
    (∀ (st : S.State) p t,
      (rotateSystem (rhoPow j) S).CanAttach (rotateState (rhoPow j) S st)
          ((rhoPow j).rotatePosition p) (rotateTile (rhoPow j) t) ↔
        S.CanAttach st p t) ∧
    (∀ st st' : S.State,
      (rotateSystem (rhoPow j) S).OneStep (rotateState (rhoPow j) S st)
          (rotateState (rhoPow j) S st') ↔ S.OneStep st st') ∧
    (∀ st st' : S.State,
      (rotateSystem (rhoPow j) S).Produces (rotateState (rhoPow j) S st)
          (rotateState (rhoPow j) S st') ↔ S.Produces st st') ∧
    (∀ st : S.State,
      (rotateSystem (rhoPow j) S).Terminal (rotateState (rhoPow j) S st) ↔
        S.Terminal st) :=
  ⟨rotateSystem_rhoPow j S,
    fun st p t => canAttach_rotate_iff _ S st p t,
    fun st st' => oneStep_rotate_iff _ S st st',
    fun st st' => produces_rotate_iff _ S st st',
    fun st => terminal_rotate_iff _ S st⟩

end Round3
end Section4
end Tile

#print axioms Tile.Section4.Round3.rotateTileSet_rhoPow
#print axioms Tile.Section4.Round3.rotateSystem_rhoPow
#print axioms Tile.Section4.Round3.RotatedCertificates.rotateForcedPrefix
#print axioms Tile.Section4.Round3.RotatedCertificates.rotateEnabledFrontier
#print axioms Tile.Section4.Round3.RotatedCertificates.rotateEnabledFrontier_moves_singleton
#print axioms Tile.Section4.Round3.ForcedPrefix.toFamily
#print axioms Tile.Section4.Round3.EnabledFrontier.toFamily
#print axioms Tile.Section4.Round3.terminal_rotate_iff
#print axioms Tile.Section4.Round3.producible_rotate_iff
#print axioms Tile.Section4.Round3.family_equivariance
