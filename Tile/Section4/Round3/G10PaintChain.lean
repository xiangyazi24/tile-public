/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.U4.R5Platform

@[expose] public section


/-!
# G10 paint: generic bond-chain transport

The G10 slot runs need, for each nonempty OUT slot, that every placement after
the first bonds with positive native (`R5Platform.glue`) strength to the
placement just before it (`BondChain`, the shape of
`ReturnBonds.BondChain`), and that the first placement bonds to the end
of the previous slot.

The per-location paints are source generator tiles proved to form `GoodRoute`s
in reference systems with symbolic labels (`R5Lift1J.globSys`,
`R5Lift1RouteJ.routeSys`, `R5OutBtermLiftJ.refSys`).  This module factors the
transport used by `ReturnBonds.keyed_chain_of_good` into a reusable
`MoveMap`: a cell map, a direction map and a tile map that preserve lattice
adjacency and positive bonds.  Relabelling (any label map into `String`),
quarter turns and translations are move maps, and move maps compose, so the
installed frame of a chain leg (`R5ChainTemplatesGen.legFrame`: a quarter turn
`ρ^f` and a base translation, tiles rendered by `fTile`) is a move map.

* `goodRoute_bondChain`: a good route of any reference system, pushed through a
  move map, is a bond chain;
* `BondChain.append_of_seam`: chains glue along a bonded seam;
* `BondChain.flatMap`: a list of blocks, each a chain, consecutive blocks bonded
  at their seam, concatenates to a chain.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.R5OutBtermLiftJ (GoodStep GoodRoute)

/-- A physical move of the native platform: a cell and a `String`-glued tile. -/
abbrev SMove := PhysicalMove 3 String

/-- `b` sits on a lattice neighbour of `a` and the two facing native glues are
one positive-strength identity. -/
def Bonds (a b : SMove) : Prop :=
  ∃ e : Direction 3, nbr a.1 e = b.1 ∧
    0 < bondStrength R5Platform.glue.interactionLaw a.2 b.2 e

/-- **A bond chain**: every move after the first bonds, with positive native
strength, to the move placed just before it (the shape of
`ReturnBonds.BondChain`). -/
def BondChain : List SMove → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Bonds a b ∧ BondChain (b :: rest)

theorem bondChain_nil : BondChain [] := trivial

theorem bondChain_single (a : SMove) : BondChain [a] := trivial

theorem bondChain_cons_cons (a b : SMove) (rest : List SMove) :
    BondChain (a :: b :: rest) ↔ Bonds a b ∧ BondChain (b :: rest) := Iff.rfl

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

/-- The suffix of a chain is a chain. -/
theorem BondChain.of_append_right : ∀ (xs ys : List SMove), BondChain (xs ++ ys) → BondChain ys
  | [], _, h => h
  | [_], ys, h => by
      cases ys with
      | nil => trivial
      | cons b B => exact h.2
  | a :: b :: rest, ys, h => BondChain.of_append_right (b :: rest) ys h.2

/-- **Chains glue along a bonded seam.** -/
theorem BondChain.append_of_seam : ∀ (xs ys : List SMove), BondChain xs → BondChain ys →
    (∀ a b, xs.getLast? = some a → ys.head? = some b → Bonds a b) → BondChain (xs ++ ys)
  | [], ys, _, hy, _ => hy
  | [a], ys, _, hy, hs => by
      cases ys with
      | nil => trivial
      | cons b B => exact ⟨hs a b rfl rfl, hy⟩
  | a :: a' :: rest, ys, hx, hy, hs =>
      ⟨hx.1, BondChain.append_of_seam (a' :: rest) ys hx.2 hy
        (fun x y hx' hy' => hs x y (by rw [List.getLast?_cons_cons]; exact hx') hy')⟩

/-- **Blocks concatenate to a chain** when each block is a chain and each
block's last move bonds to the next block's first move. -/
theorem BondChain.flatMap {α : Type} (f : α → List SMove) :
    ∀ (L : List α), (∀ i ∈ L, BondChain (f i)) →
      (∀ (i j : α) (L1 L2 : List α), L = L1 ++ i :: j :: L2 →
        ∀ a b, (f i).getLast? = some a → (f j).head? = some b → Bonds a b) →
      (∀ (i j : α) (L1 L2 : List α), L = L1 ++ i :: j :: L2 → f j ≠ []) →
      BondChain (L.flatMap f)
  | [], _, _, _ => trivial
  | [i], hc, _, _ => by simpa using hc i (by simp)
  | i :: j :: L, hc, hs, hne => by
      rw [List.flatMap_cons]
      refine BondChain.append_of_seam _ _ (hc i (by simp)) ?_ ?_
      · exact BondChain.flatMap f (j :: L) (fun x hx => hc x (by simp [hx]))
          (fun x y L1 L2 h => hs x y (i :: L1) L2 (by rw [h]; rfl))
          (fun x y L1 L2 h => hne x y (i :: L1) L2 (by rw [h]; rfl))
      · intro a b ha hb
        have hj : (f j).head? = some b := by
          rw [List.flatMap_cons, List.head?_append] at hb
          cases hfj : (f j).head? with
          | none => exact absurd hfj (by
              intro h0
              exact hne i j [] L rfl (List.head?_eq_none_iff.mp h0))
          | some c =>
              rw [hfj] at hb
              simpa using hb
        exact hs i j [] L rfl a b ha hj


/-- The last move of a chain `X ++ [m]` bonds to `m`. -/
theorem BondChain.last_bonds (m : SMove) : ∀ (xs : List SMove) (a : SMove),
    BondChain (xs ++ [m]) → xs.getLast? = some a → Bonds a m
  | [], _, _, h => by cases h
  | [x], a, h, ha => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      exact h.1
  | x :: y :: rest, a, h, ha => by
      rw [List.getLast?_cons_cons] at ha
      exact BondChain.last_bonds m (y :: rest) a h.2 ha

/-- Replacing the second move by one at the same cell showing the same labels on
every nonblank face keeps a bond. -/
theorem Bonds.replace_right {a b b' : SMove} (h : Bonds a b) (hpos : b'.1 = b.1)
    (hface : ∀ (e : Direction 3) (l : String), b.2 e = some l → b'.2 e = some l) : Bonds a b' := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, by rw [he, hpos], ?_⟩
  change 0 < R5Platform.glue.bond (a.2 e) (b'.2 e.opposite)
  change 0 < R5Platform.glue.bond (a.2 e) (b.2 e.opposite) at hb
  obtain ⟨l, ha, hbl, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  rw [ha, hface e.opposite l hbl]
  simp [GluePhysics.bond, R5Platform.glue]

/-- Replacing the first move by one at the same cell showing the same labels on
every nonblank face keeps a bond. -/
theorem Bonds.replace_left {a a' b : SMove} (h : Bonds a b) (hpos : a'.1 = a.1)
    (hface : ∀ (e : Direction 3) (l : String), a.2 e = some l → a'.2 e = some l) : Bonds a' b := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, by rw [hpos, he], ?_⟩
  change 0 < R5Platform.glue.bond (a'.2 e) (b.2 e.opposite)
  change 0 < R5Platform.glue.bond (a.2 e) (b.2 e.opposite) at hb
  obtain ⟨l, ha, hbl, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  rw [hbl, hface e l ha]
  simp [GluePhysics.bond, R5Platform.glue]

/-! ## Move maps -/

/-- **A move map** into the native platform: a cell map and a direction map
that commute with lattice stepping, and a tile map carrying positive bonds of
the source glue `G` to positive native bonds on the mapped direction. -/
structure MoveMap {L : Type} [DecidableEq L] (G : GluePhysics L) where
  pos : Position 3 → Position 3
  dir : Direction 3 → Direction 3
  tile : PhysicalTile 3 L → PhysicalTile 3 String
  nbr_eq : ∀ (q : Position 3) (e : Direction 3), pos (nbr q e) = nbr (pos q) (dir e)
  bond_pos : ∀ (a b : PhysicalTile 3 L) (e : Direction 3),
    0 < bondStrength G.interactionLaw a b e →
      0 < bondStrength R5Platform.glue.interactionLaw (tile a) (tile b) (dir e)

namespace MoveMap

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- The image of a move. -/
def apply (F : MoveMap G) (m : PhysicalMove 3 L) : SMove := (F.pos m.1, F.tile m.2)

@[simp] theorem apply_fst (F : MoveMap G) (m : PhysicalMove 3 L) : (F.apply m).1 = F.pos m.1 := rfl
@[simp] theorem apply_snd (F : MoveMap G) (m : PhysicalMove 3 L) : (F.apply m).2 = F.tile m.2 := rfl

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

/-- Move maps compose: a native-to-native map after a source map. -/
def comp (F : MoveMap R5Platform.glue) (H : MoveMap G) : MoveMap G where
  pos := F.pos ∘ H.pos
  dir := F.dir ∘ H.dir
  tile := F.tile ∘ H.tile
  nbr_eq := fun q e => by
    simp only [Function.comp]
    rw [H.nbr_eq, F.nbr_eq]
  bond_pos := fun a b e h => F.bond_pos _ _ _ (H.bond_pos a b e h)

@[simp] theorem comp_apply (F : MoveMap R5Platform.glue) (H : MoveMap G) (m : PhysicalMove 3 L) :
    (F.comp H).apply m = F.apply (H.apply m) := rfl

/-- **Relabelling** by any label map into `String` (cells and directions fixed):
a positive bond is one shared label, which stays shared. -/
def relabel (g : L → String) : MoveMap G where
  pos := id
  dir := id
  tile := GlueLift.liftTile g
  nbr_eq := fun _ _ => rfl
  bond_pos := fun a b e h => by
    change 0 < G.bond (a e) (b e.opposite) at h
    change 0 < R5Platform.glue.bond ((a e).map g) ((b e.opposite).map g)
    obtain ⟨l, ha, hb, -⟩ := (GluePhysics.bond_pos_iff G _ _).mp h
    rw [ha, hb]
    simp [GluePhysics.bond, R5Platform.glue]

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

/-- **A quarter turn** of cells, directions and tiles. -/
def rotate (q : QuarterTurn) : MoveMap R5Platform.glue where
  pos := q.rotatePosition
  dir := q.rotateDirection
  tile := Tile.ATAM.rotateTile q
  nbr_eq := fun p e => by
    change q.rotatePosition (Position.translate e.step p) =
      Position.translate (q.rotateDirection e).step (q.rotatePosition p)
    exact q.rotate_step p e
  bond_pos := fun a b e h => by
    change 0 < R5Platform.glue.bond (Tile.ATAM.rotateTile q a (q.rotateDirection e))
      (Tile.ATAM.rotateTile q b (q.rotateDirection e).opposite)
    rw [← q.rotateDirection_opposite e, rotateTile_apply_rotate, rotateTile_apply_rotate]
    exact h

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

/-- **A translation** of cells. -/
def translate (v : Position 3) : MoveMap R5Platform.glue where
  pos := Position.translate v
  dir := id
  tile := id
  nbr_eq := fun q e => (route_nbr_translate v q e).symm
  bond_pos := fun _ _ _ h => h

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end MoveMap


/-- A native move map carries bonds. -/
theorem MoveMap.bonds_native (F : MoveMap R5Platform.glue) {a b : SMove} (h : Bonds a b) :
    Bonds (F.apply a) (F.apply b) := by
  obtain ⟨e, he, hb⟩ := h
  exact F.bonds a b e he hb

/-- **A native move map carries chains.** -/
theorem BondChain.map (F : MoveMap R5Platform.glue) :
    ∀ (ms : List SMove), BondChain ms → BondChain (ms.map F.apply)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨F.bonds_native h.1, BondChain.map F (b :: rest) h.2⟩

/-! ## Good routes are chains, through any move map -/

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

/-- A good step of a reference system is a positive bond of its glue. -/
theorem goodStep_bond {B : Finset (Position 3)} {pred : Position 3} {a b : PhysicalMove 3 L}
    (h : GoodStep S B pred a b) :
    ∃ e : Direction 3, nbr a.1 e = b.1 ∧ 0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨e, hpos, hrecv, -⟩ := h
  refine ⟨e, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 e := by
    rw [hrecv]; exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- **A good route of a reference system is a bond chain through any move map.** -/
theorem goodRoute_bondChain (F : MoveMap S.glue) {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → BondChain (ms.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
      obtain ⟨e, hpos, hb⟩ := goodStep_bond S h.1
      exact ⟨F.bonds a b e hpos hb, goodRoute_bondChain F a.1 (b :: rest) h.2⟩

end Good

/-! ## Placement lists -/

/-- The moves of a placement list of a `String` system. -/
def movesOf (U : System 3 String) (P : List U.Placement) : List SMove :=
  P.map fun pl => (pl.position, pl.tile)

theorem movesOf_append (U : System 3 String) (P Q : List U.Placement) :
    movesOf U (P ++ Q) = movesOf U P ++ movesOf U Q := List.map_append ..

theorem movesOf_toPlacement (U : System 3 String) (ms : List SMove) :
    movesOf U (ms.map (Move.toPlacement U)) = ms := by
  simp [movesOf, List.map_map, Function.comp_def]

end Tile.Section4.Round3.G10PaintChain

#print axioms Tile.Section4.Round3.G10PaintChain.bondChain_index
#print axioms Tile.Section4.Round3.G10PaintChain.BondChain.append_of_seam
#print axioms Tile.Section4.Round3.G10PaintChain.BondChain.flatMap
#print axioms Tile.Section4.Round3.G10PaintChain.goodRoute_bondChain
#print axioms Tile.Section4.Round3.G10PaintChain.BondChain.map
#print axioms Tile.Section4.Round3.G10PaintChain.BondChain.last_bonds
#print axioms Tile.Section4.Round3.G10PaintChain.Bonds.replace_right
#print axioms Tile.Section4.Round3.G10PaintChain.MoveMap.relabel
#print axioms Tile.Section4.Round3.G10PaintChain.MoveMap.rotate
