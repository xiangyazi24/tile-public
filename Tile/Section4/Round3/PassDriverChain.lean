/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChainData
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation

@[expose] public section


/-!
# Working reset, Q6RET and Q6SEAL are physically forced

After the last Q6SER station (`PassDriverQ6ser`) the stage is one serial
walker (R4 §6.3-6.4; the pinned fixture `z10b_probe_corridor_fixture_n1`):

* the **working reset** (R1 RESET) leaves the final exit `(31, 2, 0)` of the
  last station with the reset head and runs west over every station column,
  reading at each column a guide cell of the working row (`-1, 8, 6`), and at
  column `0` the DRP cell (`-1, 8, 4`), which turns it;
* the **periodic return Q6RET** runs east again, one period per column; a
  period continues while the reset reader of the next column (a cell of the
  reset, `(-1, 19, -1)`) is present, and stops at the column after the last
  station, where the first reset piece left `(0, 18, -1)`;
* **Q6SEAL** runs west over `m` probe columns, reading the seal marks
  (`-3, 18, -16`), and its head turns at the seal west cell (`-2, 18, -15`)
  into the launch LU of PROBE6 at parity `even` in state `pInitial`.

With `n + 2` Q6SER stations (columns `0 … n + 1`, frame of the Q6SER station
of each column) and `m + 1` seal periods, the piece sequence is `full n m`:

`P@n+2, F@n+1, M@n … M@0, HE@1, Q@2 … Q@n+2, TC@n+1, W@n … W@n-m, HS@n-m`,

then the exit `X@n-m`.

## Seams

The seams of the stage are single steps of the chain, each a
kernel-checked route certificate from its local blockers, with a singleton
frontier (no choice between declared alternatives anywhere):

* Q6SER / reset: the chain's first move is the final exit of the Q6SER driver
  (`firstMove_eq_q6ser_exit`);
* reset / Q6RET: the step `M → HE` (`chk_MHE`), turned by the DRP cell;
* Q6RET / Q6SEAL: the steps `Q → TC → W` (`chk_QTC`, `chk_TCW`), stopped by
  the first reset piece's cell `(32, 18, -1)` of column `n + 1`;
* Q6SEAL / PROBE6: the step `HS → X` (`chk_HSX`); the exit is the first move
  of the PROBE6 driver (`exitMove_eq_probe_first`).

## Statement

`chain_forced`: on the Q6SER / PROBE6 stock at temperature one, for **every**
`n m : ℕ`, from any state satisfying `ChainCut` there is one forced prefix
whose placements are exactly the chain, and whose endpoint has exactly one
attachable move: the PROBE6 launch LU `luTile .even pInitial` at
`(32 (n - m) - 1, 18, -13)`.  `exitMove_eq_probe_first` identifies this move with
the first move of the PROBE6 driver (`probeDriver .even`) at the origin
`(32 (n - m), 17, -14)`, and `firstMove_eq_q6ser_exit` identifies the first
move of the chain with the final exit of the Q6SER driver at the origin of
column `n + 1`.

`ChainCut` is the local context: the external blockers (`blockers`: the fork
of the last Q6SER station, the guide cells of columns `1 … n + 2`, the DRP cell
of column `0`, the seal marks of columns `n - m + 1 … n + 1` and the seal west
cell of column `n - m`) are occupied, the chain and its exit are vacant, and the
reset head is the only attachable move.

## Proof

The chain is one route; `route_forcedPrefix_handoff` needs its whole-stock
certificate and the distinctness of its cells.

* `RouteOK` (`chain_routeOK`) is assembled from eleven kernel-checked local
  steps (`PassDriverChainData.chk_*`) translated to their columns and glued by
  `steps_ok`.  A step's blockers are external cells or cells of earlier
  pieces; the reset readers used by Q6RET lie in reset pieces placed long
  before, and are carried through the induction (`stepsM`, `stepsQ`, `stepsW`).
* Distinctness (`chain_fresh`): two templates meet only at column offsets that
  the column ranges of their kinds exclude (`no_clash`), and likewise for the
  blockers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser (tileOf headTile)
open Tile.Section4.Round3.PassDriverProbe (probeDriver luTile)

/-- The port index of the stock. -/
abbrev idx : PortIndex 3 Label := stock.portIndex (N := labelCount)

/-! ## Moves -/

/-- A template entry as a physical move. -/
def dec (e : Entry) : PhysicalMove 3 Label := stock.decode (N := labelCount) (ent e)

/-- The moves of a list of entries. -/
def mv (L : List Entry) : List (PhysicalMove 3 Label) := L.map dec

/-- The cells of a list of moves. -/
def cellsOf (r : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  (r.map Prod.fst).toFinset

/-- The position of a template cell at a column. -/
def cp (c : ℤ) (u : Cell) : Position 3 := cellPos (addCell (col c) u)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem cp_injective (c : ℤ) : Function.Injective (cp c) :=
  fun _ _ h => addCell_injective _ (cellPos_injective h)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem addCell_col (a d : ℤ) : addCell (col a) (col d) = col (a + d) := by
  simp only [addCell, col, add_zero, mul_add]

/-- Moving a template cell between columns. -/
theorem cp_shift (c d x y z x' : ℤ) (h : 32 * c + x = 32 * d + x') :
    cp c (x, y, z) = cp d (x', y, z) := by
  show cellPos (32 * c + x, 0 + y, 0 + z) = cellPos (32 * d + x', 0 + y, 0 + z)
  rw [h]

/-! ## Route certificates: weakening, gluing, translation -/

/-- **Weakening of a route certificate.** -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (PhysicalMove 3 Label)) (occ occ' : Finset (Position 3)),
      RouteOK S idx occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S idx occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (PhysicalMove 3 Label)) (h : PhysicalMove 3 Label)
      (rest : List (PhysicalMove 3 Label)) (occ : Finset (Position 3)),
      RouteOK S idx occ (p ++ [h]) → RouteOK S idx (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S idx occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S idx occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S idx occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S idx occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S idx occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      exact routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)

/-- The remaining route is vacant of the occupied set and has distinct cells. -/
def Fresh (occ : Finset (Position 3)) (r : List (PhysicalMove 3 Label)) : Prop :=
  (r.map Prod.fst).Nodup ∧ ∀ x ∈ r, x.1 ∉ occ

theorem Fresh.next {occ : Finset (Position 3)} {p : List (PhysicalMove 3 Label)}
    {h : PhysicalMove 3 Label} {rest : List (PhysicalMove 3 Label)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

/-- One step: a locally checked piece `p` handing off to `h`, then a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (PhysicalMove 3 Label)} {h : PhysicalMove 3 Label}
    {rest : List (PhysicalMove 3 Label)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S idx loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S idx (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S idx occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

/-- **A kernel-checked template, translated**, is a route certificate from its
translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics labelCount) (v : Cell)
    (blk : List Cell) (L : List Entry)
    (h : stock.rawRouteCheck (blk.map cellPos) (L.map ent) = true) :
    RouteOK S idx ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _
    (Stock.rawRouteCheck_sound S hphysics stock_ok _ _ h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : ((L.map ent).map (stock.decode (N := labelCount))).map
      (translateMove (cellPos v)) = mv (atL v L) := by
    simp only [mv, atL, List.map_map]
    apply List.map_congr_left
    intro e _
    exact (dec_atE v e).symm
  rw [e1, e2] at h1
  exact h1

/-! ## Pieces and the chained route -/

/-- The moves of a piece `(kind, column)`. -/
def pm (x : CKind × ℤ) : List (PhysicalMove 3 Label) := mv (atL (col x.2) (chainTmpl x.1))

/-- The route of a list of pieces. -/
def route : List (CKind × ℤ) → List (PhysicalMove 3 Label)
  | [] => []
  | x :: r => pm x ++ route r

theorem route_append : ∀ a b : List (CKind × ℤ), route (a ++ b) = route a ++ route b
  | [], _ => rfl
  | x :: a, b => by
      show pm x ++ route (a ++ b) = (pm x ++ route a) ++ route b
      rw [route_append a b, List.append_assoc]

theorem route_cons_head (y : CKind × ℤ) (r : List (CKind × ℤ)) :
    route (y :: r) =
      dec (atE (col y.2) (headE y.1)) :: (mv (atL (col y.2) (chainTmpl y.1).tail) ++ route r) := by
  show pm y ++ route r = _
  unfold pm
  conv_lhs => rw [tmpl_cons y.1]
  rfl

theorem mem_pm (k : CKind) (a : ℤ) {u : Cell} (hu : u ∈ cellsK k) :
    cp a u ∈ cellsOf (pm (k, a)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  rw [cellsOf, List.mem_toFinset]
  exact List.mem_map.mpr ⟨dec (atE (col a) e),
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

/-- **The step invariant of a list of pieces** from an occupied set: every
piece is followed by a piece at the column offset `dOf`, passes its local
check, finds its local blockers occupied, and the rest satisfies the invariant
with the piece's cells added; the last piece is a single tile. -/
def Steps : Finset (Position 3) → List (CKind × ℤ) → Prop
  | _, [] => True
  | _, [x] => chainTmpl x.1 = [headE x.1]
  | occ, x :: y :: rest =>
      y.2 = x.2 + dOf x.1 y.1 ∧ stepChk x.1 y.1 = true ∧
        (∀ b ∈ blkOf x.1 y.1, cp x.2 b ∈ occ) ∧
        Steps (occ ∪ cellsOf (pm x)) (y :: rest)

theorem steps_cons2 {occ : Finset (Position 3)} {x y : CKind × ℤ} {rest : List (CKind × ℤ)} :
    Steps occ (x :: y :: rest) ↔
      (y.2 = x.2 + dOf x.1 y.1 ∧ stepChk x.1 y.1 = true ∧
        (∀ b ∈ blkOf x.1 y.1, cp x.2 b ∈ occ) ∧
        Steps (occ ∪ cellsOf (pm x)) (y :: rest)) := Iff.rfl

theorem steps_X {occ : Finset (Position 3)} {c : ℤ} : Steps occ [(.X, c)] := tmpl_X

/-- **The invariant certifies the route.** -/
theorem steps_ok (S : System 3 Label) (hphysics : S.glue = physics labelCount) :
    ∀ (pl : List (CKind × ℤ)) (occ : Finset (Position 3)),
      Fresh occ (route pl) → Steps occ pl → RouteOK S idx occ (route pl)
  | [], _, _, _ => trivial
  | [x], occ, _, h => by
      show RouteOK S idx occ (mv (atL (col x.2) (chainTmpl x.1)) ++ [])
      have h' : chainTmpl x.1 = [headE x.1] := h
      rw [h']
      trivial
  | x :: y :: rest, occ, hF, hs => by
      obtain ⟨hd, hc, hb, hs⟩ := steps_cons2.mp hs
      have hloc := local_at S hphysics (col x.2) (blkOf x.1 y.1) (chainTmpl x.1 ++ [nxRel x.1 y.1]) hc
      have e : mv (atL (col x.2) (chainTmpl x.1 ++ [nxRel x.1 y.1])) =
          pm x ++ [dec (atE (col y.2) (headE y.1))] := by
        simp only [mv, atL, List.map_append, List.map_cons, List.map_nil, pm, nxRel, atE_atE,
          addCell_col, ← hd]
      rw [e] at hloc
      have hr : route (x :: y :: rest) = pm x ++ route (y :: rest) := rfl
      rw [hr, route_cons_head] at hF ⊢
      refine route_step S hF hloc ?_ ?_
      · intro p hp
        simp only [List.mem_toFinset, List.mem_map] at hp
        obtain ⟨b, hb', rfl⟩ := hp
        exact hb b hb'
      · rw [← route_cons_head]
        exact steps_ok S hphysics (y :: rest) _ (by rw [route_cons_head]; exact hF.next) hs

/-! ## The chain -/

/-- The reset pieces `M@i … M@0` and the reset head `HE@1`. -/
def mtail : ℕ → List (CKind × ℤ)
  | 0 => [(.M, 0), (.HE, 1)]
  | i + 1 => (.M, ((i + 1 : ℕ) : ℤ)) :: mtail i

/-- The Q6RET periods `Q@c … Q@c+k` and the terminal `TC@c+k-1`. -/
def qtail : ℤ → ℕ → List (CKind × ℤ)
  | c, 0 => [(.Q, c), (.TC, c - 1)]
  | c, k + 1 => (.Q, c) :: qtail (c + 1) k

/-- The Q6SEAL periods `W@c … W@c-k` and the seal head `HS@c-k`. -/
def wtail : ℤ → ℕ → List (CKind × ℤ)
  | c, 0 => [(.W, c), (.HS, c)]
  | c, k + 1 => (.W, c) :: wtail (c - 1) k

theorem mtail_cons : ∀ i : ℕ, ∃ r, mtail i = (.M, (i : ℤ)) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem qtail_cons (c : ℤ) : ∀ k : ℕ, ∃ r, qtail c k = (.Q, c) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem wtail_cons (c : ℤ) : ∀ k : ℕ, ∃ r, wtail c k = (.W, c) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

/-- **The pieces of the chain** for `n + 2` Q6SER stations and `m + 1` seal
periods, followed by the exit `X@n-m`. -/
def full (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))

/-- **The moves of the chain** (the exit excluded). -/
def walkMoves (n m : ℕ) : List (PhysicalMove 3 Label) :=
  route ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) :: (mtail n ++ (qtail 2 n ++ wtail n m)))

/-- The first move of the chain: the reset head. -/
def firstMove (n : ℕ) : PhysicalMove 3 Label := dec (atE (col ((n : ℤ) + 2)) (headE .P))

/-- The exit of the chain: the PROBE6 launch LU. -/
def exitMove (n m : ℕ) : PhysicalMove 3 Label := dec (atE (col ((n : ℤ) - m)) (headE .X))

theorem route_full (n m : ℕ) : route (full n m) = walkMoves n m ++ [exitMove n m] := by
  have e : full n m = ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
      (mtail n ++ (qtail 2 n ++ wtail n m))) ++ [(.X, (n : ℤ) - m)] := by
    simp [full, List.append_assoc]
  rw [e, route_append]
  rfl

theorem full_head (n m : ℕ) : ∃ rest, route (full n m) = firstMove n :: rest :=
  ⟨_, route_cons_head _ _⟩

/-! ## External blockers -/

/-- The guide cells of columns `1 … k`. -/
def guides : ℕ → List Cell
  | 0 => []
  | k + 1 => addCell (col ((k + 1 : ℕ) : ℤ)) (bCell .guide) :: guides k

/-- The seal marks of columns `top, top - 1, …, top - k + 1`. -/
def marks (top : ℤ) : ℕ → List Cell
  | 0 => []
  | k + 1 => addCell (col (top - k)) (bCell .mark) :: marks top k

/-- **The external blockers of the chain.** -/
def blockers (n m : ℕ) : List Cell :=
  addCell (col ((n : ℤ) + 2)) (bCell .qfork) :: addCell (col 0) (bCell .drp) ::
    addCell (col ((n : ℤ) - m)) (bCell .bw) :: (guides (n + 2) ++ marks ((n : ℤ) + 1) (m + 1))

/-- The occupied set of the cut. -/
def blockerSet (n m : ℕ) : Finset (Position 3) := ((blockers n m).map cellPos).toFinset

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) : cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem guides_mem : ∀ (k j : ℕ), 1 ≤ j → j ≤ k → addCell (col (j : ℤ)) (bCell .guide) ∈ guides k
  | 0, j, h1, h2 => absurd h2 (by omega)
  | k + 1, j, h1, h2 => by
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact List.mem_cons_of_mem _ (guides_mem k j h1 (by omega))
      · obtain rfl : j = k + 1 := by omega
        exact List.mem_cons_self

theorem marks_mem (top : ℤ) : ∀ (k j : ℕ), j < k → addCell (col (top - j)) (bCell .mark) ∈ marks top k
  | 0, _, h => absurd h (by omega)
  | k + 1, j, h => by
      rcases Nat.lt_or_ge j k with h' | h'
      · exact List.mem_cons_of_mem _ (marks_mem top k j h')
      · obtain rfl : j = k := by omega
        exact List.mem_cons_self

theorem guides_inv : ∀ (k : ℕ) (c : Cell), c ∈ guides k →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ c = addCell (col (j : ℤ)) (bCell .guide)
  | 0, _, h => by simp [guides] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := guides_inv k c h
        exact ⟨j, h1, by omega, rfl⟩

theorem marks_inv (top : ℤ) : ∀ (k : ℕ) (c : Cell), c ∈ marks top k →
    ∃ j : ℕ, j < k ∧ c = addCell (col (top - j)) (bCell .mark)
  | 0, _, h => by simp [marks] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := marks_inv top k c h
        exact ⟨j, by omega, rfl⟩

/-- The column range of an external blocker kind. -/
def RB (n m : ℕ) : BKind → ℤ → Prop
  | .qfork, a => a = n + 2
  | .guide, a => 1 ≤ a ∧ a ≤ n + 2
  | .drp, a => a = 0
  | .mark, a => (n : ℤ) - m + 1 ≤ a ∧ a ≤ n + 1
  | .bw, a => a = (n : ℤ) - m

theorem blockers_inv {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    ∃ b a, RB n m b a ∧ c = addCell (col a) (bCell b) := by
  simp only [blockers, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h | h
  · exact ⟨.qfork, _, rfl, rfl⟩
  · exact ⟨.drp, _, rfl, rfl⟩
  · exact ⟨.bw, _, rfl, rfl⟩
  · obtain ⟨j, h1, h2, rfl⟩ := guides_inv _ _ h
    exact ⟨.guide, _, ⟨by omega, by omega⟩, rfl⟩
  · obtain ⟨j, h1, rfl⟩ := marks_inv _ _ _ h
    exact ⟨.mark, _, ⟨by omega, by omega⟩, rfl⟩

/-! ## The route certificate -/

theorem two_blk {occ : Finset (Position 3)} {c : ℤ} {u₁ u₂ : Cell}
    (h₁ : cp c u₁ ∈ occ) (h₂ : cp c u₂ ∈ occ) : ∀ b ∈ [u₁, u₂], cp c b ∈ occ := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h₁
  · exact h₂

theorem one_blk {occ : Finset (Position 3)} {c : ℤ} {u : Cell}
    (h : cp c u ∈ occ) : ∀ b ∈ [u], cp c b ∈ occ := by
  intro b hb
  rw [List.mem_singleton] at hb
  rw [hb]
  exact h

/-- **Q6SEAL**: the periods `W@c … W@c-k`, the head and the exit. -/
theorem stepsW (xc : ℤ) : ∀ (k : ℕ) (c : ℤ) (occ : Finset (Position 3)), xc = c - k →
    cp c (30, 18, -16) ∈ occ →
    (∀ j : ℕ, j < k → cp (c - j) (bCell .mark) ∈ occ) →
    cp (c - k) (bCell .bw) ∈ occ →
    Steps occ (wtail c k ++ [(.X, xc)])
  | 0, c, occ, hx, hprev, _, hbw => by
      show Steps occ ((.W, c) :: (.HS, c) :: [(.X, xc)])
      refine steps_cons2.mpr ⟨by simp only [dOf_WHS] <;> omega, chk_WHS, two_blk (u₁ := (-2, 18, -15)) ?_ hprev, ?_⟩
      · simpa [bCell] using hbw
      refine steps_cons2.mpr ⟨by simp only [dOf_HSX] <;> omega, chk_HSX, one_blk (u := (-2, 18, -16)) ?_, steps_X⟩
      exact Finset.mem_union_right _ (mem_pm .W c mem_seal.2)
  | k + 1, c, occ, hx, hprev, hmark, hbw => by
      obtain ⟨r, hr⟩ := wtail_cons (c - 1) k
      show Steps occ ((.W, c) :: (wtail (c - 1) k ++ [(.X, xc)]))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_WW] <;> omega, chk_WW,
        two_blk (u₁ := (-3, 18, -16)) (by simpa [bCell] using hmark 0 (by omega)) hprev, ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsW xc k (c - 1) _ (by omega) ?_ ?_ ?_
      · rw [cp_shift (c - 1) c 30 18 (-16) (-2) (by ring)]
        exact Finset.mem_union_right _ (mem_pm .W c mem_seal.2)
      · intro j hj
        rw [show c - 1 - (j : ℤ) = c - ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hmark (j + 1) (by omega))
      · rw [show c - 1 - (k : ℤ) = c - ((k + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ hbw

/-- **Q6RET and Q6SEAL**: the periods `Q@c … Q@c+k`, the terminal, the seal. -/
theorem stepsQ (m : ℕ) (w xc : ℤ) : ∀ (k : ℕ) (c : ℤ) (occ : Finset (Position 3)),
    w + 2 = c + k → xc = w - m →
    cp c (-32, 19, -1) ∈ occ →
    (∀ j : ℕ, j < k → cp (c + j) (-1, 19, -1) ∈ occ) →
    cp (c + k) (0, 18, -1) ∈ occ →
    (∀ j : ℕ, j ≤ m → cp (w + 1 - j) (bCell .mark) ∈ occ) →
    cp (w - m) (bCell .bw) ∈ occ →
    Steps occ (qtail c k ++ (wtail w m ++ [(.X, xc)]))
  | 0, c, occ, hw, hx, hprev, _, hF, hmark, hbw => by
      obtain ⟨r, hr⟩ := wtail_cons w m
      show Steps occ ((.Q, c) :: (.TC, c - 1) :: (wtail w m ++ [(.X, xc)]))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_QTC] <;> omega, chk_QTC,
        two_blk (u₁ := (-32, 19, -1)) (u₂ := (0, 18, -1)) hprev (by simpa using hF), ?_⟩
      have hwc : w = c - 2 := by omega
      refine steps_cons2.mpr ⟨by simp only [dOf_TCW] <;> omega, chk_TCW,
        two_blk (u₁ := (-3, 18, -16)) (u₂ := (32, 19, -1)) ?_ ?_, ?_⟩
      · rw [show c - 1 = w + 1 - ((0 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hmark 0 (Nat.zero_le _))
      · rw [cp_shift (c - 1) c 32 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .Q c mem_Q_prev.2)
      rw [← List.cons_append, ← hr]
      refine stepsW xc m w _ hx ?_ ?_ ?_
      · rw [cp_shift w (c - 1) 30 18 (-16) (-2) (by rw [hwc]; ring)]
        exact Finset.mem_union_right _ (mem_pm .TC (c - 1) mem_seal.1)
      · intro j hj
        rw [show w - (j : ℤ) = w + 1 - ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark (j + 1) (by omega)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)
  | k + 1, c, occ, hw, hx, hprev, hM, hF, hmark, hbw => by
      obtain ⟨r, hr⟩ := qtail_cons (c + 1) k
      show Steps occ ((.Q, c) :: (qtail (c + 1) k ++ (wtail w m ++ [(.X, xc)])))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_QQ] <;> omega, chk_QQ,
        two_blk (u₁ := (-32, 19, -1)) (u₂ := (-1, 19, -1)) hprev
          (by simpa using hM 0 (by omega)), ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsQ m w xc k (c + 1) _ (by omega) hx ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift (c + 1) c (-32) 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .Q c mem_Q_prev.2)
      · intro j hj
        rw [show c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hM (j + 1) (by omega))
      · rw [show c + 1 + (k : ℤ) = c + ((k + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ hF
      · intro j hj
        exact Finset.mem_union_left _ (hmark j hj)
      · exact Finset.mem_union_left _ hbw

/-- **The working reset from column `i` down, Q6RET and Q6SEAL.** -/
theorem stepsM (n m : ℕ) : ∀ (i : ℕ) (occ : Finset (Position 3)), i ≤ n →
    cp i (31, 8, 5) ∈ occ →
    (∀ j : ℕ, 1 ≤ j → j ≤ i → cp j (bCell .guide) ∈ occ) →
    cp 0 (bCell .drp) ∈ occ →
    (∀ j : ℕ, i < j → j ≤ n → cp ((j : ℤ) + 1) (-1, 19, -1) ∈ occ) →
    cp ((n : ℤ) + 2) (0, 18, -1) ∈ occ →
    (∀ j : ℕ, j ≤ m → cp ((n : ℤ) + 1 - j) (bCell .mark) ∈ occ) →
    cp ((n : ℤ) - m) (bCell .bw) ∈ occ →
    Steps occ (mtail i ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))
  | 0, occ, _, hprev, _, hdrp, hlong, hFr, hmark, hbw => by
      obtain ⟨r, hr⟩ := qtail_cons 2 n
      show Steps occ ((.M, 0) :: (.HE, 1) :: (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_MHE] <;> omega, chk_MHE,
        two_blk (u₁ := (-1, 8, 4)) (u₂ := (31, 8, 5)) hdrp (by simpa using hprev), ?_⟩
      refine steps_cons2.mpr ⟨by simp only [dOf_HEQ] <;> omega, chk_HEQ,
        two_blk (u₁ := (-33, 8, 5)) (u₂ := (-1, 19, -1)) ?_ ?_, ?_⟩
      · rw [cp_shift 1 0 (-33) 8 5 (-1) (by ring)]
        exact Finset.mem_union_right _ (mem_pm .M 0 mem_fork.2.2)
      · rw [cp_shift 1 0 (-1) 19 (-1) 31 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .M 0 mem_M_reader)
      rw [← List.cons_append, ← hr]
      refine stepsQ m n _ n 2 _ (by ring) rfl ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift 2 1 (-32) 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .HE 1 mem_Q_prev.1)
      · intro j hj
        rw [show (2 : ℤ) + j = ((j + 1 : ℕ) : ℤ) + 1 by omega]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hlong (j + 1) (by omega) (by omega)))
      · rw [show (2 : ℤ) + n = (n : ℤ) + 2 by ring]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hFr)
      · intro j hj
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark j hj))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)
  | i + 1, occ, hi, hprev, hguide, hdrp, hlong, hFr, hmark, hbw => by
      obtain ⟨r, hr⟩ := mtail_cons i
      show Steps occ ((.M, ((i + 1 : ℕ) : ℤ)) ::
        (mtail i ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)]))))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_MM] <;> omega, chk_MM,
        two_blk (u₁ := (-1, 8, 6)) (u₂ := (31, 8, 5)) (hguide (i + 1) (by omega) le_rfl) hprev, ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsM n m i _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift i ((i + 1 : ℕ) : ℤ) 31 8 5 (-1) (by omega)]
        exact Finset.mem_union_right _ (mem_pm .M _ mem_fork.2.2)
      · intro j h1 h2
        exact Finset.mem_union_left _ (hguide j h1 (by omega))
      · exact Finset.mem_union_left _ hdrp
      · intro j h1 h2
        rcases Nat.lt_or_ge (i + 1) j with h | h
        · exact Finset.mem_union_left _ (hlong j h h2)
        · obtain rfl : j = i + 1 := by omega
          rw [cp_shift (((i + 1 : ℕ) : ℤ) + 1) ((i + 1 : ℕ) : ℤ) (-1) 19 (-1) 31 (by ring)]
          exact Finset.mem_union_right _ (mem_pm .M _ mem_M_reader)
      · exact Finset.mem_union_left _ hFr
      · intro j hj
        exact Finset.mem_union_left _ (hmark j hj)
      · exact Finset.mem_union_left _ hbw

/-- **The step invariant of the whole chain** from the external blockers. -/
theorem steps_full (n m : ℕ) : Steps (blockerSet n m) (full n m) := by
  obtain ⟨r, hr⟩ := mtail_cons n
  show Steps _ ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)]))))
  rw [hr, List.cons_append]
  have hguide : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → cp j (bCell .guide) ∈ blockerSet n m := fun j h1 h2 =>
    mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (guides_mem _ j h1 h2)))))
  have hmark : ∀ j : ℕ, j ≤ m → cp ((n : ℤ) + 1 - j) (bCell .mark) ∈ blockerSet n m :=
    fun j hj => mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (marks_mem _ _ j (by omega))))))
  have hqfork : cp ((n : ℤ) + 2) (bCell .qfork) ∈ blockerSet n m :=
    mem_blockerSet List.mem_cons_self
  have hdrp : cp 0 (bCell .drp) ∈ blockerSet n m :=
    mem_blockerSet (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbw : cp ((n : ℤ) - m) (bCell .bw) ∈ blockerSet n m :=
    mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine steps_cons2.mpr ⟨by simp only [dOf_PF] <;> omega, chk_PF,
    two_blk (u₁ := (-1, 1, 0)) (u₂ := (-1, 8, 6)) hqfork ?_, ?_⟩
  · have := hguide (n + 2) (by omega) le_rfl
    push_cast at this
    exact this
  refine steps_cons2.mpr ⟨by simp only [dOf_FM] <;> omega, chk_FM,
    two_blk (u₁ := (-1, 8, 6)) (u₂ := (31, 8, 5)) ?_ ?_, ?_⟩
  · have := hguide (n + 1) (by omega) (by omega)
    push_cast at this
    exact Finset.mem_union_left _ this
  · rw [cp_shift ((n : ℤ) + 1) ((n : ℤ) + 2) 31 8 5 (-1) (by ring)]
    exact Finset.mem_union_right _ (mem_pm .P _ mem_fork.1)
  rw [← List.cons_append, ← hr]
  refine stepsM n m n _ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cp_shift n ((n : ℤ) + 1) 31 8 5 (-1) (by ring)]
    exact Finset.mem_union_right _ (mem_pm .F _ mem_fork.2.1)
  · intro j h1 h2
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hguide j h1 (by omega)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hdrp)
  · intro j h1 h2
    exact absurd h2 (by omega)
  · rw [cp_shift ((n : ℤ) + 2) ((n : ℤ) + 1) 0 18 (-1) 32 (by ring)]
    exact Finset.mem_union_right _ (mem_pm .F _ mem_F_stop)
  · intro j hj
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark j hj))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)

/-! ## Distinct cells -/

/-- The column range of a piece kind in `full n m`. -/
def R (n m : ℕ) : CKind → ℤ → Prop
  | .P, a => a = n + 2
  | .F, a => a = n + 1
  | .M, a => 0 ≤ a ∧ a ≤ n
  | .HE, a => a = 1
  | .Q, a => 2 ≤ a ∧ a ≤ n + 2
  | .TC, a => a = n + 1
  | .W, a => (n : ℤ) - m ≤ a ∧ a ≤ n
  | .HS, a => a = (n : ℤ) - m
  | .X, a => a = (n : ℤ) - m

theorem mem_mtail : ∀ (i : ℕ) (x : CKind × ℤ), x ∈ mtail i →
    (x.1 = .M ∧ 0 ≤ x.2 ∧ x.2 ≤ i) ∨ x = (.HE, 1)
  | 0, x, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr rfl
  | i + 1, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_mtail i x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, h2, by omega⟩
        · exact Or.inr h

theorem mem_qtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ qtail c k →
    (x.1 = .Q ∧ c ≤ x.2 ∧ x.2 ≤ c + k) ∨ x = (.TC, c + k - 1)
  | 0, c, x, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩
      · rcases mem_qtail k (c + 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem mem_wtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ wtail c k →
    (x.1 = .W ∧ c - k ≤ x.2 ∧ x.2 ≤ c) ∨ x = (.HS, c - k)
  | 0, c, x, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, by simp, le_rfl⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_wtail k (c - 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem nodup_mtail : ∀ i : ℕ, (mtail i).Nodup
  | 0 => by decide
  | i + 1 => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_mtail i⟩
      rcases mem_mtail i _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem nodup_qtail : ∀ (k : ℕ) (c : ℤ), (qtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_qtail k (c + 1)⟩
      rcases mem_qtail k (c + 1) _ h with ⟨_, h2, _⟩ | h
      · dsimp only at h2; omega
      · simp at h

theorem nodup_wtail : ∀ (k : ℕ) (c : ℤ), (wtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_wtail k (c - 1)⟩
      rcases mem_wtail k (c - 1) _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem mem_full {n m : ℕ} {x : CKind × ℤ} (h : x ∈ full n m) : R n m x.1 x.2 := by
  simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | h | h | h | rfl
  · exact rfl
  · exact rfl
  · rcases mem_mtail n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · rcases mem_qtail n 2 x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 (by omega)
    · show (2 : ℤ) + n - 1 = n + 1
      ring
  · rcases mem_wtail m n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · exact rfl

theorem nodup_full (n m : ℕ) : (full n m).Nodup := by
  unfold full
  have hM := nodup_mtail n
  have hQ := nodup_qtail n 2
  have hW := nodup_wtail m n
  have kM : ∀ x ∈ mtail n, x.1 = .M ∨ x.1 = .HE := fun x h => by
    rcases mem_mtail n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kQ : ∀ x ∈ qtail 2 n, x.1 = .Q ∨ x.1 = .TC := fun x h => by
    rcases mem_qtail n 2 x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kW : ∀ x ∈ wtail n m, x.1 = .W ∨ x.1 = .HS := fun x h => by
    rcases mem_wtail m n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kX : ∀ x ∈ [((CKind.X, (n : ℤ) - m) : CKind × ℤ)], x.1 = .X := fun x h => by
    rw [List.mem_singleton] at h
    rw [h]
  have kR : ∀ x ∈ mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])),
      x.1 ≠ .P ∧ x.1 ≠ .F := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h | h | h
    · rcases kM x h with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩
    · rcases kQ x h with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩
    · rcases kW x h with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩
    · rw [kX x h]; exact ⟨by decide, by decide⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp at h
    · exact (kR _ h).1 rfl
  · intro h
    exact (kR _ h).2 rfl
  refine List.nodup_append.mpr ⟨hM, List.nodup_append.mpr ⟨hQ, List.nodup_append.mpr
    ⟨hW, List.nodup_singleton _, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb heq
    rw [← heq] at hb
    rcases kW a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · rcases kQ a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kQ a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · rcases kM a ha with e | e <;> rcases kQ a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)

theorem sepX_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepX bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    cp a p ≠ cp b q := by
  intro heq
  have heq' := cellPos_injective heq
  simp only [addCell, col, Prod.mk.injEq] at heq'
  obtain ⟨hx, hy, hz⟩ := heq'
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

/-- **The column ranges exclude every template clash.** -/
theorem no_clash {n m : ℕ} (k k' : CKind) (a b : ℤ) (ha : R n m k a) (hb : R n m k' b) :
    clashB k k' (b - a) = false := by
  cases k <;> cases k' <;> simp only [R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem badT_of {n m : ℕ} {x y : CKind × ℤ} (hx : R n m x.1 x.2) (hy : R n m y.1 y.2)
    (hne : x ≠ y) : badT x.1 y.1 (y.2 - x.2) = true := by
  obtain ⟨k, a⟩ := x
  obtain ⟨k', b⟩ := y
  unfold badT
  rw [no_clash k k' a b hx hy]
  by_cases hk : k = k'
  · subst hk
    have hd : b - a ≠ 0 := fun h => hne (by rw [show b = a by omega])
    rw [decide_eq_false hd]
    simp
  · rw [decide_eq_false hk]
    simp

theorem no_bclash {n m : ℕ} (bk : BKind) (k : CKind) (a b : ℤ) (ha : RB n m bk a)
    (hb : R n m k b) : bclashB bk k (b - a) = false := by
  cases bk <;> cases k <;> simp only [RB, R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

theorem route_nodup : ∀ (pl : List (CKind × ℤ)), pl.Nodup →
    (∀ x ∈ pl, ∀ y ∈ pl, x ≠ y → ∀ p ∈ (pm x).map Prod.fst, p ∉ (pm y).map Prod.fst) →
    ((route pl).map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | x :: r, hnd, hdisj => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.nodup_append]
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
      refine ⟨?_, route_nodup r hr (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)), ?_⟩
      · rw [pm_fst]
        exact (chk_nodup x.1).map (cp_injective x.2)
      · intro p hp q hq hpq
        subst hpq
        obtain ⟨y, hy, hq⟩ := mem_route hq
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
          (by rintro rfl; exact hx hy) p hp hq

/-- **The chain and its exit are fresh for the blocker set.** -/
theorem chain_fresh (n m : ℕ) : Fresh (blockerSet n m) (route (full n m)) := by
  refine ⟨route_nodup _ (nodup_full n m) ?_, ?_⟩
  · intro x hx y hy hne p hp hq
    rw [pm_fst] at hp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    exact sepX_sound (chk_sep x.1 y.1) hu hv (badT_of (mem_full hx) (mem_full hy) hne) hv'.symm
  · intro mvx hmv hmem
    obtain ⟨y, hy, hq⟩ := mem_route (List.mem_map_of_mem (f := Prod.fst) hmv)
    rw [pm_fst] at hq
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    obtain ⟨bk, a, hra, rfl⟩ := blockers_inv hc
    have hbad : (fun d => !(bclashB bk y.1 d)) (y.2 - a) = true := by
      simp [no_bclash bk y.1 a y.2 hra (mem_full hy)]
    exact sepX_sound (chk_bsep bk y.1) List.mem_cons_self hv hbad (hce.trans hv'.symm)

/-- **The whole-stock route certificate of the chain.** -/
theorem chain_routeOK (S : System 3 Label) (hphysics : S.glue = physics labelCount) (n m : ℕ) :
    RouteOK S idx (blockerSet n m) (route (full n m)) :=
  steps_ok S hphysics _ _ (chain_fresh n m) (steps_full n m)

/-! ## The theorem -/

/-- **The entry cut of the chain**: the external blockers are occupied, the
chain and its exit are vacant, and the reset head is the only attachable move. -/
structure ChainCut (S : System 3 Label) (st : S.State) (n m : ℕ) : Prop where
  blocked : ∀ c ∈ blockers n m, ¬ Configuration.Vacant st.1 (cellPos c)
  vacant : ∀ x ∈ walkMoves n m ++ [exitMove n m], Configuration.Vacant st.1 x.1
  frontier : ∃ F : EnabledFrontier S st, F.moves = {firstMove n}

theorem exitMove_eq (n m : ℕ) :
    exitMove n m = (pos (32 * ((n : ℤ) - m) - 1) 18 (-13), tileOf (pLu .even pInitial)) := by
  unfold exitMove
  rw [headE_X]
  show (cellPos (32 * ((n : ℤ) - m) + -1, 0 + 18, 0 + -13), _) = _
  congr 1

/-- **The exit is the PROBE6 launch.**  The exit move of the chain is the first
move (the LU of `pInitial` at parity `even`) of the PROBE6 driver translated to
`(32 (n - m), 17, -14)`. -/
theorem exitMove_eq_probe_first (n m : ℕ) (b : Bool) :
    exitMove n m = translateMove (pos (32 * ((n : ℤ) - m)) 17 (-14))
      ((probeDriver .even).first pInitial b) := by
  rw [exitMove_eq]
  show _ = (Position.translate _ (pos (-1) 1 1), luTile .even pInitial)
  congr 1
  funext i
  fin_cases i <;> simp [pos, Position.translate_apply] <;> ring

/-- **The chain starts at the Q6SER handoff.**  The first move of the chain is
the final exit `(31, 2, 0)` of the Q6SER driver (the working-reset head),
translated to the origin of column `n + 1`, the last station. -/
theorem firstMove_eq_q6ser_exit (n : ℕ) :
    firstMove n = translateMove (pos (32 * ((n : ℤ) + 1)) 0 0) (pos 31 2 0, headTile) := by
  unfold firstMove
  rw [headE_P]
  show (cellPos (32 * ((n : ℤ) + 2) + -1, 0 + 2, 0 + 0), _) =
    (Position.translate _ (pos 31 2 0), _)
  congr 1
  funext i
  fin_cases i <;> simp [cellPos, pos, Position.translate_apply] <;> ring

/-- **Working reset, Q6RET and Q6SEAL are physically forced.**  On the Q6SER /
PROBE6 stock at temperature one, for every number `n + 1` of Q6SER stations
and `m + 1` of seal periods, from any state satisfying `ChainCut` the system
has one forced prefix whose placements are exactly the chain (the working reset
`P, F, M@n … M@0, HE`, the Q6RET periods `Q@2 … Q@n+2` and terminal, the Q6SEAL
periods `W@n … W@n-m` and head), and whose endpoint has exactly one attachable
move: the PROBE6 launch LU of `pInitial` at parity `even`, at
`(32 (n - m) - 1, 18, -13)`. -/
theorem chain_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (st : S.State) (hcut : ChainCut S st n m) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (walkMoves n m).map (Move.toPlacement S) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {(pos (32 * ((n : ℤ) - m) - 1) 18 (-13), tileOf (pLu .even pInitial))} := by
  have hindex : idx.checkB S.tileSet = true := by rw [hstock]; exact portIndex_check
  obtain ⟨F0, hF0⟩ := hcut.frontier
  have hF := chain_fresh n m
  rw [route_full] at hF
  have hcutR : RouteCut S st (blockerSet n m) (walkMoves n m ++ [exitMove n m]) := by
    constructor
    · intro p hp
      rw [blockerSet, List.mem_toFinset] at hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact hcut.blocked c hc
    · exact hcut.vacant
  have hfront : ∀ first rest, walkMoves n m ++ [exitMove n m] = first :: rest →
      F0.moves = {first} := by
    intro first rest heq
    obtain ⟨r, hr⟩ := full_head n m
    rw [route_full, heq] at hr
    rw [hF0, (List.cons.inj hr).1]
  have hok := chain_routeOK S hphysics n m
  rw [route_full] at hok
  obtain ⟨F, h0, hpl, fr, hfr⟩ := route_forcedPrefix_handoff S idx hindex hτ
    (exitMove n m) (walkMoves n m) st F0 (blockerSet n m) hF.1 hcutR hfront hok
  exact ⟨_, F, h0, hpl, fr, by rw [hfr, exitMove_eq]⟩

end Tile.Section4.Round3.PassDriverChain

#print axioms Tile.Section4.Round3.PassDriverChain.chain_forced
#print axioms Tile.Section4.Round3.PassDriverChain.exitMove_eq_probe_first
#print axioms Tile.Section4.Round3.PassDriverChain.firstMove_eq_q6ser_exit
