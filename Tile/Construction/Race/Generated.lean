/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED R5 CENTRE-COMPETITION DATA. DO NOT EDIT BY HAND. -/
/- Generator: .tilecc/rebuild/tables/gen_round5_race_lean.py -/
module
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate

public section


set_option autoImplicit false
set_option linter.style.longLine false

/-!
# R5 centre competition: stock, side pieces and demo seed

The four sides of the R5 centre competition (R5.md 1.4 and 6.5, adopted
margin-17 geometry of `design-round5/G1/apex_shift17.py`): side `j` is the
quarter-turn image `(x, y) ↦ (y, -x)` applied `j` times to the native S side,
with every label tagged by `j` (R5.md 6.4).  The centre is `(0, 0, -14)`.  Per
side and terminal parity:

* `seed j b`: the demo seed piece (fixture scaffold, anchor, the actual
  `R1_DECISION_FORK` of the terminal PROBE6 pass of parity `b`);
* `bridge j b`: the 55 `R5_APEX39` tiles;
* `claim j b`: the side's `WIN_CLAIM` at the centre (the same for both parities);
* `ret j b`: the 92 `RET_START` tiles and the first `RET_AIN` tile.

`hub` joins the four seed pieces at `(0, 0, -20)`.

Nothing here is a table.  The native side (side `0`) is built in `Native` from
its rule: typed labels (`Native.Lbl`) coded by spelling, the polylines of the
margin-17 geometry, the serial-chain rule (`Native.chain`), the fork's three
exits, the claim and the route-A entry.  `sideRow`, `sideEntry` and `sideDir`
build the other three sides, the stock (1081 types over 1088 labels: the hub row,
then the 270 native rows turned `j` times for `j = 0, 1, 2, 3`) and the
spanning tree.  The generator checks the rule against the design build label by
label, piece by piece and row by row, and replays, for each of the 16 parity
assignments and each of the four winners, a round-robin race against the whole
stock with the exact frontier at every cut (20032 cuts in all); the Lean proof
does not rely on it.
-/

namespace Tile.Construction.Race.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

abbrev Label := Fin 1088
abbrev PhysicalTile := TileType 3 (GluePort Label)
def xm : Direction 3 := ⟨0, .negative⟩
def xp : Direction 3 := ⟨0, .positive⟩
def ym : Direction 3 := ⟨1, .negative⟩
def yp : Direction 3 := ⟨1, .positive⟩
def zm : Direction 3 := ⟨2, .negative⟩
def zp : Direction 3 := ⟨2, .positive⟩
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- Six face codes of a stock row (`0` blank, `c + 1` label `c`). -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

/-- The number of rows of one side. -/
abbrev sideCount : Nat := 270

/-- A piece entry: cell `(x, y, z)` and stock row. -/
abbrev Entry := ℤ × ℤ × ℤ × ℕ

/-! ## The native side from its rule -/

namespace Native

/-- A cell `(x, y, z)`. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The labels of the native side (all tagged `#side0`), by role; `p` is the terminal parity
(`false` = e, `true` = o). -/
inductive Lbl where
  /-- `R5-race:seed-link[k]`, `k < 63`: the seed scaffold. -/
  | link (k : Nat)
  /-- `R5-centre-port`: published by the last bridge tile, read by the claim. -/
  | centrePort
  /-- `R5-apex39` edge `k < 54` of parity `p`: the bridge chain. -/
  | edge (p : Bool) (k : Nat)
  /-- The fork's guide input (`guide-fork[p, PROBE6.DONE…]`), read by the seed anchor. -/
  | guideFork (p : Bool)
  /-- The fork's `north17` exit (no receiver in this stock). -/
  | north (p : Bool)
  /-- The fork's terminal reset start: the bridge's input. -/
  | resetStart (p : Bool)
  /-- `RET_AIN` edge `0`. -/
  | ain0
  /-- `RET_START` edge `k < 91`. -/
  | start (k : Nat)
  /-- The route-A entry, published by the last `RET_START` tile. -/
  | aEntry
  /-- `win-climb`: the claim's exit and the return's input. -/
  | winClimb

/-- The decimal digits of `n`, most significant first, put before `acc` (enough `fuel`: `n + 1`). -/
def digitsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n < 10 then n :: acc else digitsAux fuel (n / 10) (n % 10 :: acc)

/-- The spelling of an index `k` in `…[k]`: its decimal digits, then `]` as `10` (`]` sorts after
every digit). -/
def indexKey (k : Nat) : List Nat := digitsAux (k + 1) k [10]

/-- Strict lexicographic order. -/
def keyLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && keyLt as bs)

/-- The position of `…[k]` among `…[0]`, …, `…[n - 1]` sorted by spelling. -/
def spellRank (n k : Nat) : Nat :=
  ((List.range n).filter fun i => keyLt (indexKey i) (indexKey k)).length

/-- A label's position among the 272 native labels sorted by spelling: the roles in the
order of their spellings, a role's labels by parity (e before o) and by index spelling. -/
def Lbl.rank : Lbl → Nat
  | .link k => spellRank 63 k
  | .centrePort => 63
  | .edge p k => 64 + 54 * p.toNat + spellRank 54 k
  | .guideFork p => 172 + p.toNat
  | .north p => 174 + p.toNat
  | .resetStart p => 176 + p.toNat
  | .ain0 => 178
  | .start k => 179 + spellRank 91 k
  | .aEntry => 270
  | .winClimb => 271

/-- A native label's code (label index `+ 1`).  The stock's labels are numbered by spelling and
the four side tags of a label are adjacent, side `0` first, so label `g#side j` has index
`4 * rank g + j`. -/
def Lbl.code (l : Lbl) : Nat := 4 * l.rank + 1

/-- A native tile: its cell and its labelled faces (the others blank). -/
structure NTile where
  cell : Cell
  faces : List (Direction 3 × Lbl)

/-- The code on face `d` of a tile. -/
def NTile.code (t : NTile) (d : Direction 3) : Nat :=
  match t.faces.find? (fun f => decide (f.1 = d)) with
  | some f => f.2.code
  | none => 0

/-- The direction from a cell to an adjacent cell. -/
def stepDir (p q : Cell) : Direction 3 :=
  if q.1 + 1 = p.1 then xm else if q.1 = p.1 + 1 then xp else
  if q.2.1 + 1 = p.2.1 then ym else if q.2.1 = p.2.1 + 1 then yp else
  if q.2.2 + 1 = p.2.2 then zm else zp

/-- The serial-chain rule (`serial_tiles`, `chain` of the design): along `cells`, tile `k` reads
`input` (`lab (k - 1)` after the first tile) from the previous cell and publishes `lab k` to the
next cell; the last tile publishes `out` towards `outDir`. -/
def chain (lab : Nat → Lbl) (outDir : Direction 3) (out : Lbl) :
    Nat → Cell → Lbl → List Cell → List NTile
  | _, _, _, [] => []
  | k, prev, input, q :: rest =>
    match rest.head? with
    | none => [⟨q, [(stepDir q prev, input), (outDir, out)]⟩]
    | some r => ⟨q, [(stepDir q prev, input), (stepDir q r, lab k)]⟩ ::
        chain lab outDir out (k + 1) q (lab k) rest

/-- The fork cell: the terminal PROBE6 pass's `R1_DECISION_FORK` (margin-17 source row), at the
race level `z = -14`. -/
def forkCell : Cell := (-18, -38, -14)

/-- The centre. -/
def centre : Cell := (0, 0, -14)

/-- The bridge polyline (`apex_shift17`): north of the fork, east along `y = -37` to `x = 0`, then
north to the cell south of the centre. -/
def bridgeCells : List Cell :=
  ((-18, -37, -14) : Cell) :: ((List.range 18).map (fun i => (((-17 : ℤ) + i, -37, -14) : Cell)) ++
    (List.range 36).map (fun i => ((0, (-36 : ℤ) + i, -14) : Cell)))

/-- The `RET_START` polyline: up the centre column to `z = -2`, south along `x = 0` to `y = -31`,
then west to `x = -49`. -/
def retCells : List Cell :=
  (List.range 12).map (fun i => ((0, 0, (-13 : ℤ) + i) : Cell)) ++
    (List.range 31).map (fun i => ((0, (-1 : ℤ) - i, -2) : Cell)) ++
    (List.range 49).map (fun i => (((-1 : ℤ) - i, -31, -2) : Cell))

/-- The seed scaffold (a fixture): the anchor west of the fork, down to `z = -20`, north to
`y = 0`, then east to the cell west of the hub. -/
def scaffoldCells : List Cell :=
  ((-19, -38, -14) : Cell) :: ((List.range 6).map (fun i => ((-19, -38, (-15 : ℤ) - i) : Cell)) ++
    (List.range 38).map (fun i => ((-19, (-37 : ℤ) + i, -20) : Cell)) ++
    (List.range 18).map (fun i => (((-18 : ℤ) + i, 0, -20) : Cell)))

/-- The seed scaffold of parity `p`, anchor first: the anchor reads the fork's guide input, the
last tile publishes `link 62` to the hub. -/
def scaffoldTiles (p : Bool) : List NTile :=
  chain Lbl.link xp (.link 62) 0 forkCell (.guideFork p) scaffoldCells

/-- The fork of parity `p` and its three exits. -/
def forkTile (p : Bool) : NTile :=
  ⟨forkCell, [(xm, .guideFork p), (yp, .resetStart p), (zp, .north p)]⟩

/-- The 55 bridge tiles of parity `p`: the chain from the fork's reset start to the centre port. -/
def bridgeTiles (p : Bool) : List NTile :=
  chain (Lbl.edge p) yp .centrePort 0 forkCell (.resetStart p) bridgeCells

/-- The claim at the centre. -/
def claimTile : NTile := ⟨centre, [(ym, .centrePort), (zp, .winClimb)]⟩

/-- The return: the 92 `RET_START` tiles from the claim's climb to the route-A entry, then the
first `RET_AIN` tile. -/
def retTiles : List NTile :=
  chain Lbl.start xm .aEntry 0 centre .winClimb retCells ++
    [(⟨(-50, -31, -2), [(xp, .aEntry), (xm, .ain0)]⟩ : NTile)]

/-- The native tiles, each once: the 62 scaffold tiles after the anchor (the same for both
parities), the two anchors, the two forks, the two bridges, the claim and the return. -/
def tiles : List NTile :=
  (scaffoldTiles false).drop 1 ++ (scaffoldTiles false).take 1 ++ (scaffoldTiles true).take 1 ++
    [forkTile false, forkTile true] ++ bridgeTiles false ++ bridgeTiles true ++ [claimTile] ++ retTiles

/-- Entries of `tiles` numbered from row `k`. -/
def numbered : Nat → List NTile → List Entry
  | _, [] => []
  | k, t :: ts => (t.cell.1, t.cell.2.1, t.cell.2.2, k) :: numbered (k + 1) ts

end Native

/-- The quarter-turn `(x, y) ↦ (y, -x)` of a cell about the centre column. -/
def turnCell (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (c.2.1, -c.1, c.2.2)

/-- Side `j`'s copy of a native cell. -/
def sideCell : Nat → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, c => c
  | j + 1, c => turnCell (sideCell j c)

/-- Side `j`'s copy of a native entry `(x, y, z, k)` (`k` a row of `nativeRows`): the turned
cell and row `1 + sideCount * j + k` of `tileRows`. -/
def sideEntry (j : Nat) (e : Entry) : Entry :=
  let c := sideCell j (e.1, e.2.1, e.2.2.1)
  (c.1, c.2.1, c.2.2, 1 + sideCount * j + e.2.2.2)

/-- The native bridge of parity `p` (rows `66 + 55 p + k`). -/
def nativeBridge (p : Bool) : List Entry := Native.numbered (66 + 55 * p.toNat) (Native.bridgeTiles p)

/-- The native claim tile at the centre (row `176`, the same for both parities). -/
def nativeClaim : Entry := (0, 0, (-14), 176)

/-- The native return (rows `177 + k`, the same for both parities). -/
def nativeRet : List Entry := Native.numbered 177 Native.retTiles

/-- The 55 apex39 bridge tiles of a side and parity, in placement order. -/
def bridge (j : Fin 4) (b : Bool) : List Entry := (nativeBridge b).map (sideEntry j.val)

/-- The claim tile of a side at the centre. -/
def claim (j : Fin 4) (_b : Bool) : Entry := sideEntry j.val nativeClaim

/-- The winner's return of a side. -/
def ret (j : Fin 4) (_b : Bool) : List Entry := nativeRet.map (sideEntry j.val)

end Tile.Construction.Race.Generated
