/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED Q6SER INSTANCE SEED. DO NOT EDIT BY HAND. -/
module
public import Tile.Section4.Round3.Q6serGen.Templates
public import Tile.Checker.FiniteSeedCertificate

@[expose] public section


set_option autoImplicit false

/-!
# A seed for the first 3 Q6SER stations of the real n = 1 word

`instBits = [true, false, true]` are the first 3 bits of the delivered word of the
n = 1 fixture (`q6ser_direct_odd_stock.direct.delivered_word()`, 565 bits);
from `qInitial` the stations are entered in the states `q_HEAD`, `q_D0_0_0_p`, `q_D0_0_0_p0`, and the fourth
station is entered in `q_D0_0_0_p01`.  `seedCells` (109 cells,
`(position, stock row)`, spanning-tree order, gate first) is a finite seed in
the Q6SER stock: the gate at `pos (-65) 1 0` (the LU parent of the first
station, origin `2` pitches west) carries on `+z` the launch label of
`qInitial`; blank blockers occupy the read guard and the nonfinal exit guard of
every station; blank scaffold tiles joined by the private label
`Q6SER-instance:seed-link` bond everything to the gate.  The 17 seed types
are the last rows of the stock and the seed-link label is the last label, so no
pinned row index or label code depends on the seed.  `seedParents` is the parent
step of every later cell and `seedKeys` the coordinate triples of the cells.
-/

namespace Tile.Section4.Round3.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSeed

/-- The first 3 bits of the delivered n = 1 word. -/
def instBits : List Bool := [true, false, true]

/-- The state the fourth station of the real word is entered in. -/
def instNext : QState := .q_D0_0_0_p01

/-- The instance seed: cells and stock rows, gate first. -/
def seedCells : List (Position 3 × Nat) := [(pos (-65) 1 0, 107205), (pos (-64) 1 0, 107212), (pos (-64) 0 0, 107207), (pos (-63) 0 0, 107213), (pos (-62) 0 0, 107213), (pos (-61) 0 0, 107213), (pos (-60) 0 0, 107213), (pos (-59) 0 0, 107213), (pos (-58) 0 0, 107213), (pos (-57) 0 0, 107213), (pos (-56) 0 0, 107213), (pos (-55) 0 0, 107213), (pos (-54) 0 0, 107213), (pos (-53) 0 0, 107213), (pos (-52) 0 0, 107213), (pos (-51) 0 0, 107213), (pos (-50) 0 0, 107213), (pos (-49) 0 0, 107213), (pos (-48) 0 0, 107213), (pos (-47) 0 0, 107213), (pos (-46) 0 0, 107213), (pos (-45) 0 0, 107213), (pos (-44) 0 0, 107213), (pos (-43) 0 0, 107213), (pos (-42) 0 0, 107213), (pos (-41) 0 0, 107213), (pos (-40) 0 0, 107213), (pos (-39) 0 0, 107213), (pos (-38) 0 0, 107213), (pos (-37) 0 0, 107213), (pos (-36) 0 0, 107213), (pos (-35) 0 0, 107213), (pos (-34) 0 0, 107213), (pos (-33) 0 0, 107213), (pos (-32) 0 0, 107211), (pos (-32) 1 0, 107201), (pos (-32) 2 0, 107215), (pos (-33) 2 0, 107202), (pos (-31) 2 0, 107213), (pos (-30) 2 0, 107213), (pos (-29) 2 0, 107213), (pos (-28) 2 0, 107213), (pos (-27) 2 0, 107213), (pos (-26) 2 0, 107213), (pos (-25) 2 0, 107213), (pos (-24) 2 0, 107213), (pos (-23) 2 0, 107213), (pos (-22) 2 0, 107213), (pos (-21) 2 0, 107210), (pos (-21) 2 (-1), 107203), (pos (-20) 2 (-1), 107213), (pos (-19) 2 (-1), 107213), (pos (-18) 2 (-1), 107213), (pos (-17) 2 (-1), 107213), (pos (-16) 2 (-1), 107213), (pos (-15) 2 (-1), 107213), (pos (-14) 2 (-1), 107213), (pos (-13) 2 (-1), 107213), (pos (-12) 2 (-1), 107213), (pos (-11) 2 (-1), 107213), (pos (-10) 2 (-1), 107213), (pos (-9) 2 (-1), 107213), (pos (-8) 2 (-1), 107213), (pos (-7) 2 (-1), 107213), (pos (-6) 2 (-1), 107213), (pos (-5) 2 (-1), 107213), (pos (-4) 2 (-1), 107213), (pos (-3) 2 (-1), 107213), (pos (-2) 2 (-1), 107213), (pos (-1) 2 (-1), 107214), (pos 0 2 (-1), 107213), (pos (-1) 2 0, 107206), (pos 1 2 (-1), 107213), (pos 0 2 0, 107212), (pos 2 2 (-1), 107213), (pos 0 1 0, 107201), (pos 3 2 (-1), 107213), (pos 0 0 0, 107207), (pos 4 2 (-1), 107213), (pos 1 0 0, 107213), (pos 5 2 (-1), 107213), (pos 2 0 0, 107208), (pos 6 2 (-1), 107213), (pos 7 2 (-1), 107213), (pos 8 2 (-1), 107213), (pos 9 2 (-1), 107213), (pos 10 2 (-1), 107213), (pos 11 2 (-1), 107213), (pos 12 2 (-1), 107213), (pos 13 2 (-1), 107213), (pos 14 2 (-1), 107213), (pos 15 2 (-1), 107213), (pos 16 2 (-1), 107213), (pos 17 2 (-1), 107213), (pos 18 2 (-1), 107213), (pos 19 2 (-1), 107213), (pos 20 2 (-1), 107213), (pos 21 2 (-1), 107213), (pos 22 2 (-1), 107213), (pos 23 2 (-1), 107213), (pos 24 2 (-1), 107213), (pos 25 2 (-1), 107213), (pos 26 2 (-1), 107213), (pos 27 2 (-1), 107213), (pos 28 2 (-1), 107213), (pos 29 2 (-1), 107213), (pos 30 2 (-1), 107213), (pos 31 2 (-1), 107209), (pos 31 2 0, 107199)]

/-- The spanning tree of the seed: parent and direction of every later cell. -/
def seedParents : List (ParentStep 3) := [⟨pos (-65) 1 0, xp⟩, ⟨pos (-64) 1 0, ym⟩, ⟨pos (-64) 0 0, xp⟩, ⟨pos (-63) 0 0, xp⟩, ⟨pos (-62) 0 0, xp⟩, ⟨pos (-61) 0 0, xp⟩, ⟨pos (-60) 0 0, xp⟩, ⟨pos (-59) 0 0, xp⟩, ⟨pos (-58) 0 0, xp⟩, ⟨pos (-57) 0 0, xp⟩, ⟨pos (-56) 0 0, xp⟩, ⟨pos (-55) 0 0, xp⟩, ⟨pos (-54) 0 0, xp⟩, ⟨pos (-53) 0 0, xp⟩, ⟨pos (-52) 0 0, xp⟩, ⟨pos (-51) 0 0, xp⟩, ⟨pos (-50) 0 0, xp⟩, ⟨pos (-49) 0 0, xp⟩, ⟨pos (-48) 0 0, xp⟩, ⟨pos (-47) 0 0, xp⟩, ⟨pos (-46) 0 0, xp⟩, ⟨pos (-45) 0 0, xp⟩, ⟨pos (-44) 0 0, xp⟩, ⟨pos (-43) 0 0, xp⟩, ⟨pos (-42) 0 0, xp⟩, ⟨pos (-41) 0 0, xp⟩, ⟨pos (-40) 0 0, xp⟩, ⟨pos (-39) 0 0, xp⟩, ⟨pos (-38) 0 0, xp⟩, ⟨pos (-37) 0 0, xp⟩, ⟨pos (-36) 0 0, xp⟩, ⟨pos (-35) 0 0, xp⟩, ⟨pos (-34) 0 0, xp⟩, ⟨pos (-33) 0 0, xp⟩, ⟨pos (-32) 0 0, yp⟩, ⟨pos (-32) 1 0, yp⟩, ⟨pos (-32) 2 0, xm⟩, ⟨pos (-32) 2 0, xp⟩, ⟨pos (-31) 2 0, xp⟩, ⟨pos (-30) 2 0, xp⟩, ⟨pos (-29) 2 0, xp⟩, ⟨pos (-28) 2 0, xp⟩, ⟨pos (-27) 2 0, xp⟩, ⟨pos (-26) 2 0, xp⟩, ⟨pos (-25) 2 0, xp⟩, ⟨pos (-24) 2 0, xp⟩, ⟨pos (-23) 2 0, xp⟩, ⟨pos (-22) 2 0, xp⟩, ⟨pos (-21) 2 0, zm⟩, ⟨pos (-21) 2 (-1), xp⟩, ⟨pos (-20) 2 (-1), xp⟩, ⟨pos (-19) 2 (-1), xp⟩, ⟨pos (-18) 2 (-1), xp⟩, ⟨pos (-17) 2 (-1), xp⟩, ⟨pos (-16) 2 (-1), xp⟩, ⟨pos (-15) 2 (-1), xp⟩, ⟨pos (-14) 2 (-1), xp⟩, ⟨pos (-13) 2 (-1), xp⟩, ⟨pos (-12) 2 (-1), xp⟩, ⟨pos (-11) 2 (-1), xp⟩, ⟨pos (-10) 2 (-1), xp⟩, ⟨pos (-9) 2 (-1), xp⟩, ⟨pos (-8) 2 (-1), xp⟩, ⟨pos (-7) 2 (-1), xp⟩, ⟨pos (-6) 2 (-1), xp⟩, ⟨pos (-5) 2 (-1), xp⟩, ⟨pos (-4) 2 (-1), xp⟩, ⟨pos (-3) 2 (-1), xp⟩, ⟨pos (-2) 2 (-1), xp⟩, ⟨pos (-1) 2 (-1), xp⟩, ⟨pos (-1) 2 (-1), zp⟩, ⟨pos 0 2 (-1), xp⟩, ⟨pos (-1) 2 0, xp⟩, ⟨pos 1 2 (-1), xp⟩, ⟨pos 0 2 0, ym⟩, ⟨pos 2 2 (-1), xp⟩, ⟨pos 0 1 0, ym⟩, ⟨pos 3 2 (-1), xp⟩, ⟨pos 0 0 0, xp⟩, ⟨pos 4 2 (-1), xp⟩, ⟨pos 1 0 0, xp⟩, ⟨pos 5 2 (-1), xp⟩, ⟨pos 6 2 (-1), xp⟩, ⟨pos 7 2 (-1), xp⟩, ⟨pos 8 2 (-1), xp⟩, ⟨pos 9 2 (-1), xp⟩, ⟨pos 10 2 (-1), xp⟩, ⟨pos 11 2 (-1), xp⟩, ⟨pos 12 2 (-1), xp⟩, ⟨pos 13 2 (-1), xp⟩, ⟨pos 14 2 (-1), xp⟩, ⟨pos 15 2 (-1), xp⟩, ⟨pos 16 2 (-1), xp⟩, ⟨pos 17 2 (-1), xp⟩, ⟨pos 18 2 (-1), xp⟩, ⟨pos 19 2 (-1), xp⟩, ⟨pos 20 2 (-1), xp⟩, ⟨pos 21 2 (-1), xp⟩, ⟨pos 22 2 (-1), xp⟩, ⟨pos 23 2 (-1), xp⟩, ⟨pos 24 2 (-1), xp⟩, ⟨pos 25 2 (-1), xp⟩, ⟨pos 26 2 (-1), xp⟩, ⟨pos 27 2 (-1), xp⟩, ⟨pos 28 2 (-1), xp⟩, ⟨pos 29 2 (-1), xp⟩, ⟨pos 30 2 (-1), xp⟩, ⟨pos 31 2 (-1), zp⟩]

/-- The gate cell of the seed. -/
def seedGate : Position 3 := pos (-65) 1 0

/-- The coordinate triple of a cell. -/
def cellKey (p : Position 3) : ℤ × ℤ × ℤ := (p 0, p 1, p 2)

/-- The coordinate triples of the seed cells. -/
def seedKeys : List (ℤ × ℤ × ℤ) := [(-65, 1, 0), (-64, 0, 0), (-64, 1, 0), (-63, 0, 0), (-62, 0, 0), (-61, 0, 0), (-60, 0, 0), (-59, 0, 0), (-58, 0, 0), (-57, 0, 0), (-56, 0, 0), (-55, 0, 0), (-54, 0, 0), (-53, 0, 0), (-52, 0, 0), (-51, 0, 0), (-50, 0, 0), (-49, 0, 0), (-48, 0, 0), (-47, 0, 0), (-46, 0, 0), (-45, 0, 0), (-44, 0, 0), (-43, 0, 0), (-42, 0, 0), (-41, 0, 0), (-40, 0, 0), (-39, 0, 0), (-38, 0, 0), (-37, 0, 0), (-36, 0, 0), (-35, 0, 0), (-34, 0, 0), (-33, 0, 0), (-33, 2, 0), (-32, 0, 0), (-32, 1, 0), (-32, 2, 0), (-31, 2, 0), (-30, 2, 0), (-29, 2, 0), (-28, 2, 0), (-27, 2, 0), (-26, 2, 0), (-25, 2, 0), (-24, 2, 0), (-23, 2, 0), (-22, 2, 0), (-21, 2, -1), (-21, 2, 0), (-20, 2, -1), (-19, 2, -1), (-18, 2, -1), (-17, 2, -1), (-16, 2, -1), (-15, 2, -1), (-14, 2, -1), (-13, 2, -1), (-12, 2, -1), (-11, 2, -1), (-10, 2, -1), (-9, 2, -1), (-8, 2, -1), (-7, 2, -1), (-6, 2, -1), (-5, 2, -1), (-4, 2, -1), (-3, 2, -1), (-2, 2, -1), (-1, 2, -1), (-1, 2, 0), (0, 0, 0), (0, 1, 0), (0, 2, -1), (0, 2, 0), (1, 0, 0), (1, 2, -1), (2, 0, 0), (2, 2, -1), (3, 2, -1), (4, 2, -1), (5, 2, -1), (6, 2, -1), (7, 2, -1), (8, 2, -1), (9, 2, -1), (10, 2, -1), (11, 2, -1), (12, 2, -1), (13, 2, -1), (14, 2, -1), (15, 2, -1), (16, 2, -1), (17, 2, -1), (18, 2, -1), (19, 2, -1), (20, 2, -1), (21, 2, -1), (22, 2, -1), (23, 2, -1), (24, 2, -1), (25, 2, -1), (26, 2, -1), (27, 2, -1), (28, 2, -1), (29, 2, -1), (30, 2, -1), (31, 2, -1), (31, 2, 0)]

end Tile.Section4.Round3.Q6serGen
