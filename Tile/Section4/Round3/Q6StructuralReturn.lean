/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralIndex
public import Mathlib.Tactic

@[expose] public section


/-!
# Periodic Q6SER return source roles

This renders the entrance, fork, repeating middle, and final return phases of
`pfx_lw/src/q6ser_periodic_return.py` as finite source roles. The first and last
labels are the seams supplied by `z10b_private_drop_replay.py`. Translation of
placements and the odd/even joint stock are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralIndex

inductive Role where
  | entrance (phase : Fin 35)
  | fork
  | middle (phase : Fin 35)
  | terminal (phase : Fin 36)
  deriving DecidableEq, Fintype

def xm : Direction 3 := ⟨0, .negative⟩
def xp : Direction 3 := ⟨0, .positive⟩
def ym : Direction 3 := ⟨1, .negative⟩
def yp : Direction 3 := ⟨1, .positive⟩
def zm : Direction 3 := ⟨2, .negative⟩
def zp : Direction 3 := ⟨2, .positive⟩

def lab (phase : String) (i : Nat) : String :=
  "c43-r1-Q6SER-periodic-return[" ++ phase ++ "," ++ toString i ++ "]"

/- The semantic ports precede their exact global String spelling. The Nat
phase is bounded by each constructor of `Role`; it is not a stock row ID. -/
inductive Port where
  | entrance (phase : Nat)
  | middle (phase : Nat)
  | terminal (phase : Nat)
  | forkIn
  | continuePort
  | stopPort
  | fromHead
  | toQ0
  deriving DecidableEq

def spell : Port → String
  | .entrance i => lab "entrance" i
  | .middle i => lab "middle" i
  | .terminal i => lab "terminal" i
  | .forkIn => "c43-r1-Q6SER-periodic-return[fork-in]"
  | .continuePort => "c43-r1-Q6SER-periodic-return[continue]"
  | .stopPort => "c43-r1-Q6SER-periodic-return[stop]"
  | .fromHead => "c43-r1-Q6SER-direct-return[from-head]"
  | .toQ0 => "c43-r1-Q6SER-direct-return[to-q0]"

def tile2 (a : Direction 3) (ga : Port) (b : Direction 3) (gb : Port) :
    PhysicalTile 3 Port := fun e =>
  if e = a then some ga else if e = b then some gb else none

def forkTile : PhysicalTile 3 Port := fun e =>
  if e = zm then some .forkIn else
  if e = ym then some .continuePort else
  if e = xm then some .stopPort else none

def entranceTile (i : Fin 35) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.fromHead else Port.entrance i.val
  let output := if i.val = 34 then Port.forkIn else Port.entrance (i.val + 1)
  if i.val = 0 then tile2 zp input xp output else
  if i.val = 32 then tile2 xm input yp output else
  if i.val = 33 then tile2 ym input xp output else
  if i.val = 34 then tile2 xm input zp output else
  tile2 xm input xp output

def middleTile (i : Fin 35) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.continuePort else Port.middle i.val
  let output := if i.val = 34 then Port.forkIn else Port.middle (i.val + 1)
  if i.val = 0 then tile2 yp input zm output else
  if i.val = 1 then tile2 zp input xp output else
  if i.val = 32 then tile2 xm input yp output else
  if i.val = 33 then tile2 ym input xp output else
  if i.val = 34 then tile2 xm input zp output else
  tile2 xm input xp output

def terminalTile (i : Fin 36) : PhysicalTile 3 Port :=
  let input := if i.val = 0 then Port.stopPort else Port.terminal i.val
  let output := Port.terminal (i.val + 1)
  if i.val = 0 then tile2 xp input yp output else
  if i.val = 1 then tile2 ym input zm output else
  if i.val = 2 then tile2 zp input xp output else
  if i.val = 3 then tile2 xm input xp output else
  if i.val = 4 then tile2 xm input ym output else
  if i.val = 22 then tile2 yp input zm output else
  if i.val < 22 then tile2 yp input ym output else
  if i.val = 34 then tile2 zp input xm output else
  if i.val = 35 then tile2 xp input xm .toQ0 else
  tile2 zp input zm output

/- The three serial sections use the same port on consecutive cells. These
small finite phase proofs concern the source route grammar, not stock rows. -/
def entranceOutDir (i : Fin 34) : Direction 3 :=
  if i.val = 32 then yp else xp

def entranceNextInDir (i : Fin 34) : Direction 3 :=
  if i.val = 32 then ym else xm

theorem entrance_step : ∀ i : Fin 34,
    entranceTile ⟨i.val, by omega⟩ (entranceOutDir i) =
      some (.entrance (i.val + 1)) ∧
    entranceTile ⟨i.val + 1, by omega⟩ (entranceNextInDir i) =
      some (.entrance (i.val + 1)) := by
  decide +kernel

def middleOutDir (i : Fin 34) : Direction 3 :=
  if i.val = 0 then zm else if i.val = 32 then yp else xp

def middleNextInDir (i : Fin 34) : Direction 3 :=
  if i.val = 0 then zp else if i.val = 32 then ym else xm

theorem middle_step : ∀ i : Fin 34,
    middleTile ⟨i.val, by omega⟩ (middleOutDir i) =
      some (.middle (i.val + 1)) ∧
    middleTile ⟨i.val + 1, by omega⟩ (middleNextInDir i) =
      some (.middle (i.val + 1)) := by
  decide +kernel

def terminalOutDir (i : Fin 35) : Direction 3 :=
  if i.val = 0 then yp else if i.val = 1 then zm else
  if i.val ≤ 3 then xp else if i.val ≤ 21 then ym else
  if i.val ≤ 33 then zm else xm

def terminalNextInDir (i : Fin 35) : Direction 3 :=
  if i.val = 0 then ym else if i.val = 1 then zp else
  if i.val ≤ 3 then xm else if i.val ≤ 21 then yp else
  if i.val ≤ 33 then zp else xp

theorem terminal_step : ∀ i : Fin 35,
    terminalTile ⟨i.val, by omega⟩ (terminalOutDir i) =
      some (.terminal (i.val + 1)) ∧
    terminalTile ⟨i.val + 1, by omega⟩ (terminalNextInDir i) =
      some (.terminal (i.val + 1)) := by
  decide +kernel

/- The two fork exits and both returns to the fork are source ports, not
numerical identities of tiles in a generated stock. -/
theorem entrance_fork_bond :
    entranceTile ⟨34, by decide⟩ zp = some .forkIn ∧
      forkTile zm = some .forkIn := by
  decide +kernel

theorem middle_fork_bond :
    middleTile ⟨34, by decide⟩ zp = some .forkIn ∧
      forkTile zm = some .forkIn := by
  decide +kernel

theorem fork_continue_bond :
    forkTile ym = some .continuePort ∧
      middleTile ⟨0, by decide⟩ yp = some .continuePort := by
  decide +kernel

theorem fork_stop_bond :
    forkTile xm = some .stopPort ∧
      terminalTile ⟨0, by decide⟩ xp = some .stopPort := by
  decide +kernel

def typedFaces : Role → PhysicalTile 3 Port
  | .entrance i => entranceTile i
  | .fork => forkTile
  | .middle i => middleTile i
  | .terminal i => terminalTile i

def facesWith (encode : Port → String) (r : Role) : PhysicalTile 3 String :=
  fun e => (typedFaces r e).map encode

def typedFamily : Tile.Section4.U4.Family Port where
  Index := Role
  fintype := inferInstance
  gen := typedFaces

/-- The odd source keeps the periodic labels unchanged. -/
def faces (r : Role) : PhysicalTile 3 String := facesWith spell r

/-- The even splice retags every internal periodic label and preserves its
new direct-return seams, as `q6e_stitched_export.py` does. -/
def spellEven : Port → String
  | .fromHead => "c43-r1-Q6SER-direct-return-even[from-head]"
  | .toQ0 => "c43-r1-Q6SER-direct-return-even[to-q0]"
  | p => "c43-r1-Q6RET-even[" ++ spell p ++ "]"

def evenFaces (r : Role) : PhysicalTile 3 String := facesWith spellEven r

def recipe : Recipe String where
  RawIndex := Role
  finite := inferInstance
  faces := faces

def evenRecipe : Recipe String where
  RawIndex := Role
  finite := inferInstance
  faces := evenFaces

def family : Tile.Section4.U4.Family String := recipe.family

def oddLift : Tile.Section4.U4.Family String := typedFamily.lift spell
def evenLift : Tile.Section4.U4.Family String := typedFamily.lift spellEven

theorem oddLift_stock : oddLift.stock = recipe.stock := by rfl
theorem evenLift_stock : evenLift.stock = evenRecipe.stock := by rfl

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

theorem mem_evenStock_iff (t : PhysicalTile 3 String) :
    t ∈ evenRecipe.stock ↔ ∃ r : Role, evenFaces r = t := evenRecipe.mem_stock_iff

/-- Source-order successor roles for the return route. At the fork both
branches are advertised; the current occupied geometry determines which
placement remains available. The terminal exit is the external `toQ0` seam. -/
def frontierRoles : Role → Finset Role
  | .entrance i =>
      if h : i.val < 34 then
        {.entrance ⟨i.val + 1, by omega⟩}
      else {.fork}
  | .fork => {.middle ⟨0, by decide⟩, .terminal ⟨0, by decide⟩}
  | .middle i =>
      if h : i.val < 34 then
        {.middle ⟨i.val + 1, by omega⟩}
      else {.fork}
  | .terminal i =>
      if h : i.val < 35 then
        {.terminal ⟨i.val + 1, by omega⟩}
      else ∅

/-- The phase frontier uses the very same generator as the inventory family.
This is a local role frontier; the service's position and cross-family
exclusion obligations are proved at the installed U4 system boundary. -/
def frontierTiles (r : Role) : Finset (PhysicalTile 3 String) :=
  (frontierRoles r).image faces

theorem mem_frontierTiles_iff (r : Role) (t : PhysicalTile 3 String) :
    t ∈ frontierTiles r ↔ ∃ s ∈ frontierRoles r, faces s = t := by
  simp [frontierTiles]

theorem frontierTiles_subset_stock (r : Role) : frontierTiles r ⊆ recipe.stock := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (mem_frontierTiles_iff r t).mp ht
  exact recipe.mem_stock_iff.mpr ⟨s, rfl⟩

theorem frontier_fork :
    frontierRoles .fork =
      ({.middle ⟨0, by decide⟩, .terminal ⟨0, by decide⟩} : Finset Role) := rfl

theorem frontier_terminal_exit :
    frontierRoles (.terminal ⟨35, by decide⟩) = ∅ := rfl

end Tile.Section4.Round3.Q6StructuralReturn

#check Tile.Section4.Round3.Q6StructuralReturn.mem_stock_iff
#print axioms Tile.Section4.Round3.Q6StructuralReturn.mem_stock_iff
#check Tile.Section4.Round3.Q6StructuralReturn.mem_evenStock_iff
#print axioms Tile.Section4.Round3.Q6StructuralReturn.mem_evenStock_iff
#print axioms Tile.Section4.Round3.Q6StructuralReturn.entrance_step
#print axioms Tile.Section4.Round3.Q6StructuralReturn.middle_step
#print axioms Tile.Section4.Round3.Q6StructuralReturn.terminal_step
#print axioms Tile.Section4.Round3.Q6StructuralReturn.entrance_fork_bond
#print axioms Tile.Section4.Round3.Q6StructuralReturn.middle_fork_bond
#print axioms Tile.Section4.Round3.Q6StructuralReturn.fork_continue_bond
#print axioms Tile.Section4.Round3.Q6StructuralReturn.fork_stop_bond
#print axioms Tile.Section4.Round3.Q6StructuralReturn.oddLift_stock
#print axioms Tile.Section4.Round3.Q6StructuralReturn.evenLift_stock
#print axioms Tile.Section4.Round3.Q6StructuralReturn.frontierTiles_subset_stock
