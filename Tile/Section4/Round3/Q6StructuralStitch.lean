/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralReturn
public import Tile.Section4.Round3.Q6StructuralGuide

@[expose] public section


/-!
# Source-derived even reset and return splice

`design-round5/u4/q6e_stitched_export.py:build` replaces the first fifteen
Q6SEAL cap keys by a working reset, periodic return, and cap re-entry.
The roles below are the source path phases, not frozen stock row numbers.
Physical equality is quotiented by `Recipe.Index`. The retained cap suffix
and the rest of Q6E belong to the surrounding joint family.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralStitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)
open Tile.Section4.Round3.Q6StructuralGuide (polyline)
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

set_option backward.isDefEq.respectTransparency false in
/-- Translation-independent phases of the working-reset generator. -/
inductive ResetPhase where
  | tail | lowerFirst | lowerMiddle | west | head
  deriving DecidableEq, Fintype

/-- Source geometry at x=y=0. The head omits its final launch cell,
as the splice replaces its predecessor's outgoing face by the return seam. -/
def points : ResetPhase → List Pt
  | .tail => (polyline [(0,2,0), (0,2,5), (1,2,5), (1,8,5), (0,8,5)]).dropLast
  | .lowerFirst => polyline
      [(0,8,4), (0,9,4), (-1,9,4), (-1,9,9), (-1,18,9), (-1,18,1),
       (0,18,1), (1,18,1), (1,18,-1), (-1,18,-1), (-1,8,-1), (-1,8,5)]
  | .lowerMiddle => polyline
      [(0,8,4), (0,9,4), (-1,9,4), (-1,9,9), (-1,19,9), (-1,19,0),
       (0,19,0), (0,19,-1), (-1,19,-1), (-1,8,-1), (-1,8,5)]
  | .west => (List.range 30).map fun k => (-((k + 2 : Nat) : Int),8,5)
  | .head => (polyline
      [(0,8,6), (-2,8,6), (-2,8,11), (-2,24,11), (-2,24,4), (-2,25,4),
       (0,25,4), (2,25,4), (2,25,-1), (0,25,-1), (0,18,-1), (0,18,0)]).dropLast

def resetEntry : String := "c43-r1-reset-start[e,Q6SER-complete]"
def returnEntry : String := "c43-r1-Q6SER-direct-return-even[from-head]"
def returnExit : String := "c43-r1-Q6SER-direct-return-even[to-q0]"
def namespaceReset (l : String) : String := "c43-r1-Q6SER-working-reset-even[" ++ l ++ "]"

def edgeStem : ResetPhase → String
  | .tail => "tail,e"
  | .lowerFirst => "lower,e,first"
  | .lowerMiddle => "lower,e,middle"
  | .west => "west,e"
  | .head => "head,e"

def edge (p : ResetPhase) (k : Nat) : String :=
  namespaceReset ("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]")

def firstLabel : ResetPhase → String
  | .tail => resetEntry
  | .lowerFirst => namespaceReset "c43-r1-reset-lower[e,first]"
  | .lowerMiddle => namespaceReset "c43-r1-reset-lower[e,middle]"
  | .west => namespaceReset "c43-r1-reset-west-in[e]"
  | .head => namespaceReset "c43-r1-reset-upper[e]"

def finalLabel : ResetPhase → String
  | .tail => namespaceReset "c43-r1-reset-tail-fork[e]"
  | .lowerFirst | .lowerMiddle => namespaceReset "c43-r1-reset-west-in[e]"
  | .west => namespaceReset "c43-r1-reset-arrive[e]"
  | .head => returnEntry

def producer : ResetPhase → Pt
  | .tail => (0,1,0)
  | .lowerFirst | .lowerMiddle | .head => (0,8,5)
  | .west => (-1,8,5)

def finalDirection : ResetPhase → Direction 3
  | .tail | .lowerFirst | .lowerMiddle | .west => xm
  | .head => zm

/-- Source serial-path tile; internal labels record the source edge phase.
The last head tile uses the newly exposed downward return seam. -/
def resetTile (p : ResetPhase) (i : Fin (points p).length) : PhysicalTile 3 String :=
  let q := (points p)[i.val]
  let prev := if h : i.val = 0 then producer p
    else (points p)[i.val - 1]'(by omega)
  let il := if i.val = 0 then firstLabel p else edge p (i.val - 1)
  fun d =>
    if d = toward q prev then some il
    else if h : i.val + 1 < (points p).length then
      if d = toward q ((points p)[i.val + 1]'h) then some (edge p i.val) else none
    else if d = finalDirection p then some (finalLabel p) else none

/-- The two source reset forks share their upper port, with distinct
first/middle downward phases and distinct east incoming ports. -/
def resetFork (first : Bool) : PhysicalTile 3 String := fun d =>
  if d = xp then some (namespaceReset (if first then
    "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]"))
  else if d = zm then some (firstLabel (if first then .lowerFirst else .lowerMiddle))
  else if d = zp then some (firstLabel .head) else none

/-- Source cap cell 14 has its old upward input removed and receives the
periodic return on +x. Its downward edge to retained cell 15 is unchanged. -/
def capReentry : PhysicalTile 3 String := fun d =>
  if d = xp then some returnExit
  else if d = zm then some "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]"
  else none

/-- Finite source roles for all new splice keys. -/
inductive StitchRole where
  | workingReset (phase : ResetPhase) (i : Fin (points phase).length)
  | resetFork (first : Bool)
  | periodicReturn (r : Q6StructuralReturn.Role)
  | capReentry
  deriving DecidableEq

def roleEquiv : ((Sigma fun p : ResetPhase => Fin (points p).length) ⊕
    (Bool ⊕ (Q6StructuralReturn.Role ⊕ Unit))) ≃ StitchRole :=
    { toFun := fun x => match x with
        | .inl ⟨p,i⟩ => .workingReset p i
        | .inr (.inl b) => .resetFork b
        | .inr (.inr (.inl r)) => .periodicReturn r
        | .inr (.inr (.inr _)) => .capReentry
      invFun := fun x => match x with
        | .workingReset p i => .inl ⟨p,i⟩
        | .resetFork b => .inr (.inl b)
        | .periodicReturn r => .inr (.inr (.inl r))
        | .capReentry => .inr (.inr (.inr ()))
      left_inv := by intro x; rcases x with ⟨p,i⟩ | (b | (r | u)) <;> simp
      right_inv := by intro x; cases x <;> rfl }

instance : Fintype StitchRole := Fintype.ofEquiv _ roleEquiv

/-- The source paths have 187 reset cells. This counts geometric phases,
not a list of frozen six-face keys. -/
theorem reset_path_lengths : ∀ p : ResetPhase, (points p).length =
    match p with
    | .tail => 13 | .lowerFirst => 47 | .lowerMiddle => 47 | .west => 30 | .head => 50 := by
  intro p; cases p <;> decide

/-- There are 297 source roles before physical deduplication. Equality with
the physical stock cardinality additionally needs injectivity of `faces`. -/
theorem source_role_card : Fintype.card StitchRole = 297 := by
  rw [← Fintype.card_congr roleEquiv]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, reset_path_lengths]
  decide

def faces : StitchRole → PhysicalTile 3 String
  | .workingReset p i => resetTile p i
  | .resetFork b => resetFork b
  | .periodicReturn r => Q6StructuralReturn.evenFaces r
  | .capReentry => capReentry

def recipe : Recipe String where
  RawIndex := StitchRole
  faces := faces

def family : Family String := recipe.family

/-- Family-local receiver boundary, retaining the semantic source witness
through physical deduplication. Full-U4 still requires cross-family containment. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

/-- Joint-local boundary: the supplied remainder is Q6E after the old
cap prefix is removed. This definition does not claim that any arbitrary
family is that remainder; the even renderer must supply that component. -/
def joint (remainingEven : Family String) : Family String :=
  remainingEven.union family

/-- The joint fibre retains both sources, including intentional shared
inventory; it imposes no unsupported disjointness assumption. -/
theorem mem_joint_fibre_iff (remainingEven : Family String)
    (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ (joint remainingEven).fibre d (some l) ↔
      t ∈ remainingEven.fibre d (some l) ∨
        ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [joint, Family.fibre_union, Finset.mem_union, mem_fibre_iff]

/-- Full-inventory boundary. Every other family's receivers must be
contained in the joint fibre, covering shared PROBE6 tiles by containment.
This premise is the explicit cross-family obligation, not a proof that
it already holds for the complete U4 stock. -/
theorem incoming_eq_joint_fibre (remainingEven : Family String)
    (I : Inventory String) (f : I.Fam) (hf : I.family f = joint remainingEven)
    (S : System 3 String) (hstock : S.tileSet = I.stock)
    (hpos : ∀ l, 0 < S.glue.strength l)
    (u : PhysicalTile 3 String) (d : Direction 3) (l : String)
    (hu : u d = some l)
    (hcross : ∀ g, (I.family g).fibre d.opposite (some l) ⊆
      (joint remainingEven).fibre d.opposite (some l)) :
    incomingTiles S u d = (joint remainingEven).fibre d.opposite (some l) := by
  rw [Inventory.incomingTiles_eq_fibre I S hstock hpos u d l hu]
  rw [Inventory.fibre_eq_of_subset I f d.opposite (some l)
    (fun g => by simpa only [hf] using hcross g), hf]

/-- The return's final source role bonds directly to the new cap entry. -/
theorem return_cap_bond :
    Q6StructuralReturn.evenFaces (.terminal ⟨35, by decide⟩) xm = some returnExit ∧
    capReentry xp = some returnExit := by
  decide +kernel

end Tile.Section4.Round3.Q6StructuralStitch

#print axioms Tile.Section4.Round3.Q6StructuralStitch.source_role_card
#print axioms Tile.Section4.Round3.Q6StructuralStitch.mem_fibre_iff
#print axioms Tile.Section4.Round3.Q6StructuralStitch.return_cap_bond

#print axioms Tile.Section4.Round3.Q6StructuralStitch.mem_joint_fibre_iff
#print axioms Tile.Section4.Round3.Q6StructuralStitch.incoming_eq_joint_fibre
