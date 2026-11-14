/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStitch
public import Tile.Section4.Round3.Q6StructuralSpelling

@[expose] public section


/-!
# Odd Q6SER working-reset source family

`z10b_private_drop_replay.py:39-62` supplies the reset head reached by the
final station of `PassDriverQ6ser`. The geometry is the same restart grammar
as the even stitch; the source parity, private namespace, and two external
seams differ. Roles are source phases and positions, with physical equality
quotiented by `Recipe.Index`. This is the reset component needed for the
odd station RouteOK boundary, not a certificate for the complete odd stock.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points producer finalDirection)

def resetEntry : String := "c43-r1-reset-start[o,Q6SER-complete]"
def returnEntry : String := "c43-r1-Q6SER-direct-return[from-head]"
def returnExit : String := "c43-r1-Q6SER-direct-return[to-q0]"
def namespaceReset (l : String) : String := "c43-r1-Q6SER-working-reset[" ++ l ++ "]"

def edgeStem : ResetPhase → String
  | .tail => "tail,o"
  | .lowerFirst => "lower,o,first"
  | .lowerMiddle => "lower,o,middle"
  | .west => "west,o"
  | .head => "head,o"

def edge (p : ResetPhase) (k : Nat) : String :=
  namespaceReset ("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]")

def firstLabel : ResetPhase → String
  | .tail => resetEntry
  | .lowerFirst => namespaceReset "c43-r1-reset-lower[o,first]"
  | .lowerMiddle => namespaceReset "c43-r1-reset-lower[o,middle]"
  | .west => namespaceReset "c43-r1-reset-west-in[o]"
  | .head => namespaceReset "c43-r1-reset-upper[o]"

def finalLabel : ResetPhase → String
  | .tail => namespaceReset "c43-r1-reset-tail-fork[o]"
  | .lowerFirst | .lowerMiddle => namespaceReset "c43-r1-reset-west-in[o]"
  | .west => namespaceReset "c43-r1-reset-arrive[o]"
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
    "c43-r1-reset-tail-fork[o]" else "c43-r1-reset-arrive[o]"))
  else if d = zm then some (firstLabel (if first then .lowerFirst else .lowerMiddle))
  else if d = zp then some (firstLabel .head) else none


abbrev ResetRole := (Sigma fun p : ResetPhase => Fin (points p).length) ⊕ Bool

def faces : ResetRole → PhysicalTile 3 String
  | .inl ⟨p,i⟩ => resetTile p i
  | .inr first => resetFork first

def recipe : Recipe String where
  RawIndex := ResetRole
  faces := faces

def family : Family String := recipe.family

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

/-- This is the physical head awaited by the final odd Q6 station. -/
def headTile : PhysicalTile 3 String := resetTile .tail ⟨0, by decide⟩

theorem head_receives : headTile ym = some resetEntry := by decide +kernel

/-- A fixed prefix character separates every private reset wire from the
public entry wire, independently of the path phase or edge number. -/
private theorem prefix7_ne_entry (pre tail : String)
    (hlen : 7 < pre.toList.length)
    (hchar : pre.toList[7]? = some 'Q') :
    pre ++ tail ≠ resetEntry := by
  intro h
  have hc := congrArg (fun s : String => s.toList[7]?) h
  rw [String.toList_append, List.getElem?_append_left hlen, hchar] at hc
  have he : resetEntry.toList[7]? = some 'r' := by decide
  rw [he] at hc
  cases hc

private theorem namespaceReset_ne_entry (l : String) : namespaceReset l ≠ resetEntry := by
  unfold namespaceReset
  simp only [String.append_assoc]
  exact prefix7_ne_entry _ _ (by decide) (by decide)

private theorem edge_ne_entry (p : ResetPhase) (k : Nat) : edge p k ≠ resetEntry :=
  namespaceReset_ne_entry _

private theorem finalLabel_ne_entry (p : ResetPhase) : finalLabel p ≠ resetEntry := by
  cases p <;> first | exact namespaceReset_ne_entry _ | decide

private theorem firstLabel_entry_iff (p : ResetPhase) :
    firstLabel p = resetEntry ↔ p = .tail := by
  cases p <;> simp [firstLabel, namespaceReset_ne_entry]

/-- A serial reset tile can expose the public entry label only at the
first position of the tail phase. No path enumeration is used. -/
theorem resetTile_entry_source (p : ResetPhase) (i : Fin (points p).length)
    (d : Direction 3) (h : resetTile p i d = some resetEntry) :
    p = .tail ∧ i.val = 0 := by
  by_cases hi : i.val = 0
  · simp only [resetTile, hi, if_pos] at h
    split_ifs at h <;>
      simp only [Option.some.injEq, edge_ne_entry, finalLabel_ne_entry, reduceCtorEq] at h
    all_goals exact ⟨(firstLabel_entry_iff p).mp h, hi⟩
  · simp only [resetTile, hi, if_false] at h
    split_ifs at h <;>
      simp only [Option.some.injEq, edge_ne_entry, finalLabel_ne_entry, reduceCtorEq] at h

private theorem resetFork_ne_entry (b : Bool) (d : Direction 3) :
    resetFork b d ≠ some resetEntry := by
  intro h
  cases b <;> simp only [resetFork, Bool.false_eq_true, if_false, if_true, firstLabel] at h <;>
    split_ifs at h <;> simp_all only [Option.some.injEq, namespaceReset_ne_entry, reduceCtorEq]

/-- Exact family-local receiver exclusion for the completed station's
public entry wire: the working-reset head is the sole physical receiver.
Other odd-stock families still need their own exclusion lemmas. -/
theorem entry_fibre : family.fibre ym (some resetEntry) = {headTile} := by
  ext t
  rw [mem_fibre_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl, he⟩
    rcases r with ⟨p,i⟩ | b
    · obtain ⟨hp,hi⟩ := resetTile_entry_source p i ym he
      subst p
      have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
      subst i
      rfl
    · exact False.elim (resetFork_ne_entry b ym he)
  · rintro rfl
    exact ⟨.inl ⟨.tail, ⟨0, by decide⟩⟩, rfl, head_receives⟩

private theorem return_lab_ne_entry (phase : String) (i : Nat) :
    Q6StructuralReturn.lab phase i ≠ resetEntry := by
  unfold Q6StructuralReturn.lab
  simp only [String.append_assoc]
  exact prefix7_ne_entry _ _ (by decide) (by decide)

private theorem return_spell_ne_entry (p : Q6StructuralReturn.Port) :
    Q6StructuralReturn.spell p ≠ resetEntry := by
  cases p with
  | entrance i => exact return_lab_ne_entry _ _
  | middle i => exact return_lab_ne_entry _ _
  | terminal i => exact return_lab_ne_entry _ _
  | forkIn => decide
  | continuePort => decide
  | stopPort => decide
  | fromHead => decide
  | toQ0 => decide

/-- The adjacent odd periodic-return family contributes no receiver of
the reset entry wire, by its source namespace rather than stock rows. -/
theorem return_entry_fibre_empty (d : Direction 3) :
    Q6StructuralReturn.family.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ Q6StructuralReturn.recipe.family.stock at hs
  rw [Recipe.family_stock] at hs
  obtain ⟨r,hr⟩ := Q6StructuralReturn.mem_stock_iff t |>.mp hs
  subst t
  change (Q6StructuralReturn.typedFaces r d).map Q6StructuralReturn.spell =
    some resetEntry at he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp he
  exact return_spell_ne_entry p hp

/-- Concrete joint-local receiver exclusion across working reset and
periodic return. These are the two source families adjoining the final
station; other odd-stock components must still be discharged separately. -/
theorem reset_return_entry_fibre :
    (family.union Q6StructuralReturn.family).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, entry_fibre, return_entry_fibre_empty, Finset.union_empty]

/-- The final bit of the six-bit END symbol gives a concrete producer
of the completed-station premise below. -/
def lastReader : Q6StructuralState.State :=
  .ending ⟨Q6StructuralState.endWord.take 5, by
    apply Finset.mem_biUnion.mpr
    refine ⟨Q6StructuralState.endWord, Finset.mem_singleton_self _, ?_⟩
    exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩⟩

theorem lastReader_step :
    Q6StructuralTransition.step lastReader false = (false, .done) := by decide

/-- A completed semantic Q6SER station publishes precisely the reset
head's entry wire, matching the source `scan[-1].face('yp')` substitution. -/
theorem completed_fork_head_bond (s : Q6StructuralState.State) (b : Bool)
    (h : (Q6StructuralTransition.step s b).2 = .done) :
    Q6StructuralSpelling.physicalSpell (Q6StructuralStation.forkTile true s b) yp =
      headTile ym := by
  rw [head_receives]
  have hport : Q6StructuralStation.forkTile true s b yp =
      some (.resetStart true .complete) := by
    simp [Q6StructuralStation.forkTile, Q6StructuralStation.resetKey, h,
      yp, Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.zp]
  change (Q6StructuralStation.forkTile true s b yp).map
    Q6StructuralSpelling.labelSpell = some resetEntry
  rw [hport]
  rfl

end Tile.Section4.Round3.Q6StructuralWorkingReset
#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.mem_fibre_iff
#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.head_receives
#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.completed_fork_head_bond

#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.lastReader_step

#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.resetTile_entry_source
#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.return_entry_fibre_empty
#print axioms Tile.Section4.Round3.Q6StructuralWorkingReset.reset_return_entry_fibre
