/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralWorkingReset
public import Tile.Section4.Round3.Q6StructuralOddFamily

@[expose] public section


/-!
# Odd Q6SER reset-entry exclusions

The final station's RouteOK obligation in `PassDriverQ6ser` needs its
working-reset head to be the unique receiver of the public reset-entry
wire. `WorkingReset` settles reset and periodic return. This module excludes
the actual odd BACKWRITE component by its three source label forms, then
extends the concrete joint fibre. Other odd-stock components remain separate.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralReader (Label GuidePort)
open Tile.Section4.Round3.Q6StructuralBackwrite
open Tile.Section4.Round3.Q6StructuralSpelling
open Tile.Section4.Round3.Q6StructuralWorkingReset (resetEntry headTile)
open Tile.Section4.Round3.Q6StructuralReturn (ym)

/-- A character inside a fixed prefix separates the full spelling, without
reducing its symbolic suffix or any state-name representation. -/
private theorem prefix_ne_entry (k : Nat) (pre tail : String)
    (hlen : k < pre.toList.length)
    (hchar : pre.toList[k]? ≠ resetEntry.toList[k]?) : pre ++ tail ≠ resetEntry := by
  intro h
  have hc := congrArg (fun text : String => text.toList[k]?) h
  rw [String.toList_append, List.getElem?_append_left hlen] at hc
  exact hchar hc

private theorem spell_backwriteEdge_ne_entry (i : Fin 533) :
    labelSpell (.backwriteEdge i) ≠ resetEntry := by
  change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") ≠ resetEntry
  rw [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem spell_markIn_ne_entry (p : Bool) (s : Q6StructuralState.State) :
    labelSpell (.markIn p s) ≠ resetEntry := by
  change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") ≠ resetEntry
  rw [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem spell_markEdge_ne_entry (p : Bool) (s : Q6StructuralState.State) (i : Nat) :
    labelSpell (.markEdge p s i) ≠ resetEntry := by
  change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++
    toString i ++ "]") ≠ resetEntry
  simp only [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem spell_guide_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (port : GuidePort) : labelSpell (.guide p s port) ≠ resetEntry := by
  cases port with
  | entrance =>
      change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++
        Q6StructuralState.sourceName s ++ "]") ≠ resetEntry
      simp only [String.append_assoc]
      apply prefix_ne_entry 7 <;> decide
  | edge i =>
      change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++
        Q6StructuralState.sourceName s ++ "," ++ toString i.val ++ "]") ≠ resetEntry
      simp only [String.append_assoc]
      apply prefix_ne_entry 7 <;> decide
  | fork =>
      change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
        Q6StructuralState.sourceName s ++ "]") ≠ resetEntry
      simp only [String.append_assoc]
      apply prefix_ne_entry 7 <;> decide

private theorem spell_doubleIn_ne_entry (p : Bool) (s : Q6StructuralState.State) (b : Bool) :
    labelSpell (.doubleIn p s b) ≠ resetEntry := by
  change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++
    Q6StructuralState.sourceName s ++ "," ++ bitSpell b ++ "]") ≠ resetEntry
  simp only [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem spell_doubleOut_ne_entry (p : Bool) (s : Q6StructuralState.State) (b : Bool) :
    labelSpell (.doubleOut p s b) ≠ resetEntry := by
  change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++
    Q6StructuralState.sourceName s ++ "," ++ bitSpell b ++ "]") ≠ resetEntry
  simp only [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem spell_doubleEdge_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (b : Bool) (i : Fin 29) : labelSpell (.doubleEdge p s b i) ≠ resetEntry := by
  change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++
    Q6StructuralState.sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++ "]") ≠
      resetEntry
  simp only [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem incoming_ne_entry (i : Fin 534) : labelSpell (incoming i) ≠ resetEntry := by
  unfold incoming
  split_ifs
  · decide
  · exact spell_backwriteEdge_ne_entry _

private theorem outgoing_ne_entry (i : Fin 534) : labelSpell (outgoing i) ≠ resetEntry := by
  unfold outgoing
  split_ifs
  · exact spell_backwriteEdge_ne_entry _
  · decide

/-- No odd BACKWRITE tile exposes the reset-entry label on any face.
The argument splits only entrance/internal/exit labels and the two path
faces, never the 534 geometric positions or generated stock rows. -/
theorem backwrite_no_entry (i : Fin 534) (d : Direction 3) :
    physicalSpell (backwriteTile i) d ≠ some resetEntry := by
  intro h
  unfold physicalSpell backwriteTile at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      incoming_ne_entry, outgoing_ne_entry, reduceCtorEq] at h

/-- The existing odd BACKWRITE source roles, quotiented by physical keys. -/
def backwriteRecipe : Recipe String where
  RawIndex := Fin 534
  faces := fun i => physicalSpell (backwriteTile i)

def backwriteFamily : Family String := backwriteRecipe.family

private def triggerState : Q6StructuralState.State :=
  .body ⟨[false,false], by
    apply Finset.mem_biUnion.mpr
    refine ⟨Q6StructuralState.separatorWord false, Finset.mem_insert_self _ _, ?_⟩
    exact Finset.mem_image.mpr ⟨2, by decide, rfl⟩⟩

/-- Every tile being excluded here occurs in the real odd trigger station,
so this component is a subfamily of the odd station stock. -/
theorem backwrite_stock_subset_odd :
    backwriteFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ backwriteRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  change Fin 534 at i
  let q := backwritePoint i
  have hm : (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2, backwriteTile i) ∈
      backwritePiece := by
    apply List.mem_map.mpr
    exact ⟨i, by simp, rfl⟩
  have hc : Q6StructuralTransition.isTrigger triggerState false = true := by decide
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨triggerState, false, Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
    backwriteTile i, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  rw [List.mem_append]
  left
  rw [List.mem_append]
  left
  rw [List.mem_append]
  right
  simpa only [hc, if_true] using hm

/-- Exact empty receiver fibre for the BACKWRITE component of the odd
station stock. This is an unconditional source-family exclusion. -/
theorem backwrite_entry_fibre_empty (d : Direction 3) :
    backwriteFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ backwriteRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨i,rfl⟩ := hs
  exact backwrite_no_entry i d he

/-- Extending reset and periodic return with the actual odd BACKWRITE
family preserves the singleton receiver required at the final-station seam.
This does not assert exclusion for the rest of the odd or full-U4 stock. -/
theorem reset_return_backwrite_entry_fibre :
    ((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, Q6StructuralWorkingReset.reset_return_entry_fibre,
    backwrite_entry_fibre_empty, Finset.union_empty]


/-! ## Tail-station marker summand

The marker is the source `marker` term added by `odd.inventory` precisely
when the current state has tail class. The index retains that condition;
no unreachable arbitrary successor-state stock is substituted for it.
-/

private theorem marker_incoming_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (i : Fin 90) :
    labelSpell (Q6StructuralTail.markerIncoming p s i) ≠ resetEntry := by
  unfold Q6StructuralTail.markerIncoming
  split_ifs
  · exact spell_markIn_ne_entry p s
  · exact spell_markEdge_ne_entry p s _

private theorem marker_outgoing_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (i : Fin 90) :
    labelSpell (Q6StructuralTail.markerOutgoing p s i) ≠ resetEntry := by
  unfold Q6StructuralTail.markerOutgoing
  split_ifs
  · exact spell_markEdge_ne_entry p s _
  · exact spell_guide_ne_entry p s .entrance

/-- Every marker role excludes the reset-entry wire on every face.
Only its incoming/outgoing label forms are inspected, not its 90 positions. -/
theorem marker_no_entry (p : Bool) (s : Q6StructuralState.State)
    (i : Fin 90) (d : Direction 3) :
    physicalSpell (Q6StructuralTail.markerTile p s i) d ≠ some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralTail.markerTile at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      marker_incoming_ne_entry, marker_outgoing_ne_entry, reduceCtorEq] at h

/-- Actual tail stations, carrying precisely the source condition for
installing the marker. The written bit chooses the successor's guide port. -/
abbrev TailInput := { sb : Q6StructuralState.State × Bool //
  Q6StructuralTransition.hasTail sb.1 = true }
abbrev MarkerRole := TailInput × Fin 90
opaque markerRoleFintype : Fintype MarkerRole := inferInstance

def markerRecipe : Recipe String where
  RawIndex := MarkerRole
  finite := markerRoleFintype
  faces := fun i => physicalSpell (Q6StructuralTail.markerTile true
    (Q6StructuralTransition.step i.1.val.1 i.1.val.2).2 i.2)

def markerFamily : Family String := markerRecipe.family

/-- The marker family is a component of the existing odd station source,
with tail classification retained rather than discarded by the producer. -/
theorem marker_stock_subset_odd :
    markerFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ markerRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change MarkerRole at r
  let next := (Q6StructuralTransition.step r.1.val.1 r.1.val.2).2
  let q := Q6StructuralTail.markerPoint r.2
  have hm : (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
      Q6StructuralTail.markerTile true next r.2) ∈
      Q6StructuralTail.markerPiece true next := by
    apply List.mem_map.mpr
    exact ⟨r.2, by simp, rfl⟩
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨r.1.val.1, r.1.val.2, Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
    Q6StructuralTail.markerTile true next r.2, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  rw [List.mem_append]
  left
  rw [List.mem_append]
  left
  rw [List.mem_append]
  left
  rw [List.mem_append]
  right
  simpa only [r.1.property, if_true] using hm

/-- Exact empty reset-entry fibre for the actual tail-station marker family. -/
theorem marker_entry_fibre_empty (d : Direction 3) :
    markerFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ markerRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact marker_no_entry true _ r.2 d he

/-- The final-station reset-head receiver clause survives adjoining the
actual tail-station markers to reset, periodic return and BACKWRITE.
This is still a component-level joint, not the whole odd station stock. -/
theorem reset_return_backwrite_marker_entry_fibre :
    (((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_return_backwrite_entry_fibre,
    marker_entry_fibre_empty, Finset.union_empty]

/-! ## Directional fork exclusion

The actual station fork intentionally publishes reset entry on `yp` when
its successor is done. Only `ym`, the receiving face in the reset-head
clause, is excluded here. The source fork and its output remain unchanged.
-/

/-- Every source fork has an empty `ym` face. This directional statement
preserves the intentional completed-fork reset output on `yp`. -/
theorem fork_ym_empty (p : Bool) (s : Q6StructuralState.State) (b : Bool) :
    physicalSpell (Q6StructuralStation.forkTile p s b) ym = none := by
  simp [physicalSpell, Q6StructuralStation.forkTile, ym,
    Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.yp]

opaque forkRoleFintype : Fintype (Q6StructuralState.State × Bool) := inferInstance

/-- The actual odd fork roles, with one role for every current state/input. -/
def forkRecipe : Recipe String where
  RawIndex := Q6StructuralState.State × Bool
  finite := forkRoleFintype
  faces := fun sb => physicalSpell (Q6StructuralStation.forkTile true sb.1 sb.2)

def forkFamily : Family String := forkRecipe.family

/-- Every semantic fork occurs as the final cell of its odd station. -/
theorem fork_stock_subset_odd :
    forkFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ forkRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨sb,rfl⟩ := ht
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨sb.1, sb.2, Tile.Checker.TreeStock.pos 31 1 0,
    Q6StructuralStation.forkTile true sb.1 sb.2, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_right
  exact List.mem_cons_self

/-- Forks cannot receive reset entry on `ym`; no claim is made on `yp`. -/
theorem fork_entry_ym_fibre_empty :
    forkFamily.fibre ym (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ forkRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨sb,rfl⟩ := hs
  change physicalSpell (Q6StructuralStation.forkTile true sb.1 sb.2) ym =
    some resetEntry at he
  rw [fork_ym_empty] at he
  contradiction

/-- Adjoining actual odd forks preserves the concrete reset-head receiver
fibre on `ym`, while completed forks still publish its wire on `yp`. -/
theorem reset_return_backwrite_marker_fork_entry_fibre :
    ((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_return_backwrite_marker_entry_fibre,
    fork_entry_ym_fibre_empty, Finset.union_empty]

/-! ## Patched station guides

Each actual station contributes the 63 source guide roles after
`firstGuideTile` applies its tail/trigger entrance repair. The source
conditionals are retained, including the BACKWRITE-resume branch.
-/

private theorem guide_label_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (port : GuidePort) : labelSpell (.guide p s port) ≠ resetEntry := by
  exact spell_guide_ne_entry p s port

private theorem resume_ne_entry : labelSpell .backwriteResume ≠ resetEntry := by decide

/-- Raw guide faces use only guide-port labels, independent of position. -/
theorem guide_no_entry (p : Bool) (s : Q6StructuralState.State)
    (i : Fin 63) (d : Direction 3) :
    physicalSpell (Q6StructuralGuide.guideTile p s i) d ≠ some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralGuide.guideTile at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      guide_label_ne_entry, reduceCtorEq] at h

/-- The entrance repair preserves reset-entry exclusion: it only erases a
face or installs a guide entrance / BACKWRITE-resume wire. -/
theorem firstGuide_no_entry (p : Bool) (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStation.firstGuideTile p s b q t) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStation.firstGuideTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      guide_label_ne_entry, resume_ne_entry, reduceCtorEq] at h)
  all_goals exact ht d h

abbrev GuideRole := (Q6StructuralState.State × Bool) × Fin 63
opaque guideRoleFintype : Fintype GuideRole := inferInstance

/-- The source guide role after the station's exact entrance repair. -/
def patchedGuideRoleTile (r : GuideRole) : PhysicalTile 3 Label :=
  let q := Q6StructuralGuide.thisPoint r.2
  Q6StructuralStation.firstGuideTile true r.1.1 r.1.2
    (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2)
    (Q6StructuralGuide.guideTile true
      (Q6StructuralTransition.step r.1.1 r.1.2).2 r.2)

/-- Physical-key quotient of exactly the patched 63 guide roles per station. -/
def patchedGuideRecipe : Recipe String where
  RawIndex := GuideRole
  finite := guideRoleFintype
  faces := fun r => physicalSpell (patchedGuideRoleTile r)

def patchedGuideFamily : Family String := patchedGuideRecipe.family

/-- Every patched guide role occurs in the actual odd station source. -/
theorem patchedGuide_stock_subset_odd :
    patchedGuideFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ patchedGuideRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change GuideRole at r
  let q := Q6StructuralGuide.thisPoint r.2
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨r.1.1, r.1.2, Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
    patchedGuideRoleTile r, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
    Q6StructuralGuide.guideTile true (Q6StructuralTransition.step r.1.1 r.1.2).2 r.2),
    ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨r.2, by simp, rfl⟩

/-- All faces of the actual patched guide family exclude reset entry. -/
theorem patchedGuide_entry_fibre_empty (d : Direction 3) :
    patchedGuideFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ patchedGuideRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact firstGuide_no_entry true _ _ _ _ (guide_no_entry true _ r.2) d he

/-- Adjoining the actual patched guide summand preserves the reset-head
receiver singleton for the concrete component union. Native station tiles
and other odd-stock summands remain outside this union. -/
theorem reset_joint_with_guide_entry_fibre :
    (((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_return_backwrite_marker_fork_entry_fibre,
    patchedGuide_entry_fibre_empty, Finset.union_empty]

/-! ## Odd tail double-store summand

The odd source installs `doublePiece` only in tail-classified stations.
Its 30 roles are the repaired odd route, distinct from the even 28-cell
source. The construction below preserves both that index and tail condition.
-/

private theorem double_incoming_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (b : Bool) (i : Fin 30) :
    labelSpell (Q6StructuralTail.doubleIncoming p s b i) ≠ resetEntry := by
  unfold Q6StructuralTail.doubleIncoming
  split_ifs
  · exact spell_doubleIn_ne_entry p s b
  · exact spell_doubleEdge_ne_entry p s b _

private theorem double_outgoing_ne_entry (p : Bool) (s : Q6StructuralState.State)
    (b : Bool) (i : Fin 30) :
    labelSpell (Q6StructuralTail.doubleOutgoing p s b i) ≠ resetEntry := by
  unfold Q6StructuralTail.doubleOutgoing
  split_ifs
  · exact spell_doubleEdge_ne_entry p s b _
  · exact spell_doubleOut_ne_entry p s b

/-- All odd double-store role faces exclude reset entry by their incoming,
internal and outgoing label forms, independently of geometric position. -/
theorem double_no_entry (p : Bool) (s : Q6StructuralState.State)
    (b : Bool) (i : Fin 30) (d : Direction 3) :
    physicalSpell (Q6StructuralTail.doubleTile p s b i) d ≠ some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralTail.doubleTile at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      double_incoming_ne_entry, double_outgoing_ne_entry, reduceCtorEq] at h

abbrev DoubleRole := TailInput × Fin 30
opaque doubleRoleFintype : Fintype DoubleRole := inferInstance

/-- Exactly the odd tail double-store source roles, retaining hasTail=true. -/
def doubleRecipe : Recipe String where
  RawIndex := DoubleRole
  finite := doubleRoleFintype
  faces := fun r => physicalSpell
    (Q6StructuralTail.doubleTile true r.1.val.1 r.1.val.2 r.2)

def doubleFamily : Family String := doubleRecipe.family

/-- Every tail double-store role belongs to nativePiece in its actual odd
station; no non-tail or even-source role is added to the component stock. -/
theorem double_stock_subset_odd :
    doubleFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ doubleRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change DoubleRole at r
  let y := Q6StructuralStore.sourceStoreY
    (Q6StructuralTransition.step r.1.val.1 r.1.val.2).1 + 1
  let q := Q6StructuralTail.doublePoint y r.2
  have hd : (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
      Q6StructuralTail.doubleTile true r.1.val.1 r.1.val.2 r.2) ∈
      Q6StructuralTail.doublePiece true r.1.val.1 r.1.val.2 := by
    apply List.mem_map.mpr
    exact ⟨r.2, by simp, rfl⟩
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨r.1.val.1, r.1.val.2, Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2,
    Q6StructuralTail.doubleTile true r.1.val.1 r.1.val.2 r.2, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Q6StructuralStation.nativePiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simpa only [r.1.property, if_true] using hd

/-- Exact empty reset-entry fibre for the actual odd tail double-store. -/
theorem double_entry_fibre_empty (d : Direction 3) :
    doubleFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ doubleRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact double_no_entry true _ _ r.2 d he

/-- The concrete joint receiver remains the reset head after adjoining the
actual odd tail double-store. Other native station components remain open. -/
theorem reset_joint_with_double_entry_fibre :
    ((((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).union doubleFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_joint_with_guide_entry_fibre,
    double_entry_fibre_empty, Finset.union_empty]

/-! ## Odd reader roles

These are the eight source reader roles, with odd parity fixed. Tail
wrapping is applied exactly as in `readerTile`: the LU `zm` input is
excluded from wrapping. No even entry-route claim is needed here.
-/

private theorem northBase_ne_entry (raw : String) : northBase raw ≠ resetEntry := by
  change ("c43-r1-north[north17[base," ++ raw ++ "]]") ≠ resetEntry
  rw [String.append_assoc]
  apply prefix_ne_entry 7 <;> decide

private theorem north_ne_entry (port : Q6StructuralReader.NorthPort) :
    labelSpell (.north port) ≠ resetEntry := by
  cases port with
  | bridge tr number outgoing =>
      change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") ≠ resetEntry
      simp only [String.append_assoc]
      apply prefix_ne_entry 7 <;> decide
  | _ => exact northBase_ne_entry _

private theorem downDown_ne_entry (l : Label) :
    labelSpell (.downDown l) ≠ resetEntry := by
  change ("z9-down[z9-down[" ++ labelSpell l ++ "]]") ≠ resetEntry
  rw [String.append_assoc]
  apply prefix_ne_entry 0 <;> decide

/-- The raw reader uses only north-port labels, for every semantic role. -/
theorem rawReader_no_entry (s : Q6StructuralState.State) (b : Bool)
    (role : Q6StructuralReader.Role) (d : Direction 3) :
    physicalSpell (Q6StructuralReader.rawTile true s b role) d ≠ some resetEntry := by
  intro h
  cases b <;> cases role <;>
    simp only [physicalSpell, Q6StructuralReader.rawTile, Bool.false_eq_true,
      if_false, if_true] at h <;>
    split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      north_ne_entry, reduceCtorEq] at h

/-- Odd reader faces exclude reset entry, retaining the source's unwrapped
LU `zm` exception at tail states. Parity is fixed to odd throughout. -/
theorem reader_no_entry (s : Q6StructuralState.State) (b : Bool)
    (role : Q6StructuralReader.Role) (d : Direction 3) :
    physicalSpell (Q6StructuralReader.readerTile true s b role) d ≠ some resetEntry := by
  intro h
  simp only [physicalSpell, Q6StructuralReader.readerTile, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, if_false] at h
  split_ifs at h
  · cases hr : Q6StructuralReader.rawTile true s b role d <;>
      simp [hr, downDown_ne_entry] at h
  · exact rawReader_no_entry s b role d h

abbrev ReaderRole := (Q6StructuralState.State × Bool) × Q6StructuralReader.Role
opaque readerRoleFintype : Fintype ReaderRole := inferInstance

/-- Exactly the eight semantic reader roles for each odd station/input. -/
def readerRecipe : Recipe String where
  RawIndex := ReaderRole
  finite := readerRoleFintype
  faces := fun r => physicalSpell (Q6StructuralReader.readerTile true r.1.1 r.1.2 r.2)

def readerFamily : Family String := readerRecipe.family

/-- Every odd reader role occurs through readerPiece in nativePiece. -/
theorem reader_stock_subset_odd :
    readerFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ readerRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change ReaderRole at r
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨r.1.1, r.1.2, Q6StructuralReader.readerPos r.1.2 r.2,
    Q6StructuralReader.readerTile true r.1.1 r.1.2 r.2, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Q6StructuralStation.nativePiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨r.2, ?_, rfl⟩
  cases r.2 <;> simp

/-- Exact empty reset-entry fibre for all actual odd reader roles. -/
theorem reader_entry_fibre_empty (d : Direction 3) :
    readerFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ readerRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact reader_no_entry _ _ r.2 d he

/-- Adding actual odd reader roles preserves the concrete reset receiver
joint; remaining native store/return/LO components are not included. -/
theorem reset_joint_with_reader_entry_fibre :
    (((((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).union doubleFamily).union readerFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_joint_with_double_entry_fibre,
    reader_entry_fibre_empty, Finset.union_empty]

/-! ## Odd patched LO singleton

The odd LO tail has one role per state/input. Its source position is passed
through northShift before nativeLoTile applies the tail/trigger patch.
North labels, wrapping, and the three patch-label classes are separated below.
-/

private theorem markIn_ne_entry (p : Bool) (s : Q6StructuralState.State) :
    labelSpell (.markIn p s) ≠ resetEntry := by
  exact spell_markIn_ne_entry p s

private theorem backwriteIn_ne_entry : labelSpell .backwriteIn ≠ resetEntry := by decide

/-- The source tail wrapper cannot introduce a reset-entry label. -/
theorem wrapNative_no_entry (s : Q6StructuralState.State) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStation.wrapNative s t) d ≠ some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStation.wrapNative at h
  split_ifs at h
  · cases hr : t d <;> simp [hr, downDown_ne_entry] at h
  · exact ht d h

/-- LO patching installs only a guide entrance, marker entrance, or BACKWRITE
entrance; it otherwise erases a face or preserves the wrapped north tile. -/
theorem nativeLo_no_entry (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStation.nativeLoTile true s b q t) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStation.nativeLoTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      guide_label_ne_entry, markIn_ne_entry, backwriteIn_ne_entry, reduceCtorEq] at h)
  all_goals exact wrapNative_no_entry s t ht d h

private theorem northPair_no_entry (a z : Direction 3)
    (ga gz : Q6StructuralReader.NorthPort) (d : Direction 3) :
    physicalSpell (Q6StructuralStore.tile2 a (.north ga) z (.north gz)) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStore.tile2 at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      north_ne_entry, reduceCtorEq] at h

/-- The actual odd singleton LO tile after its source position shift and
station patch, with no replacement of the source conditionals. -/
def oddLoRoleTile (sb : Q6StructuralState.State × Bool) : PhysicalTile 3 Label :=
  let next := (Q6StructuralTransition.step sb.1 sb.2).2
  let y := Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step sb.1 sb.2).1
  Q6StructuralStation.nativeLoTile true sb.1 sb.2
    (Q6StructuralStationShift.northShift y (Tile.Checker.TreeStock.pos 7 1 0))
    (Q6StructuralStore.tile2 Tile.Checker.TreeStock.xm (.north (.lo true next 0))
      Tile.Checker.TreeStock.zp (.north (.lo true next 3)))

/-- Physical-key quotient of the actual odd patched LO singleton roles. -/
def oddLoRecipe : Recipe String where
  RawIndex := Q6StructuralState.State × Bool
  finite := forkRoleFintype
  faces := fun sb => physicalSpell (oddLoRoleTile sb)

def oddLoFamily : Family String := oddLoRecipe.family

/-- The odd patched LO family occurs through shiftedLoTail in nativePiece. -/
theorem oddLo_stock_subset_odd :
    oddLoFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ oddLoRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨sb,rfl⟩ := ht
  let y := Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step sb.1 sb.2).1
  let q := Q6StructuralStationShift.northShift y (Tile.Checker.TreeStock.pos 7 1 0)
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨sb.1, sb.2, q, oddLoRoleTile sb, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Q6StructuralStation.nativePiece
  apply List.mem_append_right
  simp [Q6StructuralStationShift.shiftedLoTail, Q6StructuralNativeReturn.oddLoTail,
    oddLoRoleTile, q, y]

/-- All faces of the actual odd patched LO singleton exclude reset entry. -/
theorem oddLo_entry_fibre_empty (d : Direction 3) :
    oddLoFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ oddLoRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨sb,rfl⟩ := hs
  exact nativeLo_no_entry _ _ _ _ (northPair_no_entry _ _ _ _) d he

/-- The concrete joint remains a singleton after adjoining actual odd LO
roles. Shifted store and return components are still outside this joint. -/
theorem reset_joint_with_oddLo_entry_fibre :
    ((((((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).union doubleFamily).union readerFamily).union
      oddLoFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_joint_with_reader_entry_fibre,
    oddLo_entry_fibre_empty, Finset.union_empty]

/-! ## Actual shifted odd returns

Normal roles are source return-path indices; bridge roles additionally carry
the exact crossesDown=true condition that inserts them. Both are passed
through nativeReturnTile at their actual shifted positions. Store roles
are not part of this construction.
-/

private theorem doubleOut_ne_entry (s : Q6StructuralState.State) (b : Bool) :
    labelSpell (.doubleOut true s b) ≠ resetEntry := by
  exact spell_doubleOut_ne_entry true s b

/-- The tail return patch only erases its old input or installs doubleOut. -/
theorem nativeReturn_no_entry (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStation.nativeReturnTile true s b q t) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStation.nativeReturnTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      doubleOut_ne_entry, reduceCtorEq] at h)
  all_goals exact wrapNative_no_entry s t ht d h

/-- Raw odd return labels are north ports, including the final LO0 port. -/
theorem rawReturn_no_entry (s : Q6StructuralState.State) (b : Bool)
    (i : Fin (Q6StructuralNativeReturn.returnPoints true
      (Q6StructuralTransition.step s b).1).length) (d : Direction 3) :
    physicalSpell (Q6StructuralNativeReturn.returnTile true s b i) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralNativeReturn.returnTile at h
  split_ifs at h <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq,
      north_ne_entry, reduceCtorEq] at h

/-- The return shift inserts only north bridge ports into a raw return tile. -/
theorem shiftedReturn_no_entry (s : Q6StructuralState.State) (b : Bool)
    (i : Fin (Q6StructuralNativeReturn.returnPoints true
      (Q6StructuralTransition.step s b).1).length) (d : Direction 3) :
    physicalSpell (Q6StructuralStationShift.shiftedReturnTile true s b i) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStationShift.shiftedReturnTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      north_ne_entry, reduceCtorEq] at h)
  all_goals exact rawReturn_no_entry s b i d h

abbrev ReturnPathRole := (sb : Q6StructuralState.State × Bool) ×
  Fin (Q6StructuralNativeReturn.returnPoints true
    (Q6StructuralTransition.step sb.1 sb.2).1).length
abbrev ReturnBridgeRole := { r : ReturnPathRole //
  Q6StructuralStationShift.crossesDown true
    (Q6StructuralTransition.step r.1.1 r.1.2).1 r.2 = true }
abbrev ShiftedReturnRole := ReturnPathRole ⊕ ReturnBridgeRole
opaque shiftedReturnRoleFintype : Fintype ShiftedReturnRole := inferInstance

def returnRoleInput : ShiftedReturnRole → Q6StructuralState.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- Exact translated-path or conditionally inserted bridge source cell. -/
def shiftedReturnRoleCell : ShiftedReturnRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let w := (Q6StructuralTransition.step r.1.1 r.1.2).1
      let q := Q6StructuralNativeReturn.returnPoint true w r.2
      (Q6StructuralStationShift.northShift (Q6StructuralStore.sourceStoreY w)
        (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2),
       Q6StructuralStationShift.shiftedReturnTile true r.1.1 r.1.2 r.2)
  | .inr r => Q6StructuralStationShift.returnBridge true r.val.1.1 r.val.1.2

/-- Every role is present in shiftedReturnPiece; bridge roles retain the
source predicate instead of installing an unconditional extra bridge. -/
theorem shiftedReturnRole_mem (r : ShiftedReturnRole) :
    shiftedReturnRoleCell r ∈ Q6StructuralStationShift.shiftedReturnPiece true
      (returnRoleInput r).1 (returnRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.2, by exact List.mem_finRange r.2, ?_⟩
      change shiftedReturnRoleCell (.inl r) ∈ _
      split_ifs <;> simp [shiftedReturnRoleCell, returnRoleInput]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.val.2, by exact List.mem_finRange r.val.2, ?_⟩
      simp only [returnRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr rfl

/-- The source role after its actual tail return patch. -/
def shiftedReturnRoleTile (r : ShiftedReturnRole) : PhysicalTile 3 Label :=
  Q6StructuralStation.nativeReturnTile true (returnRoleInput r).1 (returnRoleInput r).2
    (shiftedReturnRoleCell r).1 (shiftedReturnRoleCell r).2

/-- Physical-key quotient of the exact shifted odd return roles. -/
def shiftedReturnRecipe : Recipe String where
  RawIndex := ShiftedReturnRole
  finite := shiftedReturnRoleFintype
  faces := fun r => physicalSpell (shiftedReturnRoleTile r)

def shiftedReturnFamily : Family String := shiftedReturnRecipe.family

/-- Exact source inclusion through the patched shiftedReturnPiece summand. -/
theorem shiftedReturn_stock_subset_odd :
    shiftedReturnFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ shiftedReturnRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨(returnRoleInput r).1, (returnRoleInput r).2,
    (shiftedReturnRoleCell r).1, shiftedReturnRoleTile r, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Q6StructuralStation.nativePiece
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨shiftedReturnRoleCell r, shiftedReturnRole_mem r, rfl⟩

/-- Every translated or inserted-bridge return role excludes reset entry. -/
theorem shiftedReturnRole_no_entry (r : ShiftedReturnRole) (d : Direction 3) :
    physicalSpell (shiftedReturnRoleTile r) d ≠ some resetEntry := by
  apply nativeReturn_no_entry
  intro e
  cases r with
  | inl r => exact shiftedReturn_no_entry _ _ r.2 e
  | inr r => exact northPair_no_entry _ _ _ _ e

/-- Exact empty reset-entry fibre of the actual odd shifted-return family. -/
theorem shiftedReturn_entry_fibre_empty (d : Direction 3) :
    shiftedReturnFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ shiftedReturnRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact shiftedReturnRole_no_entry r d he

/-- Adjoining actual shifted-return roles preserves the concrete singleton
receiver. The shifted-store component is still outside this joint. -/
theorem reset_joint_with_return_entry_fibre :
    (((((((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).union doubleFamily).union readerFamily).union
      oddLoFamily).union shiftedReturnFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_joint_with_oddLo_entry_fibre,
    shiftedReturn_entry_fibre_empty, Finset.union_empty]

/-! ## Actual shifted odd stores

The source grammar has four initial roles, a dependent north-run, and six
odd terminal roles. A separate bridge role carries exactly the source
position predicate. The shift and tail patch are applied without changing
those constructors. Reverse coverage is a separate theorem layer.
-/

set_option backward.isDefEq.respectTransparency false in
inductive StoreInitialRole where
  | start | second | bridgeStart | northCorner
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive StoreTerminalRole where
  | topDrop | lowerTurn | eastZero | eastOne | eastDrop | returnPort
  deriving DecidableEq, Fintype

def storeTerminalIndex : StoreTerminalRole → Fin 6
  | .topDrop => 0 | .lowerTurn => 1 | .eastZero => 2
  | .eastOne => 3 | .eastDrop => 4 | .returnPort => 5

abbrev StoreAtom (sb : Q6StructuralState.State × Bool) := StoreInitialRole ⊕
  (Fin (Q6StructuralStore.northRunCount sb.2
    (Q6StructuralTransition.step sb.1 sb.2).1) ⊕ StoreTerminalRole)
abbrev StorePathRole := (sb : Q6StructuralState.State × Bool) × StoreAtom sb

/-- The four source initial cells, retaining their original constructors. -/
def storeInitialCell (sb : Q6StructuralState.State × Bool) :
    StoreInitialRole → Position 3 × PhysicalTile 3 Label
  | .start => (Tile.Checker.TreeStock.pos 0 (Q6StructuralStore.sourceStartY sb.2) 0,
      Q6StructuralStore.startTile true sb.1 sb.2)
  | .second => (Tile.Checker.TreeStock.pos (-1) (Q6StructuralStore.sourceStartY sb.2) 0,
      Q6StructuralStore.startSecondTile true sb.1 sb.2)
  | .bridgeStart => (Tile.Checker.TreeStock.pos (Q6StructuralStore.storeX true)
      (Q6StructuralStore.sourceStartY sb.2) 1, Q6StructuralStore.bridgeStartTile true sb.1 sb.2)
  | .northCorner => (Tile.Checker.TreeStock.pos (Q6StructuralStore.storeX true)
      (Q6StructuralStore.sourceStartY sb.2) 2, Q6StructuralStore.northCornerTile true sb.1 sb.2)

/-- A terminal role selects one of the six source terminal constructors. -/
def storeTerminalCell (sb : Q6StructuralState.State × Bool) (r : StoreTerminalRole) :
    Position 3 × PhysicalTile 3 Label :=
  (Q6StructuralStore.oddTerminal true sb.1 sb.2)[(storeTerminalIndex r).val]'(by
    simpa [Q6StructuralStore.oddTerminal] using (storeTerminalIndex r).isLt)

/-- The raw source store cell selected by its semantic constructor. -/
def rawStoreRoleCell (r : StorePathRole) : Position 3 × PhysicalTile 3 Label :=
  match r.2 with
  | .inl a => storeInitialCell r.1 a
  | .inr (.inl i) =>
      (Tile.Checker.TreeStock.pos (Q6StructuralStore.storeX true)
        (Q6StructuralStore.sourceStartY r.1.2 + 1 + (i.val : Int)) 2,
       Q6StructuralStore.northRunTile true r.1.1 r.1.2 i)
  | .inr (.inr a) => storeTerminalCell r.1 a

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Q6StructuralStore.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Q6StructuralStore.rawStorePiece, rawStoreRoleCell, storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Q6StructuralStore.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Q6StructuralStore.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

/-- Raw store faces are north ports in all source constructors. -/
theorem rawStoreRole_no_entry (r : StorePathRole) (d : Direction 3) :
    physicalSpell (rawStoreRoleCell r).2 d ≠ some resetEntry := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a => cases a <;> exact northPair_no_entry _ _ _ _ d
  | inr a =>
      cases a with
      | inl i => exact northPair_no_entry _ _ _ _ d
      | inr a => cases a <;> exact northPair_no_entry _ _ _ _ d

private theorem doubleIn_ne_entry (s : Q6StructuralState.State) (b : Bool) :
    labelSpell (.doubleIn true s b) ≠ resetEntry := by
  exact spell_doubleIn_ne_entry true s b

/-- The source store shift replaces only north bridge ports. -/
theorem shiftedStore_no_entry (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStationShift.shiftedStoreTile true s b q t) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStationShift.shiftedStoreTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      north_ne_entry, reduceCtorEq] at h)
  all_goals exact ht d h

/-- The tail store patch only erases a face or installs doubleIn. -/
theorem nativeStore_no_entry (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : ∀ d, physicalSpell t d ≠ some resetEntry) (d : Direction 3) :
    physicalSpell (Q6StructuralStation.nativeStoreTile true s b q t) d ≠
      some resetEntry := by
  intro h
  unfold physicalSpell Q6StructuralStation.nativeStoreTile at h
  split_ifs at h <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq,
      doubleIn_ne_entry, reduceCtorEq] at h)
  all_goals exact wrapNative_no_entry s t ht d h

abbrev StoreBridgeRole := { r : StorePathRole //
  (rawStoreRoleCell r).1 = Tile.Checker.TreeStock.pos (Q6StructuralStore.storeX true)
    (Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step r.1.1 r.1.2).1) 2 }
abbrev ShiftedStoreRole := StorePathRole ⊕ StoreBridgeRole
opaque shiftedStoreRoleFintype : Fintype ShiftedStoreRole := by
  classical exact inferInstance

def storeRoleInput : ShiftedStoreRole → Q6StructuralState.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- The exact shifted cell or source-enabled store bridge. -/
def shiftedStoreRoleCell : ShiftedStoreRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let y := Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step r.1.1 r.1.2).1
      (Q6StructuralStationShift.northShift y (rawStoreRoleCell r).1,
       Q6StructuralStationShift.shiftedStoreTile true r.1.1 r.1.2
         (rawStoreRoleCell r).1 (rawStoreRoleCell r).2)
  | .inr r => Q6StructuralStationShift.storeBridge true r.val.1.1 r.val.1.2

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Q6StructuralStationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

def shiftedStoreRoleTile (r : ShiftedStoreRole) : PhysicalTile 3 Label :=
  Q6StructuralStation.nativeStoreTile true (storeRoleInput r).1 (storeRoleInput r).2
    (shiftedStoreRoleCell r).1 (shiftedStoreRoleCell r).2

/-- Physical-key quotient of exactly the semantic shifted-store roles. -/
def shiftedStoreRecipe : Recipe String where
  RawIndex := ShiftedStoreRole
  finite := shiftedStoreRoleFintype
  faces := fun r => physicalSpell (shiftedStoreRoleTile r)

def shiftedStoreFamily : Family String := shiftedStoreRecipe.family

/-- Actual source inclusion through the native store summand. -/
theorem shiftedStore_stock_subset_odd :
    shiftedStoreFamily.stock ⊆ Q6StructuralOddFamily.stringFamily.stock := by
  intro t ht
  change t ∈ shiftedStoreRecipe.family.stock at ht
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  apply (Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mpr
  refine ⟨(storeRoleInput r).1, (storeRoleInput r).2,
    (shiftedStoreRoleCell r).1, shiftedStoreRoleTile r, ?_, rfl⟩
  unfold Q6StructuralStation.stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Q6StructuralStation.nativePiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨shiftedStoreRoleCell r, shiftedStoreRole_mem r, rfl⟩

/-- Every actual shifted-store role excludes reset entry after its tail patch. -/
theorem shiftedStoreRole_no_entry (r : ShiftedStoreRole) (d : Direction 3) :
    physicalSpell (shiftedStoreRoleTile r) d ≠ some resetEntry := by
  apply nativeStore_no_entry
  intro e
  cases r with
  | inl r => exact shiftedStore_no_entry _ _ _ _ (rawStoreRole_no_entry r) e
  | inr r => exact northPair_no_entry _ _ _ _ e

/-- Exact empty reset-entry fibre for the actual shifted odd store family. -/
theorem shiftedStore_entry_fibre_empty (d : Direction 3) :
    shiftedStoreFamily.fibre d (some resetEntry) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,he⟩ := Family.mem_fibre.mp ht
  change t ∈ shiftedStoreRecipe.family.stock at hs
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hs
  obtain ⟨r,rfl⟩ := hs
  exact shiftedStoreRole_no_entry r d he

/-- The concrete source-component joint has the singleton reset receiver.
Coverage of the full existing odd family is not asserted by this theorem. -/
theorem reset_joint_with_store_entry_fibre :
    ((((((((((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      backwriteFamily).union markerFamily).union forkFamily).union
      patchedGuideFamily).union doubleFamily).union readerFamily).union
      oddLoFamily).union shiftedReturnFamily).union shiftedStoreFamily).fibre ym (some resetEntry) = {headTile} := by
  rw [Family.fibre_union, reset_joint_with_return_entry_fibre,
    shiftedStore_entry_fibre_empty, Finset.union_empty]

end Tile.Section4.Round3.Q6StructuralResetReceivers
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.backwrite_no_entry
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.backwrite_entry_fibre_empty
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_return_backwrite_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.backwrite_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.marker_no_entry
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.marker_stock_subset_odd
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.marker_entry_fibre_empty
#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_return_backwrite_marker_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.fork_ym_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.fork_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.fork_entry_ym_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_return_backwrite_marker_fork_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.guide_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.firstGuide_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.patchedGuide_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.patchedGuide_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_guide_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.double_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.double_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.double_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_double_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.rawReader_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reader_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reader_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reader_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_reader_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.wrapNative_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.nativeLo_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.oddLo_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.oddLo_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_oddLo_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.nativeReturn_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.rawReturn_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedReturn_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedReturnRole_mem

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedReturn_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedReturnRole_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedReturn_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_return_entry_fibre

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.rawStoreRole_mem

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.rawStoreRole_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedStore_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.nativeStore_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedStoreRole_mem

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedStore_stock_subset_odd

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedStoreRole_no_entry

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.shiftedStore_entry_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralResetReceivers.reset_joint_with_store_entry_fibre
