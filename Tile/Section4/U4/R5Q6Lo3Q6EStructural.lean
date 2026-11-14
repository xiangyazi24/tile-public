/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralLo3Core
public import Tile.Section4.Round3.Q6StructuralEvenStation

@[expose] public section


/-!
Source-primary Q6E. The source union has the direct-even station, the retained
seal path, and the two repaired PROBE components. The fifteen old cap roles
belong to the separate Q6ESTITCH splice; the old head exit belongs to the
seven deleted keys. The source constructors are `inventory` and
`even_frame_namespace` in `q6ser_direct_even_stock.py`, with the splice in
`gen_round5_q6ser_even_lean.py:165-172` and the removals in
`the transport plan`. This module does not read a numeric stock or codebook.
-/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
namespace Tile.Section4.U4.R5Q6Lo3Q6EStructural
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling

/-- Even seal namespace, preserving the two external source seams. -/
def sealSpell : Q6StructuralSealLN.Port → String
  | .edge p i => "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Q6StructuralSealLN.phaseName p ++ "," ++ toString i ++ "]]"
  | .forkIn => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
  | .continuePort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
  | .stopPort => "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
  | .originalReset => Q6StructuralStitch.resetEntry
  | .directReturn => Q6StructuralStitch.returnExit
  | .launch => Q6StructuralProbeReader.labelSpell (.north (.lo true .head 3))

/-- Retained source seal roles: cap suffix, west path, head prefix and fork.
The replaced cap entry at14 is owned by Q6ESTITCH, so this suffix starts at15. -/
inductive SealRole where
  | cap (i : Fin ((Q6StructuralSealLN.points .cap).length - 15))
  | west (i : Fin (Q6StructuralSealLN.points .west).length)
  | head (i : Fin ((Q6StructuralSealLN.points .head).length - 1))
  | fork
  deriving DecidableEq, Fintype

/-- The unmodified source serial constructor at each retained role. -/
def sealTypedFaces : SealRole → PhysicalTile 3 Q6StructuralSealLN.Port
  | .cap i => Q6StructuralSealLN.serialTile .cap
      ⟨i.val + 15, by have := i.isLt; omega⟩
  | .west i => Q6StructuralSealLN.serialTile .west i
  | .head i => Q6StructuralSealLN.serialTile .head
      ⟨i.val, by have := i.isLt; omega⟩
  | .fork => Q6StructuralSealLN.forkTile

/-- Physical rendering of the retained seal source grammar. -/
def sealFamily : Family String where
  Index := SealRole
  gen := fun r d => (sealTypedFaces r d).map sealSpell

/-- Complete source-role union before framing. Shared PROBE roles retain their
side-zero fork repair and exclude the obsolete terminal bridge. -/
def sourceBase : Family String :=
  Q6StructuralEvenStation.family.union (sealFamily.union
    (Z10BStructuralProbe.stationFamily.union Z10BStructuralProbe.resetFamily))

/-- Source-primary Q6E under the ordinary frame action. -/
def sourceFamily (j : Fin 4) : Family String := FrozenFrames.family j sourceBase

/-- Each retained seal label uses the private seal/reset namespace or PROBE. -/
theorem seal_spell_ne_lo3 (p : Q6StructuralSealLN.Port) (s : State) :
    sealSpell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch => exact Z10BStructuralLo3.probe_label_ne_lo3 (.north (.lo true .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [sealSpell, Q6StructuralStitch.resetEntry, Q6StructuralStitch.returnExit, labelSpell, northPortSpell, northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- Seal exclusion follows from the grammar, independently of route length. -/
theorem seal_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ sealFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,rfl⟩ := Family.mem_stock.mp ht
  intro hf
  change (sealTypedFaces r zm).map sealSpell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_lo3 l s hl

/-- Shared PROBE stations keep their distinct state namespace after repair. -/
theorem probe_station_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) :=
  Z10BStructuralLo3.probe_station_no_lo3 s t ht

/-- Shared PROBE reset roles keep their reset/PROBE spelling grammar. -/
theorem probe_reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) :=
  Z10BStructuralLo3.probe_reset_no_lo3 s t ht

open Q6StructuralTransition Q6StructuralStore Q6StructuralNativeReturn
open Q6StructuralStationShift Q6StructuralStation Q6StructuralTail Q6StructuralGuide

/-- Only the unwrapped odd LO constructor is forbidden by the even grammar. -/
private def Lo3Safe : Label → Prop
  | .north (.lo true _ _) => False
  | _ => True

/-- Constructor invariant on the downward face; other directions stay unrestricted. -/
private def NoLo3Zm (t : PhysicalTile 3 Label) : Prop :=
  ∀ l, t zm = some l → Lo3Safe l

private theorem wrap_noLo3Zm (s : State) (t : PhysicalTile 3 Label)
    (h : NoLo3Zm t) : NoLo3Zm (wrapNative s t) := by
  intro l hl
  unfold wrapNative at hl
  split_ifs at hl
  · cases ht : t zm <;> simp [ht] at hl
    cases hl
    dsimp only [Lo3Safe]
    try simp
  · exact h l hl

private theorem northRun_noLo3Zm (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    NoLo3Zm (northRunTile false s b i) := by
  intro l hl
  unfold northRunTile tile2 at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)

private theorem rawStore_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ rawStorePiece false s b) : NoLo3Zm t := by
  have hh : ∀ a ∈ rawStorePiece false s b, NoLo3Zm a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro i hi; exact northRun_noLo3Zm s b i)
      | (intro l hl
         try simp only [startTile, bridgeStartTile, northCornerTile, northRunTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         try split_ifs at hl
         all_goals cases hl <;> (dsimp only [Lo3Safe]; try simp))
  exact hh (q,t) hm

private theorem shiftedStoreTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (shiftedStoreTile false s b q t) := by
  intro l hl
  unfold shiftedStoreTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [Lo3Safe]; try simp)
  · cases hl; (dsimp only [Lo3Safe]; try simp)
  · exact h l hl

private theorem nativeStoreTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (nativeStoreTile false s b q t) := by
  intro l hl
  unfold nativeStoreTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [Lo3Safe]; try simp)
  · exact wrap_noLo3Zm s t h l hl

private theorem nativeStore_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece false s b) :
    NoLo3Zm (nativeStoreTile false s b q t) := by
  apply nativeStoreTile_noLo3Zm
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  have ht := rawStore_source_noLo3Zm s b q0 t0 hm
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [storeBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLo3Zm s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLo3Zm s b q0 t0 ht

private theorem double_noLo3Zm (s : State) (b : Bool) (i : Fin 28) :
    NoLo3Zm (Q6StructuralEvenStation.doubleTile s b i) := by
  intro l hl
  unfold Q6StructuralEvenStation.doubleTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)

private theorem shiftedReturnTile_noLo3Zm (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoLo3Zm (shiftedReturnTile false s b i) := by
  intro l hl
  unfold shiftedReturnTile returnTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)

private theorem nativeReturnTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (nativeReturnTile false s b q t) := by
  intro l hl
  unfold nativeReturnTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [Lo3Safe]; try simp)
  · exact wrap_noLo3Zm s t h l hl

private theorem nativeReturn_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoLo3Zm (nativeReturnTile false s b q t) := by
  apply nativeReturnTile_noLo3Zm
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedReturnTile_noLo3Zm s b i
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [returnBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedReturnTile_noLo3Zm s b i

private theorem nativeLo_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoLo3Zm (nativeLoTile false s b q t) := by
  have hn : NoLo3Zm t := by
    simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro l hl
      simp only [tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)
  intro l hl
  unfold nativeLoTile at hl
  split_ifs at hl <;> first
    | (cases hl; (dsimp only [Lo3Safe]; try simp))
    | exact wrap_noLo3Zm s t hn l hl

private theorem marker_noLo3Zm (s : State) (i : Fin 90) :
    NoLo3Zm (markerTile false s i) := by
  intro l hl
  unfold markerTile markerIncoming markerOutgoing at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)

private theorem guide_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLo3Zm (firstGuideTile false s b q
      (guideTile false (step s b).2 i)) := by
  intro l hl
  unfold firstGuideTile guideTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [Lo3Safe]; try simp)

private theorem fork_noLo3Zm (s : State) (b : Bool) :
    NoLo3Zm (forkTile false s b) := by
  intro l hl
  unfold forkTile at hl
  simp [zm, xm, yp, zp] at hl



private theorem raw_reader_noLo3Zm (s : State) (b : Bool)
    (r : Q6StructuralReader.Role) : NoLo3Zm (rawTile false s b r) := by
  intro l hl
  cases r <;> cases b <;>
    (dsimp only [Q6StructuralReader.rawTile] at hl; simp [zm, xp, xm, yp, ym, zp] at hl)
  all_goals cases hl; (dsimp only [Lo3Safe]; try simp)

private theorem patched_reader_noLo3Zm (s : State) (b : Bool)
    (r : Q6StructuralReader.Role) : NoLo3Zm (readerTile false s b r) := by
  intro l hl
  unfold Q6StructuralReader.readerTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [Lo3Safe]; try simp)
  · obtain ⟨a,_,he⟩ := Option.map_eq_some_iff.mp hl
    cases he
    dsimp only [Lo3Safe]
    try simp
  · exact raw_reader_noLo3Zm s b r l hl

private theorem reader_noLo3Zm (s : State) (b : Bool) (r : Q6StructuralReader.Role) :
    NoLo3Zm (Q6StructuralEvenStation.reader s b r) := by
  unfold Q6StructuralEvenStation.reader
  split
  · exact raw_reader_noLo3Zm s b r
  · exact patched_reader_noLo3Zm s b r

private theorem native_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralEvenStation.native s b) : NoLo3Zm t := by
  simp only [Q6StructuralEvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noLo3Zm s b r
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_source_noLo3Zm s b q0 t0 hm
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLo3Zm s b i
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_source_noLo3Zm s b q0 t0 hm
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_source_noLo3Zm s b q0 t0 hm

private theorem safe_lo_spelling_ne (p : Parity) (s' : State) (n : Nat)
    (h : Lo3Safe (.north (.lo p s' n))) (s : State) :
    labelSpell (.north (.lo p s' n)) ≠ labelSpell (.north (.lo true s 3)) := by
  cases p
  · intro he
    have hc := congrArg (fun a : String => a.toList[29]?) he
    dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell] at hc ⊢
    simpa [String.toList_append] using hc
  · exact False.elim h

private theorem safe_spelling_ne (l : Label) (h : Lo3Safe l) (s : State) :
    Q6StructuralEvenStation.evenSpell l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  cases l with
  | north n =>
    cases n <;> first
      | exact safe_lo_spelling_ne _ _ _ h s he
      | (have hc := congrArg (fun a : String => a.toList[27]?) he
         dsimp only [Q6StructuralEvenStation.evenSpell, labelSpell, northPortSpell, northBase] at hc ⊢
         simpa [String.toList_append] using hc)
  | guide p next port =>
    cases port <;>
      (have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Q6StructuralEvenStation.evenSpell, labelSpell, northPortSpell, northBase, guidePortSpell] at hc ⊢
       simpa [String.toList_append] using hc)
  | _ =>
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Q6StructuralEvenStation.evenSpell, Q6StructuralEvenStation.backwriteIn, labelSpell, northPortSpell, northBase, guidePortSpell] at hc
    simp [Q6StructuralEvenStation.backwriteResume, String.toList_append] at hc

private theorem spellTile_no_lo3 (t : PhysicalTile 3 Label) (h : NoLo3Zm t)
    (s : State) : Q6StructuralEvenStation.spellTile t zm ≠
      some (labelSpell (.north (.lo true s 3))) := by
  intro hf
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp hf
  exact safe_spelling_ne l (h l hl) s he

private theorem detour_no_lo3 (i : Fin Q6StructuralEvenStation.detour.length)
    (s : State) : Q6StructuralEvenStation.detourTile i zm ≠
      some (labelSpell (.north (.lo true s 3))) := by
  intro hf
  unfold Q6StructuralEvenStation.detourTile at hf
  beta_reduce at hf
  split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
  all_goals
    have hc := congrArg (fun a : String => a.toList[7]?) hf
    dsimp only [Q6StructuralEvenStation.backwriteIn, Q6StructuralEvenStation.backwriteEdge,
      Q6StructuralEvenStation.backwriteResume, labelSpell, northPortSpell, northBase] at hc
    simp [String.toList_append] at hc

private theorem station_piece_no_lo3 (s' : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Q6StructuralEvenStation.stationPiece s' b) (s : State) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    apply spellTile_no_lo3
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_noLo3Zm s' b q0 t0 hn
    · split_ifs at hn
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
        cases he
        exact marker_noLo3Zm (step s' b).2 i
      · simp at hn
  · split_ifs at hm
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
      cases he
      exact detour_no_lo3 i s
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    apply spellTile_no_lo3
    rcases List.mem_append.mp hsource with hg | hf
    · obtain ⟨⟨q1,t1⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact guide_noLo3Zm s' b _ i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      cases hf
      exact fork_noLo3Zm s' b

/-- The even station's raw LO labels have parity false. Wrapping, backwrite,
marker and guide constructors preserve exclusion of an unwrapped odd LO3. -/
theorem even_station_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock,
    Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact station_piece_no_lo3 i.1.1 i.1.2 cell.1 cell.2 hm s

/-- Every source summand excludes this downward query. -/
theorem sourceBase_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ sourceBase.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  simp only [sourceBase, Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht
  · exact even_station_no_lo3 s t ht
  · exact seal_no_lo3 s t ht
  · exact probe_station_no_lo3 s t ht
  · exact probe_reset_no_lo3 s t ht

/-- A concrete retained fork witnesses that the source family is inhabited. -/
theorem sourceBase_nonempty : sourceBase.stock.Nonempty := by
  refine ⟨sealFamily.gen .fork, Family.mem_stock.mpr ?_⟩
  exact ⟨Sum.inr (Sum.inl SealRole.fork), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unconditional query exclusion for the complete source-primary Q6E family.
This is a theorem about sourceFamily, not an equality with a cached family. -/
theorem source_q6e0_fibre_empty (s : State) :
    (sourceFamily 0).fibre zm (some (labelSpell (.north (.lo true s 3)))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp hs
  change (FrozenFrames.family 0 sourceBase).gen i zm = _ at hf
  rw [FrozenFrames.family_gen_zero] at hf
  exact sourceBase_no_lo3 s (sourceBase.gen i) (Family.mem_stock.mpr ⟨i,rfl⟩) hf

/-- The source-primary Q6E contribution is absorbed by the source-primary Z10B
anchor at the odd LO3 query because its own fibre is empty. -/
theorem source_q6e0_subset_anchor (s : State) :
    (sourceFamily 0).fibre zm (some (labelSpell (.north (.lo true s 3)))) ⊆
    (FrozenFrames.family 0 Z10BStructural.base).fibre zm
      (some (labelSpell (.north (.lo true s 3)))) := by
  rw [source_q6e0_fibre_empty]
  exact Finset.empty_subset _

#print axioms even_station_no_lo3
#print axioms seal_no_lo3
#print axioms probe_station_no_lo3
#print axioms probe_reset_no_lo3
#print axioms sourceBase_nonempty
#print axioms source_q6e0_fibre_empty
#print axioms source_q6e0_subset_anchor
#check source_q6e0_subset_anchor
end Tile.Section4.U4.R5Q6Lo3Q6EStructural
