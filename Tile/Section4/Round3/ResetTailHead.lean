/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbeResetData
public import Tile.Section4.Round3.R5Q6NativeSpell
public import Tile.Section4.U4.Z10BStructuralBase
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Z10BLabelData
import all Init.Data.Repr

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.ResetTailHead

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

noncomputable section
attribute [local irreducible] R5Platform.platform Inventory.stock R5Inventory.r5Inventory

/-! Original numeric rows and retained Probe reset roles, not WorkingReset. -/

def parityBit : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetTail_length (p : Q6serGen.Parity) :
    (Q6serGen.resetTail p).length = 14 := by
  cases p <;> rfl

theorem sourceTail_length :
    (Q6StructuralProbeResetLN.points .tail).length = 13 := by
  change (Q6StructuralStitch.points .tail).length = 13
  exact Q6StructuralStitch.reset_path_lengths .tail

theorem resetHead_length (p : Q6serGen.Parity) :
    (Q6serGen.resetHead p).length = 51 := by
  cases p <;> rfl

/-- The PROBE head includes its final launch, unlike the Stitch head. -/
theorem sourceHead_length :
    (Q6StructuralProbeResetLN.points .head).length = 51 := by
  decide +kernel

def tailEntry (p : Q6serGen.Parity) (i : Fin 13) :
    PassDriverChain.Entry :=
  (Q6serGen.resetTail p)[i.val]'(by
    rw [resetTail_length]
    omega)

def headEntry (p : Q6serGen.Parity) (i : Fin 51) :
    PassDriverChain.Entry :=
  (Q6serGen.resetHead p)[i.val]'(by
    rw [resetHead_length]
    exact i.isLt)

/-- The last tail occurrence is a three-face reset fork. The other fork
is the sole occurrence of the separate resetMfork piece. -/
def forkEntry (p : Q6serGen.Parity) (first : Bool) :
    PassDriverChain.Entry :=
  if first then
    (Q6serGen.resetTail p)[13]'(by
      rw [resetTail_length]
      omega)
  else (Q6serGen.resetMfork p).headD (0, 0, 0, 0)

def tailIndex (i : Fin 13) :
    Fin (Q6StructuralProbeResetLN.points .tail).length :=
  ⟨i.val, by rw [sourceTail_length]; exact i.isLt⟩

def headIndex (i : Fin 51) :
    Fin (Q6StructuralProbeResetLN.points .head).length :=
  ⟨i.val, by rw [sourceHead_length]; exact i.isLt⟩

def tailRole (p : Q6serGen.Parity) (i : Fin 13) :
    Q6StructuralProbeResetLN.Role :=
  .serial (parityBit p) .tail (tailIndex i)

def headRole (p : Q6serGen.Parity) (i : Fin 51) :
    Q6StructuralProbeResetLN.Role :=
  .serial (parityBit p) .head (headIndex i)

def forkRole (p : Q6serGen.Parity) (first : Bool) :
    Q6StructuralProbeResetLN.Role :=
  .fork (parityBit p) first

def renderEntry (e : PassDriverChain.Entry) : PhysicalMove 3 String :=
  ((PassDriverChain.dec e).1,
    GlueLift.liftTile Z10BString.labelName (PassDriverChain.dec e).2)

abbrev rawTail (p : Q6serGen.Parity) (i : Fin 13) :
    PhysicalTile 3 String :=
  (renderEntry (tailEntry p i)).2

abbrev rawHead (p : Q6serGen.Parity) (i : Fin 51) :
    PhysicalTile 3 String :=
  (renderEntry (headEntry p i)).2

abbrev rawFork (p : Q6serGen.Parity) (first : Bool) :
    PhysicalTile 3 String :=
  (renderEntry (forkEntry p first)).2

/-- Actual tail source geometry translated east by 31. -/
def tailSourceMove (p : Q6serGen.Parity) (i : Fin 13) :
    PhysicalMove 3 String :=
  let q := (Q6StructuralProbeResetLN.points .tail)[(tailIndex i).val]'
    (tailIndex i).isLt
  (Position.translate (pos 31 0 0) (PassDriverChain.cellPos q),
    Q6StructuralProbeResetLN.faces (tailRole p i))

/-- Actual head source geometry translated west by one. -/
def headSourceMove (p : Q6serGen.Parity) (i : Fin 51) :
    PhysicalMove 3 String :=
  let q := (Q6StructuralProbeResetLN.points .head)[(headIndex i).val]'
    (headIndex i).isLt
  (Position.translate (pos (-1) 0 0) (PassDriverChain.cellPos q),
    Q6StructuralProbeResetLN.faces (headRole p i))

/-- Both reset forks have an explicit original numeric cell. -/
def forkSourceMove (p : Q6serGen.Parity) (first : Bool) :
    PhysicalMove 3 String :=
  (if first then pos 31 8 5 else pos (-1) 8 5,
    Q6StructuralProbeResetLN.faces (forkRole p first))

theorem resetTail_entries (p : Q6serGen.Parity) :
    Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Q6serGen.Parity) :
    Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem resetMfork_entries (p : Q6serGen.Parity) :
    Q6serGen.resetMfork p = [forkEntry p false] := by
  cases p <;> rfl

theorem tail_position (p : Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Q6StructuralProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Q6StructuralProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Q6serGen.Parity) (first : Bool) :
    rawFork p first = Q6StructuralProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Q6serGen.Parity) :
    (Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Q6serGen.Parity) :
    (Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem numeric_middleFork_source_list (p : Q6serGen.Parity) :
    (Q6serGen.resetMfork p).map renderEntry =
      [forkSourceMove p false] := by
  rw [resetMfork_entries, List.map_singleton]
  exact congrArg (fun x => [x])
    (Prod.ext (fork_position p false) (fork_numeric_spell p false))

theorem renderEntry_atE (v : PassDriverChain.Cell)
    (e : PassDriverChain.Entry) :
    renderEntry (PassDriverChain.atE v e) =
      translateMove (PassDriverChain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [PassDriverChain.dec_atE]
  rfl

theorem numeric_tail_source_list_atE (v : PassDriverChain.Cell)
    (p : Q6serGen.Parity) :
    ((Q6serGen.resetTail p).map (PassDriverChain.atE v)).map renderEntry =
      ((List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true]).map
          (translateMove (PassDriverChain.cellPos v)) := by
  calc
    _ = ((Q6serGen.resetTail p).map renderEntry).map
        (translateMove (PassDriverChain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_tail_source_list]

theorem numeric_head_source_list_atE (v : PassDriverChain.Cell)
    (p : Q6serGen.Parity) :
    ((Q6serGen.resetHead p).map (PassDriverChain.atE v)).map renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (PassDriverChain.cellPos v)) := by
  calc
    _ = ((Q6serGen.resetHead p).map renderEntry).map
        (translateMove (PassDriverChain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

/-! A serial role has at most two nonblank faces. This prevents any serial
tail/head occurrence from being one of the three-face terminal fork keys. -/

def TwoFaceSupport (t : PhysicalTile 3 String) : Prop :=
  ∃ a b : Direction 3, ∀ d : Direction 3,
    d ≠ a → d ≠ b → t d = none

private theorem serial_two_faces (p : Bool)
    (ph : Q6StructuralProbeResetLN.Phase)
    (i : Fin (Q6StructuralProbeResetLN.points ph).length) :
    TwoFaceSupport (Q6StructuralProbeResetLN.faces (.serial p ph i)) := by
  let q := (Q6StructuralProbeResetLN.points ph)[i.val]'i.isLt
  let prev : Q6StructuralNativeReturn.Pt :=
    if h : i.val = 0 then Q6StructuralProbeResetLN.producer ph
    else (Q6StructuralProbeResetLN.points ph)[i.val - 1]'(by omega)
  by_cases hn : i.val + 1 < (Q6StructuralProbeResetLN.points ph).length
  · refine ⟨Q6StructuralNativeReturn.toward q
        ((Q6StructuralProbeResetLN.points ph)[i.val + 1]'hn),
      Q6StructuralNativeReturn.toward q prev, ?_⟩
    intro d ho hi
    dsimp only [q, prev] at ho hi
    change (Q6StructuralProbeResetLN.serialTile p ph i d).map
      Q6StructuralProbeResetLN.spell = none
    simp only [Q6StructuralProbeResetLN.serialTile,
      dif_pos hn, if_neg ho, if_neg hi, Option.map_none]
  · refine ⟨Q6StructuralProbeResetLN.finalDirection ph,
      Q6StructuralNativeReturn.toward q prev, ?_⟩
    intro d ho hi
    dsimp only [q, prev] at hi
    change (Q6StructuralProbeResetLN.serialTile p ph i d).map
      Q6StructuralProbeResetLN.spell = none
    simp only [Q6StructuralProbeResetLN.serialTile,
      dif_neg hn, if_neg ho, if_neg hi, Option.map_none]

private theorem two_faces_frozen (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : TwoFaceSupport t) : TwoFaceSupport (FrozenFrames.tile j t) := by
  obtain ⟨a, b, hab⟩ := ht
  let σ := FrameAction.dirPerm (QT.rhoPow j.val)
  refine ⟨σ a, σ b, ?_⟩
  intro d ha hb
  have ha' : σ.symm d ≠ a := by
    intro he
    apply ha
    simpa only [Equiv.apply_symm_apply] using congrArg σ he
  have hb' : σ.symm d ≠ b := by
    intro he
    apply hb
    simpa only [Equiv.apply_symm_apply] using congrArg σ he
  change (t (σ.symm d)).map (FrozenFrames.label j) = none
  rw [hab _ ha' hb']
  rfl

private theorem two_faces_ne_of_three
    {t u : PhysicalTile 3 String} (ht : TwoFaceSupport t)
    (a b c : Direction 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u a ≠ none) (hb : u b ≠ none) (hc : u c ≠ none) : t ≠ u := by
  intro he
  obtain ⟨x, y, hxy⟩ := ht
  have cover (d : Direction 3) (hd : u d ≠ none) : d = x ∨ d = y := by
    by_cases hx : d = x
    · exact Or.inl hx
    · by_cases hy : d = y
      · exact Or.inr hy
      · have hu : u d = none := by
          rw [← he]
          exact hxy d hx hy
        exact False.elim (hd hu)
  rcases cover a ha with hax | hay
  · rcases cover b hb with hbx | hby
    · exact hab (hax.trans hbx.symm)
    · rcases cover c hc with hcx | hcy
      · exact hac (hax.trans hcx.symm)
      · exact hbc (hby.trans hcy.symm)
  · rcases cover b hb with hbx | hby
    · rcases cover c hc with hcx | hcy
      · exact hbc (hbx.trans hcx.symm)
      · exact hac (hay.trans hcy.symm)
    · exact hab (hay.trans hby.symm)

private theorem sourceFork_three (b : Bool) :
    P5ForkReplacementDesign.sourceFork b xm ≠ none ∧
    P5ForkReplacementDesign.sourceFork b yp ≠ none ∧
    P5ForkReplacementDesign.sourceFork b zp ≠ none := by
  cases b <;>
    exact ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h)⟩

private theorem two_faces_ne_sourceFork (t : PhysicalTile 3 String)
    (ht : TwoFaceSupport t) (b : Bool) :
    t ≠ P5ForkReplacementDesign.sourceFork b := by
  obtain ⟨hx, hy, hz⟩ := sourceFork_three b
  exact two_faces_ne_of_three ht xm yp zp
    (by decide) (by decide) (by decide) hx hy hz

private theorem oldFork_three (j : Fin 4) (b : Bool) :
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) xm) ≠ none ∧
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) yp) ≠ none ∧
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) zp) ≠ none := by
  fin_cases j <;> cases b <;>
    exact ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h)⟩

private theorem two_faces_ne_oldFork (t : PhysicalTile 3 String)
    (ht : TwoFaceSupport t) (j : Fin 4) (b : Bool) :
    t ≠ P5ForkReplacementDesign.oldFork j b := by
  let σ := FrameAction.dirPerm (QT.rhoPow j.val)
  have hxy : σ xm ≠ σ yp := by
    intro h
    exact (by decide : xm ≠ yp) (σ.injective h)
  have hxz : σ xm ≠ σ zp := by
    intro h
    exact (by decide : xm ≠ zp) (σ.injective h)
  have hyz : σ yp ≠ σ zp := by
    intro h
    exact (by decide : yp ≠ zp) (σ.injective h)
  obtain ⟨hx, hy, hz⟩ := oldFork_three j b
  exact two_faces_ne_of_three ht (σ xm) (σ yp) (σ zp)
    hxy hxz hyz hx hy hz

/-- The reset fork has a downward face; the terminal fork has none. -/
private theorem fork_zm_ne_none (p : Q6serGen.Parity) (first : Bool) :
    Q6StructuralProbeResetLN.faces (forkRole p first) zm ≠ none := by
  cases p <;> cases first <;> intro h <;> cases h

private theorem sourceFork_zm_none (b : Bool) :
    P5ForkReplacementDesign.sourceFork b zm = none := by
  cases b <;> rfl

private theorem oldFork_zm_none (j : Fin 4) (b : Bool) :
    P5ForkReplacementDesign.oldFork j b zm = none := by
  fin_cases j <;> cases b <;> rfl

private theorem framed_fork_zm_ne_none (j : Fin 4)
    (p : Q6serGen.Parity) (first : Bool) :
    FrozenFrames.tile j
      (Q6StructuralProbeResetLN.faces (forkRole p first)) zm ≠ none := by
  have hz : (FrameAction.dirPerm (QT.rhoPow j.val)).symm zm = zm := by
    fin_cases j <;> rfl
  intro h
  rw [FrozenFrames.tile_apply, hz] at h
  cases hx : Q6StructuralProbeResetLN.faces (forkRole p first) zm with
  | none => exact fork_zm_ne_none p first hx
  | some x => simp [hx] at h

/-! The semantic reset role is retained. This does not assert any frozen
stock equality and never decides membership by a stock enumeration. -/

private theorem role_mem_base (r : Q6StructuralProbeResetLN.Role)
    (hr : Z10BStructuralProbe.keepReset r = true) :
    Q6StructuralProbeResetLN.faces r ∈ Z10BStructural.base.stock := by
  have hreset : Q6StructuralProbeResetLN.faces r ∈
      Z10BStructuralProbe.resetFamily.stock :=
    (Z10BStructuralProbe.mem_reset_stock _).2 ⟨r, hr, rfl⟩
  have hcore : Q6StructuralProbeResetLN.faces r ∈
      Z10BStructuralCore.coreFamily.stock :=
    (Z10BStructuralCore.mem_core_stock _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hreset)))))
  exact (Z10BStructural.mem_base_stock _).2
    (Or.inr (Or.inr hcore))

private theorem framed_role_mem_old_stock
    (j : Fin 4) (r : Q6StructuralProbeResetLN.Role)
    (hr : Z10BStructuralProbe.keepReset r = true) :
    FrozenFrames.tile j (Q6StructuralProbeResetLN.faces r) ∈
      R5Inventory.r5Inventory.stock := by
  unfold R5Inventory.r5Inventory
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.z10b j, ?_⟩
  change FrozenFrames.tile j (Q6StructuralProbeResetLN.faces r) ∈
    (FrozenFrames.family j Z10BStructural.base).stock
  exact FrozenFrames.mem_stock_image (role_mem_base r hr)

private theorem framed_serial_not_Delete6 (j : Fin 4)
    (p : Bool) (ph : Q6StructuralProbeResetLN.Phase)
    (i : Fin (Q6StructuralProbeResetLN.points ph).length) :
    ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile j
        (Q6StructuralProbeResetLN.faces (.serial p ph i))) := by
  rintro ⟨s, b, _, he⟩
  change FrozenFrames.tile j
    (Q6StructuralProbeResetLN.faces (.serial p ph i)) =
      P5ForkReplacementDesign.oldFork (s + 2) b at he
  exact two_faces_ne_oldFork _
    (two_faces_frozen j _ (serial_two_faces p ph i)) (s + 2) b he

private theorem framed_fork_not_Delete6 (j : Fin 4)
    (p : Q6serGen.Parity) (first : Bool) :
    ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile j
        (Q6StructuralProbeResetLN.faces (forkRole p first))) := by
  rintro ⟨s, b, _, he⟩
  change FrozenFrames.tile j
    (Q6StructuralProbeResetLN.faces (forkRole p first)) =
      P5ForkReplacementDesign.oldFork (s + 2) b at he
  have h := congrFun he zm
  rw [oldFork_zm_none] at h
  exact framed_fork_zm_ne_none j p first h

/-! The two repaired terminal-fork exceptions are excluded BEFORE rewriting
seamSpell. This is required even though all reset source roles are retained. -/

#print axioms tail_numeric_spell
#print axioms head_numeric_spell
#print axioms fork_numeric_spell
#print axioms numeric_tail_source_list
#print axioms numeric_head_source_list
#print axioms framed_serial_not_Delete6
#print axioms framed_fork_not_Delete6
end
end Tile.Section4.Round3.ResetTailHead
