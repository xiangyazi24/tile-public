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

namespace Tile.Section4.Round3.ResetLowerFirst

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

noncomputable section
attribute [local irreducible] R5Platform.platform

/-- The original generation parity, converted to the source Bool parity. -/
def parityBit : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetLowerFirst_length (p : Q6serGen.Parity) :
    (Q6serGen.resetLowerFirst p).length = 47 := by
  cases p <;> rfl

theorem sourceLowerFirst_length :
    (Q6StructuralProbeResetLN.points .lowerFirst).length = 47 := by
  change (Q6StructuralStitch.points .lowerFirst).length = 47
  exact Q6StructuralStitch.reset_path_lengths .lowerFirst

/-- An occurrence in the original numeric list, with its original row number. -/
def lowerFirstEntry (p : Q6serGen.Parity) (i : Fin 47) :
    PassDriverChain.Entry :=
  (Q6serGen.resetLowerFirst p)[i.val]'(by
    rw [resetLowerFirst_length]
    exact i.isLt)

/-- The identical occurrence number in the existing semantic source path. -/
def lowerFirstIndex (i : Fin 47) :
    Fin (Q6StructuralProbeResetLN.points .lowerFirst).length :=
  ⟨i.val, by rw [sourceLowerFirst_length]; exact i.isLt⟩

def lowerFirstRole (p : Q6serGen.Parity) (i : Fin 47) :
    Q6StructuralProbeResetLN.Role :=
  .serial (parityBit p) .lowerFirst (lowerFirstIndex i)

/-- Original numeric decode, followed by the actual Z10B String dictionary. -/
def renderEntry (e : PassDriverChain.Entry) : PhysicalMove 3 String :=
  ((PassDriverChain.dec e).1,
    GlueLift.liftTile Z10BString.labelName (PassDriverChain.dec e).2)

abbrev rawLowerFirst (p : Q6serGen.Parity) (i : Fin 47) :
    PhysicalTile 3 String :=
  (renderEntry (lowerFirstEntry p i)).2

/-- The existing source path in the numeric column frame; no geometry replacement. -/
def sourceMove (p : Q6serGen.Parity) (i : Fin 47) :
    PhysicalMove 3 String :=
  let q := (Q6StructuralProbeResetLN.points .lowerFirst)[(lowerFirstIndex i).val]'
    (lowerFirstIndex i).isLt
  (Position.translate (pos 31 0 0) (PassDriverChain.cellPos q),
    Q6StructuralProbeResetLN.faces (lowerFirstRole p i))

/-- Ordered occurrence list of this fixed piece only. -/
theorem resetLowerFirst_entries (p : Q6serGen.Parity) :
    Q6serGen.resetLowerFirst p =
      (List.finRange 47).map (lowerFirstEntry p) := by
  cases p <;> rfl

theorem lowerFirst_position (p : Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerFirstEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact original numeric-to-source tile identity. The only numeric case split
is this 47-occurrence piece, its two parities and its six physical faces.
No stock-membership decision or automaton-state enumeration is used.
-/
theorem numeric_spell (p : Q6serGen.Parity) (i : Fin 47) :
    rawLowerFirst p i =
      Q6StructuralProbeResetLN.faces (lowerFirstRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered identity: positions and all six physical String faces. -/
theorem numeric_source_list (p : Q6serGen.Parity) :
    (Q6serGen.resetLowerFirst p).map renderEntry =
      (List.finRange 47).map (sourceMove p) := by
  rw [resetLowerFirst_entries, List.map_map]
  apply congrArg (fun f : Fin 47 → PhysicalMove 3 String =>
    (List.finRange 47).map f)
  funext i
  exact Prod.ext (lowerFirst_position p i) (numeric_spell p i)

/-- The actual entry translation preserves the original tile renderer. -/
theorem renderEntry_atE (v : PassDriverChain.Cell)
    (e : PassDriverChain.Entry) :
    renderEntry (PassDriverChain.atE v e) =
      translateMove (PassDriverChain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [PassDriverChain.dec_atE]
  rfl

/-- Whole-piece correspondence after any actual atE translation. -/
theorem numeric_source_list_atE (v : PassDriverChain.Cell)
    (p : Q6serGen.Parity) :
    ((Q6serGen.resetLowerFirst p).map (PassDriverChain.atE v)).map renderEntry =
      ((List.finRange 47).map (sourceMove p)).map
        (translateMove (PassDriverChain.cellPos v)) := by
  calc
    _ = ((Q6serGen.resetLowerFirst p).map renderEntry).map
        (translateMove (PassDriverChain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_source_list]

/-! Serial source support, replacing the west-only blank-zp argument. -/

/-- At most two directions can carry nonblank faces. The directions may coincide. -/
def TwoFaceSupport (t : PhysicalTile 3 String) : Prop :=
  ∃ a b : Direction 3, ∀ d : Direction 3,
    d ≠ a → d ≠ b → t d = none

/-- The actual source serial constructor, including its terminal branch,
has at most its incoming and outgoing faces. No path is enumerated. -/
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

theorem source_two_faces (p : Q6serGen.Parity) (i : Fin 47) :
    TwoFaceSupport (Q6StructuralProbeResetLN.faces (lowerFirstRole p i)) :=
  serial_two_faces (parityBit p) .lowerFirst (lowerFirstIndex i)

/-- A frozen physical frame cannot create a third nonblank face. -/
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

theorem framed_source_two_faces (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 47) :
    TwoFaceSupport (FrozenFrames.tile j
      (Q6StructuralProbeResetLN.faces (lowerFirstRole p i))) :=
  two_faces_frozen j _ (source_two_faces p i)

/-- Three distinct occupied face slots cannot fit into two slots. -/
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

/-- The actual terminal source fork has three nonblank faces. -/
private theorem sourceFork_three (b : Bool) :
    P5ForkReplacementDesign.sourceFork b xm ≠ none ∧
    P5ForkReplacementDesign.sourceFork b yp ≠ none ∧
    P5ForkReplacementDesign.sourceFork b zp ≠ none := by
  cases b <;>
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

private theorem two_faces_ne_sourceFork (t : PhysicalTile 3 String)
    (ht : TwoFaceSupport t) (b : Bool) :
    t ≠ P5ForkReplacementDesign.sourceFork b := by
  obtain ⟨hx, hy, hz⟩ := sourceFork_three b
  exact two_faces_ne_of_three ht xm yp zp
    (by decide) (by decide) (by decide) hx hy hz

/-- Only the literal fork geometry and its four frames are reduced here. -/
private theorem oldFork_three (j : Fin 4) (b : Bool) :
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) xm) ≠ none ∧
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) yp) ≠ none ∧
    P5ForkReplacementDesign.oldFork j b
        ((FrameAction.dirPerm (QT.rhoPow j.val)) zp) ≠ none := by
  fin_cases j <;> cases b <;>
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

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

/-! The exact retained source role and installed physical membership. -/

theorem source_mem_base (p : Q6serGen.Parity) (i : Fin 47) :
    Q6StructuralProbeResetLN.faces (lowerFirstRole p i) ∈
      Z10BStructural.base.stock := by
  have hr : Q6StructuralProbeResetLN.faces (lowerFirstRole p i) ∈
      Z10BStructuralProbe.resetFamily.stock :=
    (Z10BStructuralProbe.mem_reset_stock _).2
      ⟨lowerFirstRole p i, rfl, rfl⟩
  have hc : Q6StructuralProbeResetLN.faces (lowerFirstRole p i) ∈
      Z10BStructuralCore.coreFamily.stock :=
    (Z10BStructuralCore.mem_core_stock _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
  exact (Z10BStructural.mem_base_stock _).2 (Or.inr (Or.inr hc))

theorem framed_source_mem_old_stock (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 47) :
    FrozenFrames.tile j
      (Q6StructuralProbeResetLN.faces (lowerFirstRole p i)) ∈
        R5Inventory.r5Inventory.stock := by
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.z10b j, ?_⟩
  change FrozenFrames.tile j
    (Q6StructuralProbeResetLN.faces (lowerFirstRole p i)) ∈
      (FrozenFrames.family j Z10BStructural.base).stock
  exact FrozenFrames.mem_stock_image (source_mem_base p i)

/-- All deletion-key frames are excluded, not just the source tile's own frame. -/
theorem framed_source_not_Delete6 (j : Fin 4)
    (p : Q6serGen.Parity) (i : Fin 47) :
    ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile j
        (Q6StructuralProbeResetLN.faces (lowerFirstRole p i))) := by
  rintro ⟨s, b, _, he⟩
  change FrozenFrames.tile j
    (Q6StructuralProbeResetLN.faces (lowerFirstRole p i)) =
      P5ForkReplacementDesign.oldFork (s + 2) b at he
  exact two_faces_ne_oldFork _ (framed_source_two_faces j p i) (s + 2) b he

/-! Literal audit anchors in the original piece, not replacement data. -/

theorem entry_cap_exit_rows :
    lowerFirstEntry .even 0 = (31, 8, 4, 13531) ∧
    lowerFirstEntry .odd 0 = (31, 8, 4, 13537) ∧
    lowerFirstEntry .even 25 = (31, 18, 1, 93385) ∧
    lowerFirstEntry .odd 25 = (31, 18, 1, 93393) ∧
    lowerFirstEntry .even 46 = (30, 8, 5, 106763) ∧
    lowerFirstEntry .odd 46 = (30, 8, 5, 106765) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem first_is_colHead (p : Q6serGen.Parity) :
    lowerFirstEntry p 0 = PassDriverProbeReset.colHead p true := by
  cases p <;> rfl

/-- The first lower tile has a NONBLANK zp input; the west proof cannot be copied. -/
theorem first_six_faces (p : Q6serGen.Parity) :
    rawLowerFirst p 0 xm = none ∧
    rawLowerFirst p 0 xp = none ∧
    rawLowerFirst p 0 ym = none ∧
    rawLowerFirst p 0 yp = some
      (Q6StructuralProbeResetLN.spell (.edge (parityBit p) .lowerFirst 0)) ∧
    rawLowerFirst p 0 zm = none ∧
    rawLowerFirst p 0 zp = some
      (Q6StructuralProbeResetLN.spell (.lower (parityBit p) true)) := by
  simp only [numeric_spell]
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The last source occurrence keeps the real handoff to the west piece. -/
theorem last_six_faces (p : Q6serGen.Parity) :
    rawLowerFirst p 46 xm = some
      (Q6StructuralProbeResetLN.spell (.westIn (parityBit p))) ∧
    rawLowerFirst p 46 xp = none ∧
    rawLowerFirst p 46 ym = none ∧
    rawLowerFirst p 46 yp = none ∧
    rawLowerFirst p 46 zm = some
      (Q6StructuralProbeResetLN.spell (.edge (parityBit p) .lowerFirst 45)) ∧
    rawLowerFirst p 46 zp = none := by
  simp only [numeric_spell]
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms lowerFirst_position
#print axioms numeric_spell
#print axioms numeric_source_list
#print axioms numeric_source_list_atE
#print axioms source_two_faces
#print axioms framed_source_two_faces
#print axioms source_mem_base
#print axioms framed_source_not_Delete6
#print axioms entry_cap_exit_rows
#print axioms first_six_faces
#print axioms last_six_faces

end
end Tile.Section4.Round3.ResetLowerFirst
