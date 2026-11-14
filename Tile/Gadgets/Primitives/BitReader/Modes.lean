/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Geometry

/-!
# The two immutable environment modes

Mode `0` encodes the bit `0` and mode `1` the bit `1`. They share one tile
inventory, one footprint, and one entrance fact; they differ only in which
tile occupies the selector cell, and hence in which branch is blocked.

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).

## Why each mode carries four facts rather than one

A blocker cannot be an inert cell dropped beside the path. `System.State`
carries `Stable temperature`, and at temperature one stability is exactly
binding-connectedness (`ATAM.stable_one_iff_bindingConnected`), so an unbonded
blocker would make the state illegal.

Bonding it through the branch glue would be worse: the blocker could then be
*placed* at the correct output cell in the opposite mode, which is precisely
what a losing branch must never do. The fix is the *bit-selecting stable
support*: both modes occupy the **same** selector cell with **different**
tiles, so no selector is ever dynamically placeable, and each selector exposes
a support glue that exists only in its own mode.

The five occupied cells of each initial state therefore form a path

```
entrance —E— arm —SEL— selector —C— support —K— blocker
```

whose four bonds all have strength one.
-/

namespace Tile
namespace Gadgets
namespace BitReader

open Tile.ATAM

/-! ## 1. The two modes as explicit finite fact tables -/

/-- Mode `0`: the up branch is blocked, so the reader must report `OD`. -/
def mode0 : EnvironmentMode 3 Glue where
  factList :=
    {(entranceCell, entranceTile), (selCell, sel0Tile),
     (supp0Cell, supp0Tile), (upCell, block0Tile)}
  factUnique := by decide

/-- Mode `1`: the down branch is blocked, so the reader must report `OU`. -/
def mode1 : EnvironmentMode 3 Glue where
  factList :=
    {(entranceCell, entranceTile), (selCell, sel1Tile),
     (supp1Cell, supp1Tile), (downCell, block1Tile)}
  factUnique := by decide

theorem card_mode0_facts : mode0.factList.card = 4 := by decide
theorem card_mode1_facts : mode1.factList.card = 4 := by decide

/-- The entrance fact is shared: it is the same cell with the same tile in both
modes, so the entrance port is common to the primitive rather than mode data. -/
theorem entrance_fact_shared :
    (entranceCell, entranceTile) ∈ mode0.factList ∧
      (entranceCell, entranceTile) ∈ mode1.factList := by
  constructor <;> decide

/-! ## 2. The two initial states -/

/-- The mode-0 initial configuration: arm, entrance, selector, support,
blocker. -/
def raw0 : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = armCell then some armTile
  else if p = entranceCell then some entranceTile
  else if p = selCell then some sel0Tile
  else if p = supp0Cell then some supp0Tile
  else if p = upCell then some block0Tile
  else none

/-- The mode-1 initial configuration. -/
def raw1 : RawAssembly 3 (GluePort Glue) := fun p =>
  if p = armCell then some armTile
  else if p = entranceCell then some entranceTile
  else if p = selCell then some sel1Tile
  else if p = supp1Cell then some supp1Tile
  else if p = downCell then some block1Tile
  else none



/-! ### Pairwise distinctness of the occupied cells

Each pair differs in an explicit coordinate; these feed every `simp` that has
to resolve the `if` chain of a configuration. -/

private theorem ne_of_coord {p q : Geometry.Position 3} (i : Fin 3)
    (h : p i ≠ q i) : p ≠ q := fun heq => h (congrFun heq i)

@[simp] theorem entranceCell_ne_armCell : entranceCell ≠ armCell :=
  ne_of_coord 0 (by simp [entranceCell, armCell, pt])
@[simp] theorem selCell_ne_armCell : selCell ≠ armCell :=
  ne_of_coord 1 (by simp [selCell, armCell, pt])
@[simp] theorem selCell_ne_entranceCell : selCell ≠ entranceCell :=
  ne_of_coord 0 (by simp [selCell, entranceCell, pt])
@[simp] theorem supp0Cell_ne_armCell : supp0Cell ≠ armCell :=
  ne_of_coord 1 (by simp [supp0Cell, armCell, pt])
@[simp] theorem supp0Cell_ne_entranceCell : supp0Cell ≠ entranceCell :=
  ne_of_coord 0 (by simp [supp0Cell, entranceCell, pt])
@[simp] theorem supp0Cell_ne_selCell : supp0Cell ≠ selCell :=
  ne_of_coord 2 (by simp [supp0Cell, selCell, pt])
@[simp] theorem upCell_ne_armCell : upCell ≠ armCell :=
  ne_of_coord 2 (by simp [upCell, armCell, pt])
@[simp] theorem upCell_ne_entranceCell : upCell ≠ entranceCell :=
  ne_of_coord 0 (by simp [upCell, entranceCell, pt])
@[simp] theorem upCell_ne_selCell : upCell ≠ selCell :=
  ne_of_coord 1 (by simp [upCell, selCell, pt])
@[simp] theorem upCell_ne_supp0Cell : upCell ≠ supp0Cell :=
  ne_of_coord 1 (by simp [upCell, supp0Cell, pt])
@[simp] theorem supp1Cell_ne_armCell : supp1Cell ≠ armCell :=
  ne_of_coord 1 (by simp [supp1Cell, armCell, pt])
@[simp] theorem supp1Cell_ne_entranceCell : supp1Cell ≠ entranceCell :=
  ne_of_coord 0 (by simp [supp1Cell, entranceCell, pt])
@[simp] theorem supp1Cell_ne_selCell : supp1Cell ≠ selCell :=
  ne_of_coord 2 (by simp [supp1Cell, selCell, pt])
@[simp] theorem downCell_ne_armCell : downCell ≠ armCell :=
  ne_of_coord 2 (by simp [downCell, armCell, pt])
@[simp] theorem downCell_ne_entranceCell : downCell ≠ entranceCell :=
  ne_of_coord 0 (by simp [downCell, entranceCell, pt])
@[simp] theorem downCell_ne_selCell : downCell ≠ selCell :=
  ne_of_coord 1 (by simp [downCell, selCell, pt])
@[simp] theorem downCell_ne_supp1Cell : downCell ≠ supp1Cell :=
  ne_of_coord 1 (by simp [downCell, supp1Cell, pt])
@[simp] theorem downCell_ne_upCell : downCell ≠ upCell :=
  ne_of_coord 2 (by simp [downCell, upCell, pt])

/-! ## 3. Support, connectivity, and legality of the mode-0 initial state -/

/-- The five occupied cells of the mode-0 initial configuration. -/
def cells0 : Set (Geometry.Position 3) :=
  {armCell, entranceCell, selCell, supp0Cell, upCell}

theorem raw0_support : raw0.support = cells0 := by
  ext q
  simp only [Configuration.support, Set.mem_setOf_eq, cells0, Set.mem_insert_iff,
    Set.mem_singleton_iff, raw0]
  by_cases h1 : q = armCell
  · subst h1; simp
  · by_cases h2 : q = entranceCell
    · subst h2; simp [h1]
    · by_cases h3 : q = selCell
      · subst h3; simp [h1, h2]
      · by_cases h4 : q = supp0Cell
        · subst h4; simp [h1, h2, h3]
        · by_cases h5 : q = upCell
          · subst h5; simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4, h5]

theorem raw0_arm : raw0 armCell = some armTile := by simp [raw0]

/-- The four bonds of the mode-0 initial state, each strength one.  Together
they make the five cells a path, which is what `Stable` needs at temperature
one. -/
theorem bond0_arm_entrance :
    ATAM.Bonded gluePhysics.interactionLaw raw0 armCell entranceCell := by
  refine ⟨Geometry.Face.mk armCell xm, rfl, ?_, ?_⟩
  · exact (step_arm_entrance).symm
  · unfold PositiveBond; decide

theorem bond0_arm_sel :
    ATAM.Bonded gluePhysics.interactionLaw raw0 armCell selCell := by
  refine ⟨Geometry.Face.mk armCell yp, rfl, ?_, ?_⟩
  · exact (step_arm_sel).symm
  · unfold PositiveBond; decide

theorem bond0_sel_supp :
    ATAM.Bonded gluePhysics.interactionLaw raw0 selCell supp0Cell := by
  refine ⟨Geometry.Face.mk selCell zp, rfl, ?_, ?_⟩
  · exact (step_sel_supp0).symm
  · unfold PositiveBond; decide

theorem bond0_supp_block :
    ATAM.Bonded gluePhysics.interactionLaw raw0 supp0Cell upCell := by
  refine ⟨Geometry.Face.mk supp0Cell ym, rfl, ?_, ?_⟩
  · funext i; fin_cases i <;>
      simp [supp0Cell, upCell, pt, ym, Geometry.Face.neighbor,
        Geometry.Position.translate, Geometry.Direction.step,
        Geometry.AxisSign.coefficient]
  · unfold PositiveBond; decide


/-! ### Connectivity, stability, and the mode-0 legal state -/

private theorem mem0_arm : armCell ∈ cells0 := by simp [cells0]
private theorem mem0_entrance : entranceCell ∈ cells0 := by simp [cells0]
private theorem mem0_sel : selCell ∈ cells0 := by simp [cells0]
private theorem mem0_supp : supp0Cell ∈ cells0 := by simp [cells0]
private theorem mem0_up : upCell ∈ cells0 := by simp [cells0]

private abbrev E0 : Geometry.Position 3 → Geometry.Position 3 → Prop :=
  Geometry.RestrictedEdge (ATAM.Bonded gluePhysics.interactionLaw raw0) cells0

private theorem E0_symm {a b : Geometry.Position 3} (h : E0 a b) : E0 b a := by
  obtain ⟨ha, hb, hab⟩ := h
  exact ⟨hb, ha, hab.symm⟩

private theorem hub0 : ∀ x ∈ cells0, Relation.ReflTransGen E0 armCell x := by
  intro x hx
  simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨mem0_arm, mem0_entrance, bond0_arm_entrance⟩
  · exact Relation.ReflTransGen.single ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩
  · exact (Relation.ReflTransGen.single ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩).tail
      ⟨mem0_sel, mem0_supp, bond0_sel_supp⟩
  · exact ((Relation.ReflTransGen.single ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩).tail
      ⟨mem0_sel, mem0_supp, bond0_sel_supp⟩).tail
      ⟨mem0_supp, mem0_up, bond0_supp_block⟩

private theorem hub0' : ∀ x ∈ cells0, Relation.ReflTransGen E0 x armCell := by
  intro x hx
  simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (E0_symm ⟨mem0_arm, mem0_entrance, bond0_arm_entrance⟩)
  · exact Relation.ReflTransGen.single (E0_symm ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩)
  · exact (Relation.ReflTransGen.single (E0_symm ⟨mem0_sel, mem0_supp, bond0_sel_supp⟩)).tail
      (E0_symm ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩)
  · exact ((Relation.ReflTransGen.single (E0_symm ⟨mem0_supp, mem0_up, bond0_supp_block⟩)).tail
      (E0_symm ⟨mem0_sel, mem0_supp, bond0_sel_supp⟩)).tail
      (E0_symm ⟨mem0_arm, mem0_sel, bond0_arm_sel⟩)

/-- **The mode-0 initial state is binding-connected.** -/
theorem raw0_bindingConnected :
    ATAM.BindingConnected gluePhysics.interactionLaw raw0 := by
  rw [ATAM.BindingConnected, raw0_support]
  intro x hx y hy
  exact (hub0' x hx).trans (hub0 y hy)

/-- **The mode-0 initial state is stable at temperature one.**  Not hand-rolled:
at temperature one stability is exactly binding-connectedness. -/
theorem raw0_stable : Stable 1 gluePhysics.interactionLaw raw0 :=
  ATAM.stable_one_of_bindingConnected raw0_bindingConnected

/-- **The mode-0 initial state is an assembly.**  The same five-cell path, read
through grid adjacency instead of bonds. -/
theorem raw0_isAssembly : IsAssembly raw0 := by
  refine ⟨?_, ?_⟩
  · rw [raw0_support]; exact ⟨armCell, mem0_arm⟩
  · rw [raw0_support]
    intro x hx y hy
    have hmono : ∀ a b, E0 a b →
        Geometry.RestrictedEdge Geometry.Adjacent cells0 a b := by
      rintro a b ⟨ha, hb, f, hcell, hnb, -⟩
      refine ⟨ha, hb, ?_⟩
      rcases f with ⟨c, e⟩
      subst hcell; subst hnb
      exact Geometry.Adjacent.of_step _ e
    have hlift : ∀ {a b}, Relation.ReflTransGen E0 a b →
        Relation.ReflTransGen (Geometry.RestrictedEdge Geometry.Adjacent cells0) a b := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)
    exact hlift ((hub0' x hx).trans (hub0 y hy))

theorem raw0_usesOnly : UsesOnly tileSet raw0 := by
  intro q candidate hq
  by_cases h1 : q = armCell
  · subst h1; simp [raw0] at hq; simp [← hq, tileSet]
  · by_cases h2 : q = entranceCell
    · subst h2; simp [raw0, h1] at hq; simp [← hq, tileSet]
    · by_cases h3 : q = selCell
      · subst h3; simp [raw0, h1, h2] at hq; simp [← hq, tileSet]
      · by_cases h4 : q = supp0Cell
        · subst h4; simp [raw0, h1, h2, h3] at hq; simp [← hq, tileSet]
        · by_cases h5 : q = upCell
          · subst h5; simp [raw0, h1, h2, h3, h4] at hq; simp [← hq, tileSet]
          · simp [raw0, h1, h2, h3, h4, h5] at hq

/-- The mode-0 initial state, as a legal `System.State`. -/
def state0 : system.State :=
  ⟨raw0, raw0_usesOnly, raw0_isAssembly, raw0_stable⟩

@[simp] theorem state0_val : (state0 : RawAssembly 3 (GluePort Glue)) = raw0 := rfl


/-! ## 4. The mode-1 mirror -/

/-- The five occupied cells of the mode-1 initial configuration. -/
def cells1 : Set (Geometry.Position 3) :=
  {armCell, entranceCell, selCell, supp1Cell, downCell}

theorem raw1_support : raw1.support = cells1 := by
  ext q
  simp only [Configuration.support, Set.mem_setOf_eq, cells1, Set.mem_insert_iff,
    Set.mem_singleton_iff, raw1]
  by_cases h1 : q = armCell
  · subst h1; simp
  · by_cases h2 : q = entranceCell
    · subst h2; simp [h1]
    · by_cases h3 : q = selCell
      · subst h3; simp [h1, h2]
      · by_cases h4 : q = supp1Cell
        · subst h4; simp [h1, h2, h3]
        · by_cases h5 : q = downCell
          · subst h5; simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4, h5]

/-- The four bonds of the mode-1 initial state, each strength one.  Together
they make the five cells a path, which is what `Stable` needs at temperature
one. -/
theorem bond1_arm_entrance :
    ATAM.Bonded gluePhysics.interactionLaw raw1 armCell entranceCell := by
  refine ⟨Geometry.Face.mk armCell xm, rfl, ?_, ?_⟩
  · exact (step_arm_entrance).symm
  · unfold PositiveBond; decide

theorem bond1_arm_sel :
    ATAM.Bonded gluePhysics.interactionLaw raw1 armCell selCell := by
  refine ⟨Geometry.Face.mk armCell yp, rfl, ?_, ?_⟩
  · exact (step_arm_sel).symm
  · unfold PositiveBond; decide

theorem bond1_sel_supp :
    ATAM.Bonded gluePhysics.interactionLaw raw1 selCell supp1Cell := by
  refine ⟨Geometry.Face.mk selCell zm, rfl, ?_, ?_⟩
  · exact (step_sel_supp1).symm
  · unfold PositiveBond; decide

theorem bond1_supp_block :
    ATAM.Bonded gluePhysics.interactionLaw raw1 supp1Cell downCell := by
  refine ⟨Geometry.Face.mk supp1Cell ym, rfl, ?_, ?_⟩
  · funext i; fin_cases i <;>
      simp [supp1Cell, downCell, pt, ym, Geometry.Face.neighbor,
        Geometry.Position.translate, Geometry.Direction.step,
        Geometry.AxisSign.coefficient]
  · unfold PositiveBond; decide


/-! ### Connectivity, stability, and the mode-1 legal state -/

private theorem mem1_arm : armCell ∈ cells1 := by simp [cells1]
private theorem mem1_entrance : entranceCell ∈ cells1 := by simp [cells1]
private theorem mem1_sel : selCell ∈ cells1 := by simp [cells1]
private theorem mem1_supp : supp1Cell ∈ cells1 := by simp [cells1]
private theorem mem1_up : downCell ∈ cells1 := by simp [cells1]

private abbrev E1 : Geometry.Position 3 → Geometry.Position 3 → Prop :=
  Geometry.RestrictedEdge (ATAM.Bonded gluePhysics.interactionLaw raw1) cells1

private theorem E1_symm {a b : Geometry.Position 3} (h : E1 a b) : E1 b a := by
  obtain ⟨ha, hb, hab⟩ := h
  exact ⟨hb, ha, hab.symm⟩

private theorem hub1 : ∀ x ∈ cells1, Relation.ReflTransGen E1 armCell x := by
  intro x hx
  simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨mem1_arm, mem1_entrance, bond1_arm_entrance⟩
  · exact Relation.ReflTransGen.single ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩
  · exact (Relation.ReflTransGen.single ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩).tail
      ⟨mem1_sel, mem1_supp, bond1_sel_supp⟩
  · exact ((Relation.ReflTransGen.single ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩).tail
      ⟨mem1_sel, mem1_supp, bond1_sel_supp⟩).tail
      ⟨mem1_supp, mem1_up, bond1_supp_block⟩

private theorem hub1' : ∀ x ∈ cells1, Relation.ReflTransGen E1 x armCell := by
  intro x hx
  simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (E1_symm ⟨mem1_arm, mem1_entrance, bond1_arm_entrance⟩)
  · exact Relation.ReflTransGen.single (E1_symm ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩)
  · exact (Relation.ReflTransGen.single (E1_symm ⟨mem1_sel, mem1_supp, bond1_sel_supp⟩)).tail
      (E1_symm ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩)
  · exact ((Relation.ReflTransGen.single (E1_symm ⟨mem1_supp, mem1_up, bond1_supp_block⟩)).tail
      (E1_symm ⟨mem1_sel, mem1_supp, bond1_sel_supp⟩)).tail
      (E1_symm ⟨mem1_arm, mem1_sel, bond1_arm_sel⟩)

/-- **The mode-1 initial state is binding-connected.** -/
theorem raw1_bindingConnected :
    ATAM.BindingConnected gluePhysics.interactionLaw raw1 := by
  rw [ATAM.BindingConnected, raw1_support]
  intro x hx y hy
  exact (hub1' x hx).trans (hub1 y hy)

/-- **The mode-1 initial state is stable at temperature one.**  Not hand-rolled:
at temperature one stability is exactly binding-connectedness. -/
theorem raw1_stable : Stable 1 gluePhysics.interactionLaw raw1 :=
  ATAM.stable_one_of_bindingConnected raw1_bindingConnected

/-- **The mode-1 initial state is an assembly.**  The same five-cell path, read
through grid adjacency instead of bonds. -/
theorem raw1_isAssembly : IsAssembly raw1 := by
  refine ⟨?_, ?_⟩
  · rw [raw1_support]; exact ⟨armCell, mem1_arm⟩
  · rw [raw1_support]
    intro x hx y hy
    have hmono : ∀ a b, E1 a b →
        Geometry.RestrictedEdge Geometry.Adjacent cells1 a b := by
      rintro a b ⟨ha, hb, f, hcell, hnb, -⟩
      refine ⟨ha, hb, ?_⟩
      rcases f with ⟨c, e⟩
      subst hcell; subst hnb
      exact Geometry.Adjacent.of_step _ e
    have hlift : ∀ {a b}, Relation.ReflTransGen E1 a b →
        Relation.ReflTransGen (Geometry.RestrictedEdge Geometry.Adjacent cells1) a b := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)
    exact hlift ((hub1' x hx).trans (hub1 y hy))

theorem raw1_usesOnly : UsesOnly tileSet raw1 := by
  intro q candidate hq
  by_cases h1 : q = armCell
  · subst h1; simp [raw1] at hq; simp [← hq, tileSet]
  · by_cases h2 : q = entranceCell
    · subst h2; simp [raw1, h1] at hq; simp [← hq, tileSet]
    · by_cases h3 : q = selCell
      · subst h3; simp [raw1, h1, h2] at hq; simp [← hq, tileSet]
      · by_cases h4 : q = supp1Cell
        · subst h4; simp [raw1, h1, h2, h3] at hq; simp [← hq, tileSet]
        · by_cases h5 : q = downCell
          · subst h5; simp [raw1, h1, h2, h3, h4] at hq; simp [← hq, tileSet]
          · simp [raw1, h1, h2, h3, h4, h5] at hq

/-- The mode-1 initial state, as a legal `System.State`. -/
def state1 : system.State :=
  ⟨raw1, raw1_usesOnly, raw1_isAssembly, raw1_stable⟩

@[simp] theorem state1_val : (state1 : RawAssembly 3 (GluePort Glue)) = raw1 := rfl


/-! ## 5. Admissibility, realizability, and blocking -/

theorem admissible0 :
    AdmissibleInitial system footprint mode0 state0 where
  confined := by
    intro q hq
    rw [state0_val, raw0_support] at hq
    simp only [cells0, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact armCell_mem_owned
    · exact entranceCell_mem_owned
    · exact selCell_mem_owned
    · exact supp0Cell_mem_owned
    · exact upCell_mem_owned
  agrees := by unfold EnvironmentMode.Agrees; decide

theorem admissible1 :
    AdmissibleInitial system footprint mode1 state1 where
  confined := by
    intro q hq
    rw [state1_val, raw1_support] at hq
    simp only [cells1, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact armCell_mem_owned
    · exact entranceCell_mem_owned
    · exact selCell_mem_owned
    · exact supp1Cell_mem_owned
    · exact downCell_mem_owned
  agrees := by unfold EnvironmentMode.Agrees; decide

/-- Mode 0 is realizable, witnessed by an exhibited legal state. -/
theorem realizable0 : Realizable system footprint mode0 :=
  Realizable.of_admissibleInitial admissible0

/-- Mode 1 is realizable, witnessed by an exhibited legal state. -/
theorem realizable1 : Realizable system footprint mode1 :=
  Realizable.of_admissibleInitial admissible1

/-! ### Blocking, by vacancy

The blocker is not a Boolean oracle. It stops the wrong branch only because its
cell is occupied and `CanAttach` demands vacancy. -/

theorem mode0_immutable_up : mode0.immutable upCell = some block0Tile :=
  (mode0.immutable_eq_some_iff).mpr (by decide)

theorem mode1_immutable_down : mode1.immutable downCell = some block1Tile :=
  (mode1.immutable_eq_some_iff).mpr (by decide)

/-- **In mode 0 nothing can ever be attached at the up cell.** -/
theorem mode0_blocks_up (tile : TileType 3 (GluePort Glue)) :
    ¬ system.CanAttach state0 upCell tile :=
  EnvironmentMode.not_canAttach_of_immutable mode0 system admissible0.agrees
    mode0_immutable_up

/-- **In mode 1 nothing can ever be attached at the down cell.** -/
theorem mode1_blocks_down (tile : TileType 3 (GluePort Glue)) :
    ¬ system.CanAttach state1 downCell tile :=
  EnvironmentMode.not_canAttach_of_immutable mode1 system admissible1.agrees
    mode1_immutable_down

/-- The selector cell is occupied in **both** modes, by different tiles. This is
the root of the non-duplication argument: no selector can ever be placed
dynamically, so the mode-specific support chain cannot be bootstrapped in the
wrong mode. -/
theorem selCell_occupied_both :
    mode0.immutable selCell = some sel0Tile ∧
      mode1.immutable selCell = some sel1Tile :=
  ⟨(mode0.immutable_eq_some_iff).mpr (by decide),
   (mode1.immutable_eq_some_iff).mpr (by decide)⟩

theorem sel0Tile_ne_sel1Tile : sel0Tile ≠ sel1Tile := by decide

/-! ### Public aliases for acceptance

`#check` should be able to read the legality of both initial states directly,
rather than having to unfold a `Subtype`. -/

theorem initial0_isAssembly : IsAssembly (state0 : RawAssembly 3 (GluePort Glue)) :=
  raw0_isAssembly
theorem initial0_stable :
    Stable system.temperature system.glue.interactionLaw
      (state0 : RawAssembly 3 (GluePort Glue)) := raw0_stable
theorem initial1_isAssembly : IsAssembly (state1 : RawAssembly 3 (GluePort Glue)) :=
  raw1_isAssembly
theorem initial1_stable :
    Stable system.temperature system.glue.interactionLaw
      (state1 : RawAssembly 3 (GluePort Glue)) := raw1_stable

end BitReader
end Gadgets
end Tile
