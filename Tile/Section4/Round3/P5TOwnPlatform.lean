/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TOwnBase
public import Tile.Section4.U4.R5Platform

@[expose] public section


/-!
# The platform receivers of an exposed P5 label (P5T, step 5, the platform assembly)

The native simulator's tile set is the installed inventory `R5Platform.installedInventory`: the
21 catalogue families of `R5Inventory.r5Inventory`, each installed through the P5 seam repair
(`P5TOwnFibre.installed`).  The statements below are made for any system `U` on that stock
with the temperature-one bond law (`OnPlatform U`); the native simulator `D.simulator` is an
instance (`R5NextLU.simulator_bond`), taken in `P5TOwnShape`.  For a structural P5 tile
`seamRepairAll (tile j u)` exposing a closed class label `ℓ` across the frame-zero face `e0`:

* `mem_incoming_owner`: a receiver lies in an owner family (`Owner`: Z10B, structural Q6E,
  RACE55, F) once every other family is absent from the framed label (`Absent`);
* `recv_z10b`, `recv_q6e`, `recv_race55`: the installed fibres of the three frozen-frame owners
  (`P5TOwnFibre.recv_frame` with the class-shape facts of `P5TOwnBase` and
  `P5TOwnFibre`); RACE55 carries no closed label;
* `platform_fibre`: **the platform receivers are the installation image of the frame-zero
  receivers in the Z10B and structural Q6E sources**, given absence of the other families;
* `platform_receiver_mem`: hence every receiver is the installation image of a PROBE station or
  reset tile (or of a seal tile at the launch label on `zp`) with the label on the frame-zero
  face.

What `platform_p5_open_shape` still needs at each visited face is frame-zero: the fibres of
`Z10BStructuralProbe.stationFamily` and `resetFamily` at the exposed label are the next tile
(forward) or empty (lateral), and the absence facts for the non-owner families
(`P5TOwnForeign`).  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zp)
open Tile.Section4.U4
open Tile.Section4.U4.P5SeamRepair (seamRepairAll)
open Tile.Section4.U4.FrozenFrames (label tile)
open Tile.Section4.U4.Q6ESourceLabels (Closed)
open Tile.Section4.Round3.P5TOwnStrings
open Tile.Section4.Round3.P5TOwnFibre
open Tile.Section4.Round3.P5TOwnClass
open Tile.Section4.Round3.P5TOwnBase

/-- The v7g inventory. -/
abbrev Inv := R5Inventory.r5Inventory

/-- The installed (seam-repaired) inventory; its stock is the platform tile set. -/
abbrev InstInv := R5Platform.installedInventory

/-- Every installed family is the v7g family installed through the seam repair. -/
theorem installed_family (k : Inv.Fam) : InstInv.family k = installed (Inv.family k) := rfl

/-- The installation map of the lane frame `j`. -/
abbrev inst (j : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  seamRepairAll (tile j u)

/-! ## 1. Receivers in a system on the installed stock are receivers in a catalogue family -/

/-- A system on the installed stock with the temperature-one bond law: `U.tileSet` is the
installed inventory and a bond is an equal nonblank label (the native simulator
`R5CodeData.simulator` on `R5Platform.platform`). -/
structure OnPlatform (U : System 3 String) : Prop where
  tileSet : ∀ x, x ∈ U.tileSet ↔ x ∈ InstInv.stock
  bond : ∀ a b : GluePort String, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome

theorem mem_incoming {U : System 3 String} (hU : OnPlatform U) (x u : PhysicalTile 3 String)
    (e : Direction 3) :
    x ∈ incomingTiles U u e ↔
      x ∈ InstInv.stock ∧ x e.opposite = u e ∧ (u e).isSome := by
  rw [mem_incomingTiles, hU.bond, hU.tileSet]

theorem mem_incoming_iff {U : System 3 String} (hU : OnPlatform U) (u : PhysicalTile 3 String)
    (e : Direction 3) (m : String)
    (hu : u e = some m) (x : PhysicalTile 3 String) :
    x ∈ incomingTiles U u e ↔ ∃ k, x ∈ Recv (Inv.family k) e.opposite m := by
  rw [mem_incoming hU, hu, Inventory.mem_stock]
  simp only [Family.mem_fibre, Option.isSome_some, and_true]
  constructor
  · rintro ⟨⟨k, hk⟩, hx⟩
    exact ⟨k, hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨⟨k, hk⟩, hx⟩

/-! ## 2. Families that never present the label drop out -/

/-- The installed family `k` presents the label `m` on no face of any of its tiles. -/
def Absent (k : Inv.Fam) (m : String) : Prop :=
  ∀ x ∈ (InstInv.family k).stock, ∀ d, x d ≠ some m

theorem recv_eq_empty {k : Inv.Fam} {m : String} (h : Absent k m) (d : Direction 3) :
    Recv (Inv.family k) d m = ∅ := by
  ext x
  simp only [Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  exact h x hx d hd

/-- The catalogue constructors that may own an exposed P5 label: the Z10B frames (PROBE station
and reset, CHAIN), the structural Q6E frames (sharing the PROBE components), RACE55 (the apex
head at the terminal handoff, the seam forks) and F (the only family the phase-0 census did not
cover). -/
def Owner : Inv.Fam → Prop
  | .z10b _ => True
  | .q6e _ => True
  | .race55 _ => True
  | .f _ => True
  | _ => False

/-- **The simulator fibre is carried by the owner families** once every other family is absent
from the label. -/
theorem mem_incoming_owner {U : System 3 String} (hU : OnPlatform U) (u : PhysicalTile 3 String)
    (e : Direction 3) (m : String)
    (hu : u e = some m) (hfree : ∀ k, ¬ Owner k → Absent k m) (x : PhysicalTile 3 String) :
    x ∈ incomingTiles U u e ↔
      ∃ k, Owner k ∧ x ∈ Recv (Inv.family k) e.opposite m := by
  rw [mem_incoming_iff hU u e m hu]
  constructor
  · rintro ⟨k, hk⟩
    by_cases ho : Owner k
    · exact ⟨k, ho, hk⟩
    · have hk' := Family.mem_fibre.mp hk
      exact absurd hk'.2 (hfree k ho x hk'.1 _)
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-! ## 3. The three frozen-frame owner families -/

theorem z10b_stock (j' : Fin 4) :
    (Inv.family (.z10b j')).stock = Z10BStructural.base.stock.image (tile j') := by
  change (FrozenFrames.family j' Z10BStructural.base).stock = _
  exact FrozenFrames.stock_family _ _

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = R5Q6Lo3Q6EStructural.sourceBase.stock.image (tile j') := by
  change (FrozenFrames.family j' R5Q6Lo3Q6EStructural.sourceBase).stock = _
  exact FrozenFrames.stock_family _ _

theorem race55_stock (j' : Fin 4) :
    (Inv.family (.race55 j')).stock = Race55Source.stringFamily.stock.image (tile j') := by
  change (if j'.val = 0 then Race55Source.stringFamily
    else FrozenFrames.family j' Race55Source.stringFamily).stock = _
  by_cases h : j'.val = 0
  · have h0 : j' = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, FrozenFrames.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact FrozenFrames.stock_family _ _

/-- **The installed Z10B fibre** at a framed closed class label. -/
theorem recv_z10b (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.z10b j')) (turn j d0) (label j ℓ) =
      if j' = j then (Z10BStructural.base.fibre d0 (some ℓ)).image (inst j) else ∅ :=
  recv_frame _ _ j' (z10b_stock j') P5Cls p5Cls_append classShaped_base sideZero_headIn
    j ℓ hℓ hc d0

/-- **The installed structural Q6E fibre** at a framed closed class label. -/
theorem recv_q6e (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.q6e j')) (turn j d0) (label j ℓ) =
      if j' = j then (R5Q6Lo3Q6EStructural.sourceBase.fibre d0 (some ℓ)).image (inst j)
      else ∅ :=
  recv_frame _ _ j' (q6e_stock j') P5Cls p5Cls_append (classShaped_q6e P5Cls) sideZero_headIn
    j ℓ hℓ hc d0

/-- **The installed RACE55 fibre** at a framed closed class label is empty. -/
theorem recv_race55 (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (d0 : Direction 3) :
    Recv (Inv.family (.race55 j')) (turn j d0) (label j ℓ) = ∅ := by
  rw [recv_frame _ _ j' (race55_stock j') P5Cls p5Cls_append (classShaped_race55 P5Cls)
    sideZero_headIn j ℓ hℓ hc d0, race55_fibre_empty d0 ℓ hℓ, Finset.image_empty]
  split_ifs <;> rfl

/-! ## 4. The platform fibre -/

/-- **The platform receivers of an exposed closed class label are the installation image of the
frame-zero receivers in the Z10B and structural Q6E sources.** -/
theorem platform_fibre {U : System 3 String} (hU : OnPlatform U) (j : Fin 4)
    (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hu : u e0 = some ℓ) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hfree : ∀ k, ¬ Owner k → Absent k (label j ℓ))
    (hf : ∀ j', Absent (.f j') (label j ℓ)) :
    incomingTiles U (inst j u) (turn j e0) =
      (Z10BStructural.base.fibre e0.opposite (some ℓ) ∪
        R5Q6Lo3Q6EStructural.sourceBase.fibre e0.opposite (some ℓ)).image (inst j) := by
  ext x
  rw [mem_incoming_owner hU _ _ _ (inst_face j u e0 ℓ hℓ hu) hfree, ← turn_opp]
  constructor
  · rintro ⟨k, hk, hx⟩
    cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hx
      split_ifs at hx with hjj
      · subst hjj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, rfl⟩
      · exact absurd hx (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hx
      split_ifs at hx with hjj
      · subst hjj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨y, Finset.mem_union_right _ hy, rfl⟩
      · exact absurd hx (Finset.notMem_empty _)
    | race55 j' =>
      rw [recv_race55 j' j ℓ hℓ hc] at hx
      exact absurd hx (Finset.notMem_empty _)
    | f j' =>
      rw [recv_eq_empty (hf j')] at hx
      exact absurd hx (Finset.notMem_empty _)
    | _ => exact (hk : False).elim
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · refine ⟨.z10b j, trivial, ?_⟩
      rw [recv_z10b j j ℓ hℓ hc, if_pos rfl]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · refine ⟨.q6e j, trivial, ?_⟩
      rw [recv_q6e j j ℓ hℓ hc, if_pos rfl]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

/-- **Every platform receiver of an exposed closed class label is the installation image of a
PROBE station or reset tile with the label on the frame-zero receiving face**, or of a seal head
at the launch label on `zp`. -/
theorem platform_receiver_mem {U : System 3 String} (hU : OnPlatform U) (j : Fin 4)
    (u : PhysicalTile 3 String) (e0 : Direction 3)
    (ℓ : String) (hu : u e0 = some ℓ) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hfree : ∀ k, ¬ Owner k → Absent k (label j ℓ))
    (hf : ∀ j', Absent (.f j') (label j ℓ))
    (x : PhysicalTile 3 String) (hx : x ∈ incomingTiles U (inst j u) (turn j e0)) :
    ∃ y, inst j y = x ∧ y e0.opposite = some ℓ ∧
      (y ∈ Z10BStructuralProbe.stationFamily.stock ∨
        y ∈ Z10BStructuralProbe.resetFamily.stock ∨
        (e0.opposite = zp ∧ (ℓ = oddLaunch ∨ ℓ = evenLaunch))) := by
  rw [platform_fibre hU j u e0 ℓ hu hℓ hc hfree hf] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨y, rfl, ?_, ?_⟩
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact (Family.mem_fibre.mp hy).2
    · exact (Family.mem_fibre.mp hy).2
  · rcases Finset.mem_union.mp hy with hy | hy
    · rcases base_fibre_mem _ ℓ hc y hy with h | h | ⟨-, hd, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hd, Or.inl hl⟩)
    · rcases q6e_fibre_mem _ ℓ hc y hy with h | h | ⟨-, hd, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hd, Or.inr hl⟩)

/-- Conversely, the installation image of a frame-zero PROBE receiver is a platform receiver. -/
theorem platform_receiver_of_source {U : System 3 String} (hU : OnPlatform U) (j : Fin 4)
    (u : PhysicalTile 3 String) (e0 : Direction 3)
    (ℓ : String) (hu : u e0 = some ℓ) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hfree : ∀ k, ¬ Owner k → Absent k (label j ℓ))
    (hf : ∀ j', Absent (.f j') (label j ℓ))
    (y : PhysicalTile 3 String) (hy : y ∈ Z10BStructural.base.stock) (hyd : y e0.opposite = some ℓ) :
    inst j y ∈ incomingTiles U (inst j u) (turn j e0) := by
  rw [platform_fibre hU j u e0 ℓ hu hℓ hc hfree hf]
  exact Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ (Family.mem_fibre.mpr ⟨hy, hyd⟩), rfl⟩

end Tile.Section4.Round3.P5TOwnPlatform

#print axioms Tile.Section4.Round3.P5TOwnPlatform.mem_incoming_owner
#print axioms Tile.Section4.Round3.P5TOwnPlatform.recv_z10b
#print axioms Tile.Section4.Round3.P5TOwnPlatform.platform_fibre
#print axioms Tile.Section4.Round3.P5TOwnPlatform.platform_receiver_mem
