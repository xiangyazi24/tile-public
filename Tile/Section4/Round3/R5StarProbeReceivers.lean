/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFProbeSource
import Tile.Section4.Round3.P5TOwnForeign
import Tile.Section4.Round3.P5TProbeUnion
import Tile.Section4.Round3.R5StarProbeForwardChain
import Tile.Section4.Round3.R5StarIntakeStock
import Tile.Section4.Round3.R5StarQ6WorkingResetContact
import Tile.Section4.Round3.R5StarProbeStationFaces
import Tile.Section4.Round3.R5StarProbeResetFaces

/-!
# Installed PROBE station and reset tiles: membership, faces, and whole-U* receivers

The installed PROBE station tile of a typed station role `a` in lane frame `j` is
`stile j a = seamRepairAll (tile j (repair (physicalSpell a)))` (the terminal-fork repair, the
frame, the P5 seam repair; `P5TDrivers.stationTileS` up to the side shift), and the installed
reset tile of a reset role `r` is `rtile j r = seamRepairAll (tile j (faces r))`.

* `stile_mem_star`, `rtile_mem_star`: both are tiles of the actual repaired stock U*;
* `stile_face`, `stile_none`, `rtile_face`, `rtile_none`: their framed faces (every typed face other
  than the terminal reset port keeps its closed spelling);
* `U5_recv`: **a U5 tile presenting a framed closed P5-class label is the installation image of a
  frame-zero PROBE station or reset tile with the label on the pulled-back face**, or the label is a
  seal launch received on `zp` (`P5TOwnPlatform.platform_fibre` on the stock, with
  `P5TOwnForeign.foreign_absent` and the F absence as input);
* `star_recv`: the same for every U* tile, given one U5 producer of the framed label (N excluded by
  the new-tile trichotomy `R5StarQ6WorkingResetContact.N_no_head`);
* `station_pull`, `reset_pull`: the frame-zero tiles are typed roles carrying the typed label;
* `station_recv`, `reset_recv`: the two specializations to a framed typed PROBE label and a framed
  reset port (F absence `R5StarFProbe.probe_absent` / `reset_absent`).

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarProbeReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.U4.Q6ESourceLabels (Closed)
open Tile.Section4.Round3.P5TOwnPlatform (Inv InstInv inst Absent Owner recv_z10b recv_q6e
  recv_race55 recv_eq_empty)
open Tile.Section4.Round3.P5TOwnFibre (turn Recv turn_opp)
open Tile.Section4.Round3.P5TOwnClass (P5Cls p5Cls_append)
open Tile.Section4.Round3.P5TOwnBase (oddLaunch evenLaunch)
open Tile.Section4.Round3.Q6StructuralProbeReader (Label labelSpell physicalSpell)
open Tile.Section4.Round3.R5StarProbeStationFaces (TS)
open Tile.Section4.Round3.R5StarProbeStationChain (NonTerm)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-! ## 1. The installed tiles -/

/-- The installed PROBE station tile of a typed station role in lane frame `j`. -/
def stile (j : Fin 4) (a : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  inst j (Z10BStructuralProbe.repair (physicalSpell a))

/-- The installed PROBE reset tile of a reset role in lane frame `j`. -/
def rtile (j : Fin 4) (r : Q6StructuralProbeResetLN.Role) : PhysicalTile 3 String :=
  inst j (Q6StructuralProbeResetLN.faces r)

theorem repair_mem {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    Z10BStructuralProbe.repair (physicalSpell a) ∈ Z10BStructuralProbe.stationFamily.stock := by
  unfold Z10BStructuralProbe.stationFamily Q6StructuralProbeFamily.stringFamily
  rw [Family.stock_map, Family.stock_map]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

theorem station_base {y : PhysicalTile 3 String} (hy : y ∈ Z10BStructuralProbe.stationFamily.stock) :
    y ∈ Z10BStructural.base.stock := by
  apply (Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Z10BStructuralCore.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))

theorem reset_base {y : PhysicalTile 3 String} (hy : y ∈ Z10BStructuralProbe.resetFamily.stock) :
    y ∈ Z10BStructural.base.stock := by
  apply (Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Z10BStructuralCore.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy))))

theorem base_inst_mem_star (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructural.base.stock) :
    inst j y ∈ DelayDepositRepairStock.starInventory.stock := by
  have hT : FrozenFrames.tile j y ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [P5TOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact R5StarIntakeStock.seam_mem_star (f := .z10b j) trivial hT

theorem base_inst_mem_U5 (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructural.base.stock) :
    inst j y ∈ P5SeamRepair.r5InventorySeam.stock := by
  have hT : FrozenFrames.tile j y ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [P5TOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact R5StarIntakeStock.seam_mem_U5 hT

/-- **Every installed PROBE station tile is a U* tile.** -/
theorem stile_mem_star (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ DelayDepositRepairStock.starInventory.stock :=
  base_inst_mem_star j (station_base (repair_mem ha))

theorem stile_mem_U5 (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ P5SeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (station_base (repair_mem ha))

theorem faces_mem_reset {r : Q6StructuralProbeResetLN.Role}
    (hk : Z10BStructuralProbe.keepReset r = true) :
    Q6StructuralProbeResetLN.faces r ∈ Z10BStructuralProbe.resetFamily.stock :=
  (Z10BStructuralProbe.mem_reset_stock _).mpr ⟨r, hk, rfl⟩

/-- **Every installed retained PROBE reset tile is a U* tile.** -/
theorem rtile_mem_star (j : Fin 4) {r : Q6StructuralProbeResetLN.Role}
    (hk : Z10BStructuralProbe.keepReset r = true) :
    rtile j r ∈ DelayDepositRepairStock.starInventory.stock :=
  base_inst_mem_star j (reset_base (faces_mem_reset hk))

theorem rtile_mem_U5 (j : Fin 4) {r : Q6StructuralProbeResetLN.Role}
    (hk : Z10BStructuralProbe.keepReset r = true) :
    rtile j r ∈ P5SeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (reset_base (faces_mem_reset hk))

/-! ## 2. Faces of the installed tiles -/

/-- Every typed PROBE spelling is closed. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) :=
  (Q6ESourceLabels.probeSpell_shaped l).2

/-- A seam repair preserves every blank face. -/
theorem seamRepair_none (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t e = none) :
    P5SeamRepair.seamRepair j t e = none := by
  have fork_none (p : Bool)
      (h : P5ForkReplacementDesign.oldFork j p e = none) :
      P5SeamRepair.seamFork j p e = none := by
    have he : e ≠ P5ForkReplacementDesign.outputDir j := by
      intro heq
      rw [heq, P5TOwnFibre.oldFork_output] at h
      cases h
    rw [P5SeamRepair.seamFork_off_output j p e he]
    exact h
  unfold P5SeamRepair.seamRepair
  split_ifs with htrue hfalse
  · exact fork_none true (by simpa only [htrue] using ht)
  · exact fork_none false (by simpa only [hfalse] using ht)
  · exact ht

theorem seamRepairAll_none (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : P5SeamRepair.seamRepairAll t e = none :=
  seamRepair_none 0 _ e (seamRepair_none 1 _ e (seamRepair_none 3 t e ht))

/-- A blank frame-zero face remains blank in the installed frame. -/
theorem inst_none (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : inst j t (turn j e) = none := by
  apply seamRepairAll_none
  rw [P5TOwnFibre.tile_turn, ht]
  rfl

/-- A typed station face other than the terminal reset port keeps its framed closed spelling. -/
theorem stile_face (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (h : a d = some l) (hnt : NonTerm l) :
    stile j a (turn j d) = some (FrozenFrames.label j (labelSpell l)) :=
  P5TOwnFibre.inst_face j _ d _ (probe_closed l)
    (R5StarProbeForwardChain.repaired_nonterm_face a d l h hnt)

theorem repair_none (t : PhysicalTile 3 String) (d : Direction 3) (h : t d = none) :
    Z10BStructuralProbe.repair t d = none := by
  unfold Z10BStructuralProbe.repair
  split_ifs
  · unfold Q6InventoryRepair.sideZeroFork
    split_ifs with hd
    · subst hd; rw [h]; rfl
    · exact h
  · exact h

/-- A blank typed station face stays blank. -/
theorem stile_none (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (h : a d = none) :
    stile j a (turn j d) = none :=
  inst_none j _ d
    (repair_none _ d (by simp only [physicalSpell, h, Option.map_none]))

theorem reset_closed (g : Q6StructuralProbeResetLN.Port) :
    Closed (Q6StructuralProbeResetLN.spell g) :=
  (Q6ESourceLabels.resetSpell_shaped g).2

/-- A typed reset face keeps its framed closed spelling. -/
theorem rtile_face (j : Fin 4) (r : Q6StructuralProbeResetLN.Role) (d : Direction 3)
    (g : Q6StructuralProbeResetLN.Port) (h : Q6StructuralProbeResetLN.typedFaces r d = some g) :
    rtile j r (turn j d) = some (FrozenFrames.label j (Q6StructuralProbeResetLN.spell g)) :=
  P5TOwnFibre.inst_face j _ d _ (reset_closed g)
    (by simp only [Q6StructuralProbeResetLN.faces, h, Option.map_some])

/-- A blank typed reset face stays blank. -/
theorem rtile_none (j : Fin 4) (r : Q6StructuralProbeResetLN.Role) (d : Direction 3)
    (h : Q6StructuralProbeResetLN.typedFaces r d = none) : rtile j r (turn j d) = none :=
  inst_none j _ d
    (by simp only [Q6StructuralProbeResetLN.faces, h, Option.map_none])

/-! ## 3. The U5 and U* receivers of a framed closed class label -/

/-- The PROBE frame-zero alternatives of a receiver. -/
def ProbeAlt (y : PhysicalTile 3 String) (d : Direction 3) (ℓ : String) : Prop :=
  y ∈ Z10BStructuralProbe.stationFamily.stock ∨ y ∈ Z10BStructuralProbe.resetFamily.stock ∨
    (d = zp ∧ (ℓ = oddLaunch ∨ ℓ = evenLaunch))

set_option linter.constructorNameAsVariable false in
/-- **U5 receivers of a framed closed class label.** -/
theorem U5_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (FrozenFrames.label j ℓ)) (D : Direction 3)
    (x : PhysicalTile 3 String) (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (FrozenFrames.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  obtain ⟨k, hk⟩ := Tile.Section4.U4.Inventory.mem_stock.mp hx
  have hD : D = turn j ((turn j).symm D) := (Equiv.apply_symm_apply _ _).symm
  have hrecv : x ∈ Recv (Inv.family k) (turn j ((turn j).symm D)) (FrozenFrames.label j ℓ) := by
    rw [← hD]
    exact Family.mem_fibre.mpr ⟨hk, hxD⟩
  by_cases ho : Owner k
  · cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Family.mem_fibre.mp hy).2, ?_⟩
        rcases P5TOwnBase.base_fibre_mem _ ℓ hc y hy with h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inl hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Family.mem_fibre.mp hy).2, ?_⟩
        rcases P5TOwnBase.q6e_fibre_mem _ ℓ hc y hy with h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inr hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | race55 j' =>
      rw [recv_race55 j' j ℓ hℓ hc] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | f j' =>
      rw [recv_eq_empty (hf j')] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | _ => exact (ho : False).elim
  · exact absurd hxD (P5TOwnForeign.foreign_absent k ho _ (p5Cls_append _ _ hc) x hk D)

/-- **Whole-U* receivers of a framed closed class label**, given one U5 producer. -/
theorem star_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (FrozenFrames.label j ℓ)) (hH : DelayDepositQ6Foreign.Head ℓ)
    (y0 : PhysicalTile 3 String) (hy0 : y0 ∈ P5SeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (FrozenFrames.label j ℓ))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hxD : x D = some (FrozenFrames.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  rcases (DelayDepositRepairStock.mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · exact U5_recv j ℓ hℓ hc hf D x hold hxD
  · exact absurd hxD (R5StarQ6WorkingResetContact.N_no_head hH j y0 hy0 dy hy0l x hnew D)

/-! ## 4. Pullback to typed roles -/

theorem closed_ne_side0 {ℓ : String} (hℓ : Closed ℓ) (m : String) : ℓ ≠ m ++ "#side0" := by
  intro h
  have h1 : (m ++ "#side0").toList.getLast? = some ']' := h ▸ hℓ
  have h2 : P5TOwnStrings.lastChar (m ++ "#side0") = some '0' := by
    rw [P5TOwnStrings.lastChar_append _ (by decide)]; rfl
  exact absurd (h1.symm.trans h2) (by decide)

theorem label_ne_side0 (l : Label) (m : String) : labelSpell l ≠ m ++ "#side0" :=
  closed_ne_side0 (probe_closed l) m

theorem spell_ne_side0 (g : Q6StructuralProbeResetLN.Port) (m : String) :
    Q6StructuralProbeResetLN.spell g ≠ m ++ "#side0" :=
  closed_ne_side0 (reset_closed g) m

/-- A frame-zero station tile is the repaired spelling of a typed station role. -/
theorem station_typed {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructuralProbe.stationFamily.stock) :
    ∃ a ∈ TS, y = Z10BStructuralProbe.repair (physicalSpell a) := by
  unfold Z10BStructuralProbe.stationFamily Q6StructuralProbeFamily.stringFamily at hy
  rw [Family.stock_map, Family.stock_map] at hy
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨a, ha, rfl⟩

/-- A repaired station face carrying a closed spelling is the plain spelling of the typed face. -/
theorem repair_closed_face (a : PhysicalTile 3 Label) (d : Direction 3) (m : String)
    (hm : ∀ m0, m ≠ m0 ++ "#side0")
    (h : Z10BStructuralProbe.repair (physicalSpell a) d = some m) :
    ∃ l, a d = some l ∧ labelSpell l = m := by
  rcases Q6eTypedProbe.repair_face _ _ _ h with h' | ⟨m0, -, rfl⟩
  · exact Option.map_eq_some_iff.mp h'
  · exact absurd rfl (hm m0)

/-- **Station pullback at a typed PROBE label.** -/
theorem station_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructuralProbe.stationFamily.stock) {d : Direction 3} {l : Label}
    (hd : y d = some (labelSpell l)) :
    ∃ a ∈ TS, y = Z10BStructuralProbe.repair (physicalSpell a) ∧ a d = some l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l', hl', he⟩ := repair_closed_face a d _ (label_ne_side0 l) hd
  have := P5TSpellReflect.labelSpell_injective he
  subst this
  exact ⟨a, ha, rfl, hl'⟩

/-- **Station pullback at a reset port spelling.** -/
theorem station_pull_port {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructuralProbe.stationFamily.stock) {d : Direction 3}
    {g : Q6StructuralProbeResetLN.Port} (hd : y d = some (Q6StructuralProbeResetLN.spell g)) :
    ∃ a ∈ TS, y = Z10BStructuralProbe.repair (physicalSpell a) ∧
      ∃ l, a d = some l ∧ Q6StructuralProbeResetLN.spell g = labelSpell l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l, hl, he⟩ := repair_closed_face a d _ (spell_ne_side0 g) hd
  exact ⟨a, ha, rfl, l, hl, he.symm⟩

/-- **Reset pullback**: a frame-zero reset tile is a retained typed role, with its typed port. -/
theorem reset_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Z10BStructuralProbe.resetFamily.stock) {d : Direction 3} {m : String}
    (hd : y d = some m) :
    ∃ r, Z10BStructuralProbe.keepReset r = true ∧ y = Q6StructuralProbeResetLN.faces r ∧
      ∃ g, Q6StructuralProbeResetLN.typedFaces r d = some g ∧
        Q6StructuralProbeResetLN.spell g = m := by
  obtain ⟨r, hk, rfl⟩ := (Z10BStructuralProbe.mem_reset_stock y).mp hy
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨r, hk, rfl, g, hg, he⟩

/-! ## 5. The two specializations -/

/-- **Whole-U* receivers of a framed typed PROBE label.** -/
theorem station_recv (j : Fin 4) (l : Label)
    (y0 : PhysicalTile 3 String) (hy0 : y0 ∈ P5SeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (FrozenFrames.label j (labelSpell l)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hxD : x D = some (FrozenFrames.label j (labelSpell l))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (labelSpell l) ∧
      ProbeAlt y ((turn j).symm D) (labelSpell l) :=
  star_recv j _ (probe_closed l) (P5TOwnClass.probe_headIn l)
    (fun j' => R5StarFProbe.probe_absent j' j l) (DelayDepositQ6Foreign.probe_label_head l)
    y0 hy0 dy hy0l D x hx hxD

/-- **Whole-U* receivers of a framed PROBE reset port.** -/
theorem reset_recv (j : Fin 4) (g : Q6StructuralProbeResetLN.Port)
    (y0 : PhysicalTile 3 String) (hy0 : y0 ∈ P5SeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hy0l : y0 dy = some (FrozenFrames.label j (Q6StructuralProbeResetLN.spell g)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hxD : x D = some (FrozenFrames.label j (Q6StructuralProbeResetLN.spell g))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (Q6StructuralProbeResetLN.spell g) ∧
      ProbeAlt y ((turn j).symm D) (Q6StructuralProbeResetLN.spell g) :=
  star_recv j _ (reset_closed g) (P5TOwnClass.reset_port_headIn g)
    (fun j' => R5StarFProbe.reset_absent j' j g) (DelayDepositQ6Foreign.probe_reset_port_head g)
    y0 hy0 dy hy0l D x hx hxD

end Tile.Section4.Round3.R5StarProbeReceivers

#print axioms Tile.Section4.Round3.R5StarProbeReceivers.stile_mem_star
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.rtile_mem_star
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.stile_face
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.stile_none
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.rtile_face
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.U5_recv
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.star_recv
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.station_pull
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.station_pull_port
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.reset_pull
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.station_recv
#print axioms Tile.Section4.Round3.R5StarProbeReceivers.reset_recv
