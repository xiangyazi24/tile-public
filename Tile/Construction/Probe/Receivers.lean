/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeSource
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.Probe.TailProbeUnion
import Tile.Construction.Probe.ForwardChain
import Tile.Construction.Intake.Stock
import Tile.Construction.Prefix.WorkingResetContact
import Tile.Construction.Probe.StationFaces
import Tile.Construction.Probe.ResetFaces

/-!
# Installed PROBE station and reset tiles: membership, faces, and whole-U* receivers

The installed PROBE station tile of a typed station role `a` in lane frame `j` is
`stile j a = seamRepairAll (tile j (repair (physicalSpell a)))` (the terminal-fork repair, the
frame, the P5 seam repair; `Tile.Construction.Prefix.ProbeTailDrivers.stationTileS` up to the side
shift), and the installed reset tile of a reset role `r` is `rtile j r = seamRepairAll (tile j
(faces r))`.

* `stile_mem_star`, `rtile_mem_star`: both are tiles of the actual repaired stock U*;
* `stile_face`, `stile_none`, `rtile_face`, `rtile_none`: their framed faces (every typed face other
  than the terminal reset port keeps its closed spelling);
* `U5_recv`: **a U5 tile presenting a framed closed P5-class label is the installation image of a
  frame-zero PROBE station or reset tile with the label on the pulled-back face**, or the label is a
  seal launch received on `zp` (`Tile.Construction.Probe.TailOwnPlatform.platform_fibre` on the
  stock, with `Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent` and the F absence as
  input);
* `star_recv`: the same for every U* tile, given one U5 producer of the framed label (N excluded by
  the new-tile trichotomy `Tile.Construction.Prefix.WorkingResetContact.N_no_head`);
* `station_pull`, `reset_pull`: the frame-zero tiles are typed roles carrying the typed label;
* `station_recv`, `reset_recv`: the two specializations to a framed typed PROBE label and a framed
  reset port (F absence `Tile.Construction.Family.FProbe.probe_absent` / `reset_absent`).

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Receivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)
open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv inst Absent Owner recv_z10b recv_q6e
  recv_race55 recv_eq_empty)
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn Recv turn_opp)
open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls p5Cls_append)
open Tile.Construction.FrameZero.ProbeTailOwnBase (oddLaunch evenLaunch)
open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)
open Tile.Construction.Probe.StationFaces (TS)
open Tile.Construction.Probe.StationChain (NonTerm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-! ## 1. The installed tiles -/

/-- The installed PROBE station tile of a typed station role in lane frame `j`. -/
def stile (j : Fin 4) (a : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  inst j (Tile.Construction.FrameZero.Probe.repair (physicalSpell a))

/-- The installed PROBE reset tile of a reset role in lane frame `j`. -/
def rtile (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) : PhysicalTile 3 String :=
  inst j (Tile.Construction.Prefix.ProbeResetLN.faces r)

theorem repair_mem {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∈
        Tile.Construction.FrameZero.Probe.stationFamily.stock := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

theorem station_base {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Tile.Construction.FrameZero.Core.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))

theorem reset_base {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Tile.Construction.FrameZero.Core.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy))))

theorem base_inst_mem_star (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    inst j y ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hT : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .z10b j) trivial hT

theorem base_inst_mem_U5 (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    inst j y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hT : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact Tile.Construction.Intake.Stock.seam_mem_U5 hT

/-- **Every installed PROBE station tile is a U* tile.** -/
theorem stile_mem_star (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  base_inst_mem_star j (station_base (repair_mem ha))

theorem stile_mem_U5 (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (station_base (repair_mem ha))

theorem faces_mem_reset {r : Tile.Construction.Prefix.ProbeResetLN.Role}
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    Tile.Construction.Prefix.ProbeResetLN.faces r ∈
        Tile.Construction.FrameZero.Probe.resetFamily.stock :=
  (Tile.Construction.FrameZero.Probe.mem_reset_stock _).mpr ⟨r, hk, rfl⟩

/-- **Every installed retained PROBE reset tile is a U* tile.** -/
theorem rtile_mem_star (j : Fin 4) {r : Tile.Construction.Prefix.ProbeResetLN.Role}
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    rtile j r ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  base_inst_mem_star j (reset_base (faces_mem_reset hk))

theorem rtile_mem_U5 (j : Fin 4) {r : Tile.Construction.Prefix.ProbeResetLN.Role}
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    rtile j r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (reset_base (faces_mem_reset hk))

/-! ## 2. Faces of the installed tiles -/

/-- Every typed PROBE spelling is closed. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) :=
  (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2

/-- A seam repair preserves every blank face. -/
theorem seamRepair_none (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t e = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t e = none := by
  have fork_none (p : Bool)
      (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p e = none) :
      Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p e = none := by
    have he : e ≠ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j := by
      intro heq
      rw [heq, Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output] at h
      cases h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p e he]
    exact h
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs with htrue hfalse
  · exact fork_none true (by simpa only [htrue] using ht)
  · exact fork_none false (by simpa only [hfalse] using ht)
  · exact ht

theorem seamRepairAll_none (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t e = none :=
  seamRepair_none 0 _ e (seamRepair_none 1 _ e (seamRepair_none 3 t e ht))

/-- A blank frame-zero face remains blank in the installed frame. -/
theorem inst_none (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : inst j t (turn j e) = none := by
  apply seamRepairAll_none
  rw [Tile.Construction.FrameZero.ProbeTailOwnFibre.tile_turn, ht]
  rfl

/-- A typed station face other than the terminal reset port keeps its framed closed spelling. -/
theorem stile_face (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (h : a d = some l) (hnt : NonTerm l) :
    stile j a (turn j d) = some (Tile.Construction.Frames.Frozen.label j (labelSpell l)) :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face j _ d _ (probe_closed l)
    (Tile.Construction.Probe.ForwardChain.repaired_nonterm_face a d l h hnt)

theorem repair_none (t : PhysicalTile 3 String) (d : Direction 3) (h : t d = none) :
    Tile.Construction.FrameZero.Probe.repair t d = none := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork
    split_ifs with hd
    · subst hd; rw [h]; rfl
    · exact h
  · exact h

/-- A blank typed station face stays blank. -/
theorem stile_none (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (h : a d = none) :
    stile j a (turn j d) = none :=
  inst_none j _ d
    (repair_none _ d (by simp only [physicalSpell, h, Option.map_none]))

theorem reset_closed (g : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Closed (Tile.Construction.Prefix.ProbeResetLN.spell g) :=
  (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped g).2

/-- A typed reset face keeps its framed closed spelling. -/
theorem rtile_face (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) (d : Direction 3)
    (g : Tile.Construction.Prefix.ProbeResetLN.Port) (h :
        Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = some g) :
    rtile j r (turn j d) = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g)) :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face j _ d _ (reset_closed g)
    (by simp only [Tile.Construction.Prefix.ProbeResetLN.faces, h, Option.map_some])

/-- A blank typed reset face stays blank. -/
theorem rtile_none (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) (d : Direction 3)
    (h : Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = none) : rtile j r (turn j d) =
        none :=
  inst_none j _ d
    (by simp only [Tile.Construction.Prefix.ProbeResetLN.faces, h, Option.map_none])

/-! ## 3. The U5 and U* receivers of a framed closed class label -/

/-- The PROBE frame-zero alternatives of a receiver. -/
def ProbeAlt (y : PhysicalTile 3 String) (d : Direction 3) (ℓ : String) : Prop :=
  y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨ y ∈
      Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
    (d = zp ∧ (ℓ = oddLaunch ∨ ℓ = evenLaunch))

set_option linter.constructorNameAsVariable false in
/-- **U5 receivers of a framed closed class label.** -/
theorem U5_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ)) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  obtain ⟨k, hk⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  have hD : D = turn j ((turn j).symm D) := (Equiv.apply_symm_apply _ _).symm
  have hrecv : x ∈ Recv (Inv.family k) (turn j ((turn j).symm D))
      (Tile.Construction.Frames.Frozen.label j ℓ) := by
    rw [← hD]
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨hk, hxD⟩
  by_cases ho : Owner k
  · cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inl hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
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
  · exact absurd hxD (Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k ho _
      (p5Cls_append _ _ hc) x hk D)

/-- **Whole-U* receivers of a framed closed class label**, given one U5 producer. -/
theorem star_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ))
        (hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head ℓ)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j ℓ))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · exact U5_recv j ℓ hℓ hc hf D x hold hxD
  · exact absurd hxD (Tile.Construction.Prefix.WorkingResetContact.N_no_head hH j y0 hy0 dy hy0l x
      hnew D)

/-! ## 4. Pullback to typed roles -/

theorem closed_ne_side0 {ℓ : String} (hℓ : Closed ℓ) (m : String) : ℓ ≠ m ++ "#side0" := by
  intro h
  have h1 : (m ++ "#side0").toList.getLast? = some ']' := h ▸ hℓ
  have h2 : Tile.Construction.Family.ProbeTailOwnStrings.lastChar (m ++ "#side0") = some '0' := by
    rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; rfl
  exact absurd (h1.symm.trans h2) (by decide)

theorem label_ne_side0 (l : Label) (m : String) : labelSpell l ≠ m ++ "#side0" :=
  closed_ne_side0 (probe_closed l) m

theorem spell_ne_side0 (g : Tile.Construction.Prefix.ProbeResetLN.Port) (m : String) :
    Tile.Construction.Prefix.ProbeResetLN.spell g ≠ m ++ "#side0" :=
  closed_ne_side0 (reset_closed g) m

/-- A frame-zero station tile is the repaired spelling of a typed station role. -/
theorem station_typed {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily at hy
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map] at hy
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨a, ha, rfl⟩

/-- A repaired station face carrying a closed spelling is the plain spelling of the typed face. -/
theorem repair_closed_face (a : PhysicalTile 3 Label) (d : Direction 3) (m : String)
    (hm : ∀ m0, m ≠ m0 ++ "#side0")
    (h : Tile.Construction.FrameZero.Probe.repair (physicalSpell a) d = some m) :
    ∃ l, a d = some l ∧ labelSpell l = m := by
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨m0, -, rfl⟩
  · exact Option.map_eq_some_iff.mp h'
  · exact absurd rfl (hm m0)

/-- **Station pullback at a typed PROBE label.** -/
theorem station_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) {d : Direction 3} {l : Label}
    (hd : y d = some (labelSpell l)) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∧ a d = some l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l', hl', he⟩ := repair_closed_face a d _ (label_ne_side0 l) hd
  have := Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective he
  subst this
  exact ⟨a, ha, rfl, hl'⟩

/-- **Station pullback at a reset port spelling.** -/
theorem station_pull_port {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) {d : Direction 3}
    {g : Tile.Construction.Prefix.ProbeResetLN.Port} (hd : y d =
        some (Tile.Construction.Prefix.ProbeResetLN.spell g)) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∧
      ∃ l, a d = some l ∧ Tile.Construction.Prefix.ProbeResetLN.spell g = labelSpell l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l, hl, he⟩ := repair_closed_face a d _ (spell_ne_side0 g) hd
  exact ⟨a, ha, rfl, l, hl, he.symm⟩

/-- **Reset pullback**: a frame-zero reset tile is a retained typed role, with its typed port. -/
theorem reset_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) {d : Direction 3} {m : String}
    (hd : y d = some m) :
    ∃ r, Tile.Construction.FrameZero.Probe.keepReset r = true ∧ y =
        Tile.Construction.Prefix.ProbeResetLN.faces r ∧
      ∃ g, Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = some g ∧
        Tile.Construction.Prefix.ProbeResetLN.spell g = m := by
  obtain ⟨r, hk, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock y).mp hy
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨r, hk, rfl, g, hg, he⟩

/-! ## 5. The two specializations -/

/-- **Whole-U* receivers of a framed typed PROBE label.** -/
theorem station_recv (j : Fin 4) (l : Label)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (labelSpell l)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j (labelSpell l))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (labelSpell l) ∧
      ProbeAlt y ((turn j).symm D) (labelSpell l) :=
  star_recv j _ (probe_closed l) (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun j' => Tile.Construction.Family.FProbe.probe_absent j' j l)
        (Tile.Construction.Passes.Delay.DepositPrefixForeign.probe_label_head l)
    y0 hy0 dy hy0l D x hx hxD

/-- **Whole-U* receivers of a framed PROBE reset port.** -/
theorem reset_recv (j : Fin 4) (g : Tile.Construction.Prefix.ProbeResetLN.Port)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (Tile.Construction.Prefix.ProbeResetLN.spell g) ∧
      ProbeAlt y ((turn j).symm D) (Tile.Construction.Prefix.ProbeResetLN.spell g) :=
  star_recv j _ (reset_closed g) (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn g)
    (fun j' => Tile.Construction.Family.FProbe.reset_absent j' j g)
        (Tile.Construction.Passes.Delay.DepositPrefixForeign.probe_reset_port_head g)
    y0 hy0 dy hy0l D x hx hxD

end Tile.Construction.Probe.Receivers

#print axioms Tile.Construction.Probe.Receivers.stile_mem_star
#print axioms Tile.Construction.Probe.Receivers.rtile_mem_star
#print axioms Tile.Construction.Probe.Receivers.stile_face
#print axioms Tile.Construction.Probe.Receivers.stile_none
#print axioms Tile.Construction.Probe.Receivers.rtile_face
#print axioms Tile.Construction.Probe.Receivers.U5_recv
#print axioms Tile.Construction.Probe.Receivers.star_recv
#print axioms Tile.Construction.Probe.Receivers.station_pull
#print axioms Tile.Construction.Probe.Receivers.station_pull_port
#print axioms Tile.Construction.Probe.Receivers.reset_pull
#print axioms Tile.Construction.Probe.Receivers.station_recv
#print axioms Tile.Construction.Probe.Receivers.reset_recv
