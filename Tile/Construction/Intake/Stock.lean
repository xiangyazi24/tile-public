/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Bands
import Tile.Construction.Prefix.StationContact
import Tile.Construction.Probe.RetForeign
import Tile.Construction.Seed.Seed
import Tile.Construction.Passes.Delay.DepositOldBoundary
import Tile.Construction.Probe.SeamRepairTransport
import Tile.Construction.Intake.TailLaws

/-! # M4 §2.2: every intake tile is an installed U* tile (`IntakeStock`)

`docs/r5-m4-proof.md` §2.2 line 111 (CP3 §§3–7). Every tile of the intake
script `I(c)` of a receiver context is a tile of the actual repaired stock
U* = `Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock`, family by family:

* Q6: the framed spelled odd station roles
  (`Tile.Construction.Prefix.StationContact.frame_mem_star`);
* CHAIN, PROBE stations and reset: `Tile.Construction.Prefix.ProbeTailDrivers.renderS s u` with `u`
  a structural source tile of a non-F family of the pre-repair inventory. The
  generic step (`seam_mem_star`) is: `seamRepairAll T` lies in the seam
  inventory (image of `seamRepairAll`), and it is not a deleted DELAY tile:
  either `T` is no old fork and is fixed (then `T` is in a foreign family), or
  `T` is an old fork and becomes a seam fork, whose faces carry no DELAY
  excursion query (`Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork`);
* APEX and the claim: RACE55 roles of frame 2.

A pass places only template tiles (`Tile.Construction.Probe.RetForeign.passSchedule_tiles`).
No stock, catalogue or state enumeration. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.Stock
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. The seam step -/

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _
        hE
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact Tile.Construction.Seed.Seed.foreign_not_E _
        (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (seam_mem_U5 hT)
      (seam_not_E hf hT)

/-! ## 2. Q6 -/

theorem q6_mem_star (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (i : Fin (c.q6Moves column).length) :
    ((c.q6Moves column).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.q6Moves column).get i ∈ c.q6Moves column := List.get_mem _ _
  generalize (c.q6Moves column).get i = m at hm ⊢
  unfold ReceiverContext.q6Moves at hm
  simp only [q6SourcePiece, if_true, List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨qt,hqt,rfl⟩ := hm
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hqt
  exact Tile.Construction.Prefix.StationContact.frame_mem_star _ _ _ k hk

/-! ## 3. RACE55 serial roles of frame 2 (APEX, claim)

A serial RACE55 role has at most two ports, an old fork three, so the role is
no old fork and the seam repair fixes it. -/

theorem serial_cover (di do_ : Direction 3) (li lo :
    Tile.Construction.Race.Race55Source.BaseLabel) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.serial di do_ li lo) := by
  refine ⟨di,do_,fun e he => ?_⟩
  unfold Tile.Construction.Race.Race55Source.serial at he
  by_cases h1 : e = di
  · exact Or.inl h1
  · by_cases h2 : e = do_
    · exact Or.inr h2
    · simp [h1,h2] at he

theorem native_cover (r : Tile.Construction.Race.Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.nativeTile r) := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact serial_cover _ _ _ _
  | claim => exact serial_cover _ _ _ _
  | start k => exact serial_cover _ _ _ _
  | ain0 => exact serial_cover _ _ _ _

theorem race_face (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen (s,r) d =
      (Tile.Construction.Race.Race55Source.nativeTile r ((Tile.Construction.Race.Race55Source.rot
          s).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (s,g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

theorem race_cover (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r))) := by
  obtain ⟨a,b,h⟩ := native_cover r hr
  refine ⟨Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)
      (Tile.Construction.Race.Race55Source.rot s a),
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (2 : Fin 4).val) (Tile.Construction.Race.Race55Source.rot s b),fun e he => ?_⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply,race_face] at he
  have he' : Tile.Construction.Race.Race55Source.nativeTile r
      ((Tile.Construction.Race.Race55Source.rot s).symm
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (2 : Fin 4).val)).symm e)) ≠ none := by
    intro hn
    rw [hn] at he
    exact he rfl
  rcases h _ he' with h' | h'
  · left
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'
  · right
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'

theorem race_mem (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 2)).stock := by
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Race.Race55Source.stringFamily (s,r)
  have hf := Tile.Construction.Frames.Frozen.mem_stock_image (j := (2 : Fin 4)) hs
  change _ ∈ (if (2 : Fin 4).val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family 2
            Tile.Construction.Race.Race55Source.stringFamily).stock
  simpa using hf

/-- **A serial RACE55 role of frame 2 is a U* tile.** -/
theorem race_mem_star (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfix : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s,r))) =
      Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r)) :=
    Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ fun k p he =>
      Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
        (he ▸ race_cover s r hr)
  rw [← hfix]
  exact seam_mem_star (f := .race55 2) trivial (race_mem s r)

theorem apex_mem_star (c : ReceiverContext code) (k : Fin 55) :
    (c.apexMove hcode hseed k).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

theorem claim_mem_star (c : ReceiverContext code) :
    c.claimTile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

/-! ## 4. The P5 rendering: CHAIN, PROBE stations, reset -/

/-- A structural Z10B source tile, rendered in the lane frame of side `s`, is a U* tile. -/
theorem renderS_mem_star (s : Fin 4) {u : PhysicalTile 3 String}
    (hu : u ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS s u ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
  refine seam_mem_star (f := .z10b (s+2)) trivial ?_
  change _ ∈ (Tile.Construction.Frames.Frozen.family (s+2)
      Tile.Construction.FrameZero.Z10BStructural.base).stock
  exact Tile.Construction.Frames.Frozen.mem_stock_image hu

theorem core_mem_base {u : PhysicalTile 3 String} (hu : u ∈
    Tile.Construction.FrameZero.Core.coreFamily.stock) :
    u ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock :=
  (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock u).mpr (Or.inr (Or.inr hu))

/-- A repaired spelled PROBE station role is a Z10B source tile. -/
theorem station_mem_base {p : Bool} {q : Tile.Construction.Prefix.ProbeState.State} {b : Bool}
    {m : PhysicalMove 3 Tile.Construction.Prefix.ProbeReader.Label}
    (hm : m ∈ Tile.Construction.Prefix.ProbeStation.stationPiece p q b) :
    Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeReader.physicalSpell
        m.2) ∈
      Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  right; right; right; right; left
  unfold Tile.Construction.FrameZero.Probe.stationFamily
  rw [Tile.Construction.Family.Family.stock_map]
  apply Finset.mem_image_of_mem
  exact (Tile.Construction.Prefix.ProbeFamily.mem_stringFamily_stock_iff _).mpr
      ⟨p,q,b,m.1,m.2,hm,rfl⟩

/-- A retained reset role is a Z10B source tile. -/
theorem reset_mem_base (r : Tile.Construction.Prefix.ProbeResetLN.Role)
    (hr : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    Tile.Construction.Prefix.ProbeResetLN.faces r ∈
        Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  right; right; right; right; right
  exact (Tile.Construction.FrameZero.Probe.mem_reset_stock _).mpr ⟨r,hr,rfl⟩

theorem mem_zipWith' {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' →
      ∃ a b, b ∈ l' ∧ x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a,b,List.mem_cons_self,rfl⟩
    · obtain ⟨a',b',hb,rfl⟩ := mem_zipWith' f l l' x h
      exact ⟨a',b',List.mem_cons_of_mem _ hb,rfl⟩

theorem routeS_mem_star (s : Fin 4) :
    ∀ (xs : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ)), ∀ m ∈
        Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
  | [], m, h => by simp [Tile.Construction.Prefix.ProbeTailDrivers.routeS] at h
  | x :: xs, m, h => by
    rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS,List.mem_append] at h
    rcases h with h | h
    · unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS at h
      obtain ⟨c,r,-,rfl⟩ := mem_zipWith' _ _ _ _ h
      exact renderS_mem_star s (Tile.Construction.Passes.Lift.ChainStock.role_mem_base r)
    · exact routeS_mem_star s xs m h

theorem chain_mem_star (c : ReceiverContext code) (i : Fin c.chainMoves.length) :
    (c.chainMoves.get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : c.chainMoves.get i ∈ c.chainMoves := List.get_mem _ _
  generalize c.chainMoves.get i = m at hm ⊢
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨m0,hm0,rfl⟩ := List.mem_map.mp hm
  exact routeS_mem_star _ _ m0 hm0

theorem probe_mem_star (c : ReceiverContext code) (row : Fin (c.height+1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ((c.probeMoves hcode hseed row).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.probeMoves hcode hseed row).get i ∈ c.probeMoves hcode hseed row := List.get_mem _ _
  generalize (c.probeMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  refine Tile.Construction.Probe.RetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
    (· ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
  intro q b x hx
  unfold Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
      Tile.Construction.Passes.Driver.Driver.offset at hx
  simp only [List.mem_map] at hx
  obtain ⟨x0,hx0,rfl⟩ := hx
  unfold Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS at hx0
  simp only [List.mem_map] at hx0
  obtain ⟨m1,hm1,rfl⟩ := hx0
  exact renderS_mem_star _ (station_mem_base hm1)

theorem reset_mem_star (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ((c.resetMoves hcode hseed row).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.resetMoves hcode hseed row).get i ∈ c.resetMoves hcode hseed row := List.get_mem _ _
  generalize (c.resetMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
    Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS at hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl,hpl,rfl⟩ := hm
  rw [List.mem_append,List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i,_,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
  · refine Tile.Construction.Probe.RetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
      (· ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
    intro q b x hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
        Tile.Construction.Passes.Driver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0,hx0,rfl⟩ := hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
        Tile.Construction.Prefix.ProbeTailDrivers.colS at hx0
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx0
    apply renderS_mem_star
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl
    · exact reset_mem_base _ rfl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.headMovesS at hpl
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨i,_,rfl⟩ := hpl
    exact renderS_mem_star _ (reset_mem_base _ rfl)

/-! ## 5. `IntakeStock` -/

/-- Every intake role's tile is a U* tile. -/
theorem role_mem_star (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : IsIntake r) : r.move.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  cases r with
  | q6 column i => exact q6_mem_star c column i
  | chain i => exact chain_mem_star c i
  | probe row i => exact probe_mem_star c row i
  | reset row i => exact reset_mem_star c row i
  | apex k => exact apex_mem_star c k
  | claim => exact claim_mem_star c
  | ret i => exact hr.elim
  | cd i => exact hr.elim

/-- **`IntakeStock`** (`docs/r5-m4-proof.md` §2.2 line 111), with no premise:
every tile of `I(c)` is an installed U* tile. -/
theorem intakeStock : IntakeStock code hcode hseed := by
  intro _ _ _ _ _ _ _ c _ _ _ _ _ a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  exact role_mem_star c r (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr)

end

#print axioms Tile.Construction.Intake.Stock.seam_mem_star
#print axioms Tile.Construction.Intake.Stock.race_mem_star
#print axioms Tile.Construction.Intake.Stock.renderS_mem_star
#print axioms Tile.Construction.Intake.Stock.role_mem_star
#print axioms Tile.Construction.Intake.Stock.intakeStock

end Tile.Construction.Intake.Stock
