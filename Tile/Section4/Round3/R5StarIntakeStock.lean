/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIntakeBands
import Tile.Section4.Round3.R5StarQ6StationContact
import Tile.Section4.Round3.R5StarProbeRetForeign
import Tile.Section4.Round3.R5StarSeed
import Tile.Section4.U4.DelayDepositOldBoundary
import Tile.Section4.U4.SeamRepairTransport
import Tile.Section4.Round3.R5IntakeTailLaws

/-! # M4 §2.2: every intake tile is an installed U* tile (`IntakeStock`)

`docs/r5-m4-proof.md` §2.2 line 111 (CP3 §§3–7). Every tile of the intake
script `I(c)` of a receiver context is a tile of the actual repaired stock
U* = `DelayDepositRepairStock.starInventory.stock`, family by family:

* Q6: the framed spelled odd station roles (`R5StarQ6StationContact.frame_mem_star`);
* CHAIN, PROBE stations and reset: `P5TDrivers.renderS s u` with `u` a
  structural source tile of a non-F family of the pre-repair inventory. The
  generic step (`seam_mem_star`) is: `seamRepairAll T` lies in the seam
  inventory (image of `seamRepairAll`), and it is not a deleted DELAY tile:
  either `T` is no old fork and is fixed (then `T` is in a foreign family), or
  `T` is an old fork and becomes a seam fork, whose faces carry no DELAY
  excursion query (`DelayDepositP5Boundary.query_ne_seamFork`);
* APEX and the claim: RACE55 roles of frame 2.

A pass places only template tiles (`R5StarProbeRetForeign.passSchedule_tiles`).
No stock, catalogue or state enumeration. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarIntakeStock
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseHeadNoClaim
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
noncomputable section

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

theorem seam_eq : P5SeamRepair.r5InventorySeam =
    P5SeamRepair.mapInventory P5SeamRepair.seamRepairAll R5Inventory.r5Inventory := by
  unfold P5SeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. The seam step -/

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : R5Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (R5Inventory.r5Inventory.family f).stock) :
    P5SeamRepair.seamRepairAll T ∈ P5SeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,P5SeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : R5Inventory.Fam} (hf : DelayDepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (R5Inventory.r5Inventory.family f).stock) :
    P5SeamRepair.seamRepairAll T ∉ DelayDepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T = P5ForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [P5SeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := DelayDepositSignature.E_has_dlyx _ hE
    exact DelayDepositP5Boundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact R5StarSeed.foreign_not_E _ (DelayDepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : R5Inventory.Fam} (hf : DelayDepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (R5Inventory.r5Inventory.family f).stock) :
    P5SeamRepair.seamRepairAll T ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (seam_mem_U5 hT) (seam_not_E hf hT)

/-! ## 2. Q6 -/

theorem q6_mem_star (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (i : Fin (c.q6Moves column).length) :
    ((c.q6Moves column).get i).2 ∈ DelayDepositRepairStock.starInventory.stock := by
  have hm : (c.q6Moves column).get i ∈ c.q6Moves column := List.get_mem _ _
  generalize (c.q6Moves column).get i = m at hm ⊢
  unfold ReceiverContext.q6Moves at hm
  simp only [q6SourcePiece, if_true, List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨qt,hqt,rfl⟩ := hm
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hqt
  exact R5StarQ6StationContact.frame_mem_star _ _ _ k hk

/-! ## 3. RACE55 serial roles of frame 2 (APEX, claim)

A serial RACE55 role has at most two ports, an old fork three, so the role is
no old fork and the seam repair fixes it. -/

theorem serial_cover (di do_ : Direction 3) (li lo : Race55Source.BaseLabel) :
    DelayDepositRepairStock.PortCover (Race55Source.serial di do_ li lo) := by
  refine ⟨di,do_,fun e he => ?_⟩
  unfold Race55Source.serial at he
  by_cases h1 : e = di
  · exact Or.inl h1
  · by_cases h2 : e = do_
    · exact Or.inr h2
    · simp [h1,h2] at he

theorem native_cover (r : Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    DelayDepositRepairStock.PortCover (Race55Source.nativeTile r) := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact serial_cover _ _ _ _
  | claim => exact serial_cover _ _ _ _
  | start k => exact serial_cover _ _ _ _
  | ain0 => exact serial_cover _ _ _ _

theorem race_face (s : Fin 4) (r : Race55Source.Role) (d : Direction 3) :
    Race55Source.stringFamily.gen (s,r) d =
      (Race55Source.nativeTile r ((Race55Source.rot s).symm d)).map
        (fun g => Race55Source.spell (s,g)) := by
  simp [Race55Source.stringFamily, Family.lift, Family.map, GlueLift.liftTile_apply,
    Race55Source.typedFamily, Race55Source.typedTile, Option.map_map, Function.comp_def]

theorem race_cover (s : Fin 4) (r : Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    DelayDepositRepairStock.PortCover
      (FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s,r))) := by
  obtain ⟨a,b,h⟩ := native_cover r hr
  refine ⟨FrameAction.dirPerm (QT.rhoPow (2 : Fin 4).val) (Race55Source.rot s a),
    FrameAction.dirPerm (QT.rhoPow (2 : Fin 4).val) (Race55Source.rot s b),fun e he => ?_⟩
  rw [FrozenFrames.tile_apply,race_face] at he
  have he' : Race55Source.nativeTile r ((Race55Source.rot s).symm
      ((FrameAction.dirPerm (QT.rhoPow (2 : Fin 4).val)).symm e)) ≠ none := by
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

theorem race_mem (s : Fin 4) (r : Race55Source.Role) :
    FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s,r)) ∈
      (R5Inventory.r5Inventory.family (.race55 2)).stock := by
  have hs := Family.gen_mem_stock Race55Source.stringFamily (s,r)
  have hf := FrozenFrames.mem_stock_image (j := (2 : Fin 4)) hs
  change _ ∈ (if (2 : Fin 4).val = 0 then Race55Source.stringFamily
    else FrozenFrames.family 2 Race55Source.stringFamily).stock
  simpa using hf

/-- **A serial RACE55 role of frame 2 is a U* tile.** -/
theorem race_mem_star (s : Fin 4) (r : Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s,r)) ∈
      DelayDepositRepairStock.starInventory.stock := by
  have hfix : P5SeamRepair.seamRepairAll (FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s,r))) =
      FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s,r)) :=
    SeamRepairTransport.seamRepairAll_fixed_of_ne _ fun k p he =>
      DelayDepositRepairStock.not_cover_of_three _ (DelayDepositRepairStock.oldFork_three k p)
        (he ▸ race_cover s r hr)
  rw [← hfix]
  exact seam_mem_star (f := .race55 2) trivial (race_mem s r)

theorem apex_mem_star (c : ReceiverContext code) (k : Fin 55) :
    (c.apexMove hcode hseed k).2 ∈ DelayDepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

theorem claim_mem_star (c : ReceiverContext code) :
    c.claimTile ∈ DelayDepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

/-! ## 4. The P5 rendering: CHAIN, PROBE stations, reset -/

/-- A structural Z10B source tile, rendered in the lane frame of side `s`, is a U* tile. -/
theorem renderS_mem_star (s : Fin 4) {u : PhysicalTile 3 String}
    (hu : u ∈ Z10BStructural.base.stock) :
    P5TDrivers.renderS s u ∈ DelayDepositRepairStock.starInventory.stock := by
  unfold P5TDrivers.renderS
  refine seam_mem_star (f := .z10b (s+2)) trivial ?_
  change _ ∈ (FrozenFrames.family (s+2) Z10BStructural.base).stock
  exact FrozenFrames.mem_stock_image hu

theorem core_mem_base {u : PhysicalTile 3 String} (hu : u ∈ Z10BStructuralCore.coreFamily.stock) :
    u ∈ Z10BStructural.base.stock :=
  (Z10BStructural.mem_base_stock u).mpr (Or.inr (Or.inr hu))

/-- A repaired spelled PROBE station role is a Z10B source tile. -/
theorem station_mem_base {p : Bool} {q : Q6StructuralProbeState.State} {b : Bool}
    {m : PhysicalMove 3 Q6StructuralProbeReader.Label}
    (hm : m ∈ Q6StructuralProbeStation.stationPiece p q b) :
    Z10BStructuralProbe.repair (Q6StructuralProbeReader.physicalSpell m.2) ∈
      Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Z10BStructuralCore.mem_core_stock _).mpr
  right; right; right; right; left
  unfold Z10BStructuralProbe.stationFamily
  rw [Family.stock_map]
  apply Finset.mem_image_of_mem
  exact (Q6StructuralProbeFamily.mem_stringFamily_stock_iff _).mpr ⟨p,q,b,m.1,m.2,hm,rfl⟩

/-- A retained reset role is a Z10B source tile. -/
theorem reset_mem_base (r : Q6StructuralProbeResetLN.Role)
    (hr : Z10BStructuralProbe.keepReset r = true) :
    Q6StructuralProbeResetLN.faces r ∈ Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Z10BStructuralCore.mem_core_stock _).mpr
  right; right; right; right; right
  exact (Z10BStructuralProbe.mem_reset_stock _).mpr ⟨r,hr,rfl⟩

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
    ∀ (xs : List (Q6serGen.CKind × ℤ)), ∀ m ∈ P5TDrivers.routeS s xs,
      m.2 ∈ DelayDepositRepairStock.starInventory.stock
  | [], m, h => by simp [P5TDrivers.routeS] at h
  | x :: xs, m, h => by
    rw [P5TDrivers.routeS,List.mem_append] at h
    rcases h with h | h
    · unfold P5TDrivers.pmS at h
      obtain ⟨c,r,-,rfl⟩ := mem_zipWith' _ _ _ _ h
      exact renderS_mem_star s (G1P5ChainStock.role_mem_base r)
    · exact routeS_mem_star s xs m h

theorem chain_mem_star (c : ReceiverContext code) (i : Fin c.chainMoves.length) :
    (c.chainMoves.get i).2 ∈ DelayDepositRepairStock.starInventory.stock := by
  have hm : c.chainMoves.get i ∈ c.chainMoves := List.get_mem _ _
  generalize c.chainMoves.get i = m at hm ⊢
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨m0,hm0,rfl⟩ := List.mem_map.mp hm
  exact routeS_mem_star _ _ m0 hm0

theorem probe_mem_star (c : ReceiverContext code) (row : Fin (c.height+1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ((c.probeMoves hcode hseed row).get i).2 ∈ DelayDepositRepairStock.starInventory.stock := by
  have hm : (c.probeMoves hcode hseed row).get i ∈ c.probeMoves hcode hseed row := List.get_mem _ _
  generalize (c.probeMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  refine R5StarProbeRetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
    (· ∈ DelayDepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
  intro q b x hx
  unfold P5TDrivers.rowDriverS PassDriver.Driver.offset at hx
  simp only [List.mem_map] at hx
  obtain ⟨x0,hx0,rfl⟩ := hx
  unfold P5TDrivers.probeDriverS at hx0
  simp only [List.mem_map] at hx0
  obtain ⟨m1,hm1,rfl⟩ := hx0
  exact renderS_mem_star _ (station_mem_base hm1)

theorem reset_mem_star (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ((c.resetMoves hcode hseed row).get i).2 ∈ DelayDepositRepairStock.starInventory.stock := by
  have hm : (c.resetMoves hcode hseed row).get i ∈ c.resetMoves hcode hseed row := List.get_mem _ _
  generalize (c.resetMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.resetMoves P5TDrivers.resetScheduleAtS
    P5TDrivers.resetScheduleS at hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl,hpl,rfl⟩ := hm
  rw [List.mem_append,List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold P5TDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i,_,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
  · refine R5StarProbeRetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
      (· ∈ DelayDepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
    intro q b x hx
    unfold P5TDrivers.resetDriverS PassDriver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0,hx0,rfl⟩ := hx
    unfold P5TDrivers.returnDriverS P5TDrivers.colS at hx0
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx0
    apply renderS_mem_star
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl
    · exact reset_mem_base _ rfl
  · unfold P5TDrivers.headMovesS at hpl
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨i,_,rfl⟩ := hpl
    exact renderS_mem_star _ (reset_mem_base _ rfl)

/-! ## 5. `IntakeStock` -/

/-- Every intake role's tile is a U* tile. -/
theorem role_mem_star (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : IsIntake r) : r.move.2 ∈ DelayDepositRepairStock.starInventory.stock := by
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
  exact role_mem_star c r (R5StarIntakeBands.isIntake_of_mem c r hr)

end

#print axioms Tile.Section4.Round3.R5StarIntakeStock.seam_mem_star
#print axioms Tile.Section4.Round3.R5StarIntakeStock.race_mem_star
#print axioms Tile.Section4.Round3.R5StarIntakeStock.renderS_mem_star
#print axioms Tile.Section4.Round3.R5StarIntakeStock.role_mem_star
#print axioms Tile.Section4.Round3.R5StarIntakeStock.intakeStock

end Tile.Section4.Round3.R5StarIntakeStock
