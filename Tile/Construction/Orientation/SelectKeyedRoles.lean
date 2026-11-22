/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedFibre
import Tile.Construction.Passes.Out.BtermLiftJ
import Tile.Construction.Orientation.SelectHeader
import Tile.Construction.Orientation.SelectSeed
import Tile.Construction.FrameZero.ApexSeamBFFree

/-!
# Native input and actual base laws for every installed keyed return role

The Role-to-Port inverse uses actual source constructors, including both
forks. Every native input is a non-launch BF port. The resulting membership,
nonblankness and initialized-alias occupancy need no receiver-closure law.
No table or stock is evaluated, and no resource option is introduced.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedRoles

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute
open Tile.Construction.Orientation.SelectKeyedFibre
open Tile.Construction.Passes.Out.BtermLiftJ (RT recvR inDir tileOf recv_face)
open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- The actual incoming port of each source role. The serial cases reuse
exactly the source constructor's initial-or-preceding endpoint. -/
def inputPort : Role → Port
  | .tailRest i => .tailEdge i
  | .tailFork => .tailFork
  | .lower ph i => (incoming (lowerStep ph) (Port.lowerEdge ph)
      (zp, .resetLower ph) i).2
  | .west i => (incoming (fun _ => xm) Port.westEdge
      (xp, .resetWestIn) i).2
  | .middleFork => .resetArrive
  | .head i => (incoming headStep Port.headEdge (zm, .resetUpper) i).2

/-- Every actual Role is the designated source receiver of its input port.
Only the zero/successor distinction is used for an arbitrary path index. -/
theorem recv_inputPort (r : Role) : recvR (inputPort r) = RT.role r := by
  cases r with
  | tailRest i | tailFork | middleFork => rfl
  | lower ph i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 46).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 47 => RT.role (.lower ph j)) hi
  | west i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 29).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 30 => RT.role (.west j)) hi
  | head i =>
      simp only [inputPort, incoming]
      split_ifs with hz
      · have hi : i = 0 := Fin.ext hz
        subst i
        rfl
      · have hi : (⟨i.val - 1, by omega⟩ : Fin 50).succ = i := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact congrArg (fun j : Fin 51 => RT.role (.head j)) hi

/-- The consumer launch is an output interface, never a keyed Role input. -/
theorem inputPort_ne_launch (r : Role) : inputPort r ≠ .launch := by
  intro h
  have hr := recv_inputPort r
  rw [h] at hr
  cases hr

/-- Actual nonblank native source input, uniformly over all six constructors. -/
theorem source_input (r : Role) :
    sourceFaces r (inDir (inputPort r)) = some (inputPort r) := by
  have h := recv_face (inputPort r)
  rw [recv_inputPort] at h
  exact h

/-- Native physical predecessor after the installed frame permutation. -/
def pred (k : Fin 4) (idx : Index) : Direction 3 :=
  σk k (inDir (inputPort idx.role))

def inputLabel (k : Fin 4) (idx : Index) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (spell k idx.parity idx.key (inputPort idx.role))

theorem input_face (k : Fin 4) (idx : Index) :
    renderKeyed k idx (pred k idx) = some (inputLabel k idx) := by
  rw [renderKeyed, pred, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((sourceFaces idx.role (inDir (inputPort idx.role))).map
    (spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) =
        some (inputLabel k idx)
  rw [source_input] <;> rfl

/-- Direct constructor spelling, without H0 or a station-label certificate. -/
theorem nonlaunch_digitBF (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) : DigitBF k (spell k parity key p) := by
  refine ⟨":" ++ stem parity p ++ "#" ++ keyName key, ?_⟩
  cases p
  case launch => exact False.elim (hp rfl)
  all_goals
    simp only [spell, bfStem, Tile.Construction.Seed.RootedNative.str_toString,
      String.append_assoc] <;> rfl

theorem input_digitBF (k : Fin 4) (idx : Index) :
    DigitBF k (inputLabel k idx) := by
  change DigitBF k (spell k idx.parity idx.key (inputPort idx.role) ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k))
  exact (nonlaunch_digitBF k idx.parity idx.key _ (inputPort_ne_launch idx.role)).append _

/-- Every constructor is actually installed in the original R5 inventory. -/
theorem member_U0 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, keyed_owning k idx⟩

/-- Uniformly includes the two three-face forks: no P5-deleted tile can
carry this actual BF input. The old namespace theorem is reused unchanged. -/
theorem not_delete6 (k : Fin 4) (idx : Index) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (renderKeyed k idx) := by
  intro hd
  obtain ⟨j, parity, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have hf := input_face k idx
  rw [he] at hf
  have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+: (inputLabel k idx).toList := by
    have hstem : bfStem.toList = Tile.Construction.FrameZero.ApexSeamRepair.bfChars := rfl
    rw [← hstem]
    exact (input_digitBF k idx).BFNs
  exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j parity _ _ hf hb

theorem member_U5 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 k idx, not_delete6 k idx⟩)

theorem not_E (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E :=
  Tile.Construction.Orientation.SelectHeader.cbp_not_E k _ (keyed_owning k idx)

theorem member_star (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (member_U5 k idx) (not_E k idx)

end Tile.Construction.Orientation.SelectKeyedRoles

#print axioms Tile.Construction.Orientation.SelectKeyedRoles.recv_inputPort
#print axioms Tile.Construction.Orientation.SelectKeyedRoles.input_face
#print axioms Tile.Construction.Orientation.SelectKeyedRoles.member_star
