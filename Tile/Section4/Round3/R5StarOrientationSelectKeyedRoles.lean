/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre
import Tile.Section4.Round3.R5OutBtermLiftJ
import Tile.Section4.Round3.R5StarOrientationSelectHeader
import Tile.Section4.Round3.R5StarOrientationSelectSeed
import Tile.Section4.U4.P5SeamBFFree

/-!
# Native input and actual base laws for every installed keyed return role

The Role-to-Port inverse uses actual source constructors, including both
forks. Every native input is a non-launch BF port. The resulting membership,
nonblankness and initialized-alias occupancy need no receiver-closure law.
No table or stock is evaluated, and no resource option is introduced.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural
open R5StarOrientationSelectKeyedFibre
open R5OutBtermLiftJ (RT recvR inDir tileOf recv_face)
open R5SelExhaustion (σk σk_symm DigitBF bfStem)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  R5StarConstruction.simulator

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
  FrozenFrames.label (CBPElbow.cbpFrameIndex k)
    (spell k idx.parity idx.key (inputPort idx.role))

theorem input_face (k : Fin 4) (idx : Index) :
    renderKeyed k idx (pred k idx) = some (inputLabel k idx) := by
  rw [renderKeyed, pred, FrozenFrames.tile_apply, σk_symm]
  change ((sourceFaces idx.role (inDir (inputPort idx.role))).map
    (spell k idx.parity idx.key)).map
    (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) = some (inputLabel k idx)
  rw [source_input] <;> rfl

/-- Direct constructor spelling, without H0 or a station-label certificate. -/
theorem nonlaunch_digitBF (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) : DigitBF k (spell k parity key p) := by
  refine ⟨":" ++ stem parity p ++ "#" ++ keyName key, ?_⟩
  cases p
  case launch => exact False.elim (hp rfl)
  all_goals
    simp only [spell, bfStem, R5SeedRootedNative.str_toString,
      String.append_assoc] <;> rfl

theorem input_digitBF (k : Fin 4) (idx : Index) :
    DigitBF k (inputLabel k idx) := by
  change DigitBF k (spell k idx.parity idx.key (inputPort idx.role) ++
    FrozenFrames.suffix (CBPElbow.cbpFrameIndex k))
  exact (nonlaunch_digitBF k idx.parity idx.key _ (inputPort_ne_launch idx.role)).append _

/-- Every constructor is actually installed in the original R5 inventory. -/
theorem member_U0 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ R5Inventory.r5Inventory.stock :=
  Inventory.mem_stock.mpr ⟨.cbp k, keyed_owning k idx⟩

/-- Uniformly includes the two three-face forks: no P5-deleted tile can
carry this actual BF input. The old namespace theorem is reused unchanged. -/
theorem not_delete6 (k : Fin 4) (idx : Index) :
    ¬ P5ForkReplacementDesign.Delete6 (renderKeyed k idx) := by
  intro hd
  obtain ⟨j, parity, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  have hf := input_face k idx
  rw [he] at hf
  have hb : P5SeamRepair.bfChars <+: (inputLabel k idx).toList := by
    have hstem : bfStem.toList = P5SeamRepair.bfChars := rfl
    rw [← hstem]
    exact (input_digitBF k idx).BFNs
  exact P5SeamRepair.oldFork_face_not_BF j parity _ _ hf hb

theorem member_U5 (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 k idx, not_delete6 k idx⟩)

theorem not_E (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∉ DelayDepositRepairStock.E :=
  R5StarOrientationSelectHeader.cbp_not_E k _ (keyed_owning k idx)

theorem member_star (k : Fin 4) (idx : Index) :
    renderKeyed k idx ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.old_mem_star _ (member_U5 k idx) (not_E k idx)

theorem nonblank (k : Fin 4) (idx : Index) :
    R5StarOutgoingSource.PaperStatic.nonblank (renderKeyed k idx) = true :=
  R5StarOrientationProjection.nonblank_of_face _ _ _ (input_face k idx)

noncomputable def physicalRole (k : Fin 4) (idx : Index) :
    R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨renderKeyed k idx, (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨member_star k idx, nonblank k idx⟩⟩

/-- Every actual initialized physical alias has an occupied native input,
including upward inputs and the singleton centre. -/
theorem seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (k : Fin 4) (idx : Index)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (renderKeyed k idx)) :
    ∃ neighbour, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position (pred k idx)) = some neighbour :=
  R5StarOrientationSeed.occupied_of_input code hcode hseed position _ _ _
    hvalue (input_face k idx)
    (fun hexposed => R5StarOrientationSelectSeed.digitBF_not_port
      (input_digitBF k idx) hexposed.2)

end Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles.recv_inputPort
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles.input_face
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles.member_star
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedRoles.seed_occupied
