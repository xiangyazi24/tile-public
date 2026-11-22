/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Family.ExemptWorld
import Tile.Construction.Prefix.NativeSpell
import Tile.Construction.Native.IntakeSeparation

/-!
# Native apex geometry: the exact remaining P5-write obligation

No installed-family or schedule table is enumerated here.

The already checked source geometry gives Q6 writes y <= 26. The actual native
apex has y >= 17 * heightR5 n + 19, and heightR5 n >= 16. Thus Q6 cannot consume
any apex vacancy, for every payload in the existing Arg domain. The existing
repaired p5N_last theorem supplies the fork-hit field. Geometry is consequently
equivalent to its P5-write-avoidance field alone. This does not prove that last
field, the edge census, ApexGoal, Conditions, or crop discipline unconditionally.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Cell)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Native.IntakeSeparation (apexLocal)
open Tile.Construction.Intake.TailConcrete (apexOff apexCell)
open Tile.Construction.Family.FamNativeIntake (laneF)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Model.ServiceInstallLayout (incoming)
open Tile.Construction.Prefix.ReaderRetFrame (qFrame)
open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Closed symbolic bound on the apex route's y offset. No finite scan. -/
theorem apexOff_y_lower (k : Fin 55) : (-37 : ℤ) ≤ apexOff k 1 := by
  unfold apexOff
  split_ifs with hk
  · simp
  · simp
    omega

/-- Native apex cells lie above the whole Q6 write box, in the source lane frame. -/
theorem apexLocal_y_lower (C M m : ℕ) (k : Fin 55) :
    17 * (m : ℤ) + 19 ≤ apexLocal C M m k 1 := by
  have h := apexOff_y_lower k
  change 17 * (m : ℤ) + 19 ≤
    17 + (apexOff k 1 + (17 * (m : ℤ) + 39))
  omega

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega


#print axioms apexOff_y_lower
#print axioms apexLocal_y_lower
#print axioms native_height_lower
end Tile.Construction.Native.ApexGeometryReduction

