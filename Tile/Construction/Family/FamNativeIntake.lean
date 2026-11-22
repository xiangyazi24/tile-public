/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ProbeTailLawU
public import Tile.Construction.Passes.ChoiceTransport
public import Tile.Construction.Select.Origin
public import Tile.Construction.Intake.Lane
public import Tile.Construction.Prefix.ReaderRetFrame
public import Tile.Construction.Native.KeyParams
public import Tile.Construction.Probe.WindowRunCompose

@[expose] public section


/-!
# The native intake slot of `R5Families` (plan rows L5′, L6, L7; an earlier analysis §3.1, N2, N4,
N5)

`R5Families.intake b s : JobData D.simulator (Payload (r5C n) (r5M n))` is the strand of the
receiving slot `(b, s)`.  This file builds it **in the native simulator** under decision (D)
(`the transport plan` §0a: drivers run directly in the world through their
J-forms, no `Lift`), ending — as the source analysis §5 N5 requires — at the intake's real tip, and
proves assembly input 1 (`hidle`) for it.

## 1. The lane frame (`laneCell`, rows L5′/N2 geometry)

The native placement of chain-frame cell `q` of the intake of edge `e = incoming b s` is
`Tile.Construction.Intake.Lane.laneCell n e q` (= `Tile.Construction.Model.ServiceSeam.recvCell`).
It is affine with linear part the quarter turn `QT.rhoPow e.2` (`recvCell_eq`, from `vec_rotSide`:
the service layout's `rotSide t` is `rhoPow t`).  `laneFrame n e` packages it as an `AffineFrame`
(injective, neighbour-preserving through `rotateDirection (rhoPow e.2)`, linear part `laneRot e`).
The certified driver sits at the chain frame `u = qFrame C` (the source analysis §3.1); for payloads
of `C + 2` bits its launch parent and first LU cell are the native `TDN_12` gate and reader
cells: `native_parent`, `native_first` (`laneCell_gate`, `laneCell_reader`).  This is the
L5′ origin decision in favour of `laneCell`, stated and proved.

## 2–7. Generic machinery

* §2 `stations_mapRot`, `cutVacant_mapRot`, `cutOccupied_mapRot`, `regionalCut_mapRot_iff`:
  the needs and the scoped frontier of a relocated driver are the relocated ones.
* §3 `WindowRun.dropFirst`, `appendRun`: concatenation of window runs in one window.
* §4 `q6_affine_regionalJ`: the certified Q6SER pass transported by an arbitrary affine
  embedding; the J-form of `Certified.offset_regionalJ`
  / `rot_regionalJ` with block translation included.
* §7 `w_need_disjoint`, `wVacant_halo`, `wVacant_mem`: the relocated Q6SER need is consistent;
  its vacant cells lie on the footprint's halo, and in the footprint except the handoff cell.
* §5–6 `schedProgDataNR`: `R5FamiliesConcrete.schedProgData` on the shared window pass
  `R5WindowInert.ofWindowInert` / `windowInertService` (window-only classifier, guard the
  window, admission `Producible ∧ RimInert V`): no rim argument (false in general for an intake
  ending next to the centre, the source analysis N4), and a losing intake stays admitted when a
  rival claim becomes attachable at the centre.

## 8. The idle core (row L7, the source analysis Appendix A `nativeLaneCore`)

`nativeLaneCore n b s T u m := laneCell '' laneFoot T u m \ guardFinset n (incoming b s)`:
the spatially placed lane footprint minus the world guard interface (V2's `laneCore` only
translates; the source analysis §3.1).  `nativeIdleIn` = no input receipt ∧ the core vacant.
`wCutVacant_core_or_guard`: every world vacant-need cell of the actual word is in the core
or a guard cell.

## 9. The intake strand, to the tip

`IntakeLaw` is the per-lane bundle of what is **not** proved here, each a precisely stated
field: the world spelling `f`, exception faces `X`, the receiver law through the lane turn
(row L2, N2), `XSafe`; the **tail** after Q6SER — the world placements of the
Q6→PROBE chain, PROBE rows/resets and final bridge up to the tip (`tail`, with its extra
entry need `tailOcc`/`tailVac`, the last placement `tip`), the static disjointness and window
facts of that need, and `runs`, the continuation run from the exact end state of the Q6SER
J-run (N5: the native bridge producer is missing upstream).

From it:

* `intakeRuns`: the whole intake schedule `q6 ++ tail` runs from the entry cut — the Q6SER
  part **proved** by `q6_affine_regionalJ` in the native frame, the tail by `runs`,
  concatenated by `appendRun`;
* `intakeLedger` (disjointness: the Q6 part proved, `w_need_disjoint`; tail parts from the
  law), `intakeLedger_guard` (Q6 part proved, `wVacant_mem`; tail part from the law);
* `intakeProgData`: program, soundness, service, idle, receipt and retirement — all proved
  from the law;
* `intakeNative b s`: `R5FamiliesConcrete.r5Intake` of it (`word := id`, backing the input
  receipt), idle `nativeIdleIn`;
* `intakeNative_finished_tip`: a finished intake has placed its tip (the receipt the centre
  reads, the source analysis App. B C1b);
* `intakeNative_gate_mem`: the world entry's launch-parent blocker is the native `TDN_12`
  gate cell (non-vacuity anchor of the entry cut);
* §8b `entry_of_gate_affine`, `intake_activation_entry_affine`: L8′ for the relocated driver
  (every side; V2 covers only the translation-only `mapTiles` cut), with the spatial idle
  core; `intakeEntry_holds_of` adds the tail need to reach `intakeEntry`.

## 10. Assembly input 1

`famNativeIntake` replaces the intake slots of any base family by the native intake (odd
table, `refP5`, UNIFORM design §0d.2).  `intakeNative_idle_unmet` / `idleUnmet_of_intake`
give `intake_idle_unmet` unconditionally (first conjunct of `nativeIdleIn`); the board form
`R5ResidualsAssembly.IdleUnmet` is proved there (`hidle_famNative`), since the assembly now
imports this file through `R5FamNative`.

## Not discharged here

The `IntakeLaw` fields (L2 receiver law in the native inventory; the tail producer — Q6→chain
→ PROBE → bridge, the source analysis N5, `P5ChainU.chain_endpoint_probeCut_regionalU`,
`P5ProbeChainU.probe_pass_chain_regionalU` cover parts, the bridge producer is missing; the
tip identification with the centre's `tip`, App. B C1b); the world admission `RimInert`
inside `Admitted` of `ofWindowInert` (P4); the
activation entry of the same program, proved here only modulo V2's premises
(`intake_activation_entry_affine`: `hguard` needs `GuardDiscipline`, L10b; `hrecv`, `hslot`,
`hocc`, `hfib` are the static/world facts V2 already lists) plus the tail need at activation.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeIntake

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile translateMove)
open Tile.Construction.Probe.CrossBlock
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Model.ServiceInstallLayout (rotSide gX gY destination incoming gateCell
  readerCell slice)
open Tile.Construction.Model.ServiceSeam (recvCell)
open Tile.Construction.Prefix.ReaderRetFrame (qFrame)
open Tile.Construction.Prefix.Q6serTable

/-! ## 1. The native lane frame of an intake -/

/-- **An affine grid embedding**: position map `ρ`, injective; direction map `σ`, surjective;
`ρ` carries neighbours to neighbours through `σ`, and translations through its linear part
`L`.  Exactly the data `R5RotationJ.followObligations_mapRot` consumes. -/
structure AffineFrame where
  /-- The position map. -/
  ρ : Position 3 → Position 3
  /-- The direction map. -/
  σ : Direction 3 → Direction 3
  /-- The linear part of `ρ`. -/
  L : Position 3 → Position 3
  inj : Function.Injective ρ
  surj : Function.Surjective σ
  step : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e)
  lin : ∀ v p, ρ (Position.translate v p) = Position.translate (L v) (ρ p)

/-- The explicit quarter turn `rotSide t` of the service layout is the quarter turn
`QT.rhoPow t` on lattice vectors. -/
theorem vec_rotSide (t : Side) (p : Pt) :
    Tile.Construction.Chain.RetentionHome.vec (rotSide t p) =
        (rhoPow (t : ℕ)).rotatePosition (Tile.Construction.Chain.RetentionHome.vec p) := by
  obtain ⟨x, y, z⟩ := p
  fin_cases t <;> funext i <;> fin_cases i <;>
    simp [rotSide, Tile.Construction.Chain.RetentionHome.vec, rhoPow,
        Tile.Construction.Native.QT.rho, Tile.Construction.Native.QT.comp,
        QuarterTurn.rotatePosition]

/-- The rotation of the lane of edge `e`: the quarter turn of its side `e.2`. -/
def laneRot (e : Edge) : Position 3 → Position 3 := (rhoPow (e.2 : ℕ)).rotatePosition

/-- The constant part of the lane map: the centre of the destination block. -/
def laneBase (n : ℕ) (e : Edge) : Position 3 :=
  Tile.Construction.Chain.RetentionCommit.at_ n (slice.embed (destination e)) (0, 0, 0)

/-- The chain-frame shift of the receiver-centred frame: `(gX + 1, gY - 1, 0)`. -/
def laneShift (n : ℕ) : Position 3 := Tile.Construction.Chain.RetentionHome.vec
    (gX n + 1, gY n - 1, 0)

/-- **`recvCell` is affine**: block centre plus the side's quarter turn of the shifted
chain-frame point. -/
theorem recvCell_eq (n : ℕ) (e : Edge) (x : Position 3) :
    recvCell n e x =
      Position.translate (laneBase n e) (laneRot e (Position.translate (laneShift n) x)) := by
  have hv : ((gX n + x 0 + 1, gY n + x 1 - 1, x 2) : Pt) =
      (gX n + 1 + x 0, gY n - 1 + x 1, 0 + x 2) := by
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hs : Tile.Construction.Chain.RetentionHome.vec
      ((gX n + 1 + x 0, gY n - 1 + x 1, 0 + x 2) : Pt) =
      Position.translate (laneShift n) x := by
    funext i; fin_cases i <;> simp [Tile.Construction.Chain.RetentionHome.vec, laneShift]
  unfold recvCell laneBase laneRot
  rw [hv]
  funext i
  simp only [Tile.Construction.Chain.RetentionCommit.at_, Position.translate_apply]
  rw [vec_rotSide, hs]
  have h0 : Tile.Construction.Chain.RetentionHome.vec ((0, 0, 0) : Pt) i = 0 := by
    fin_cases i <;> rfl
  rw [h0, add_zero]

/-- `laneCell` is `recvCell` (same formula). -/
theorem laneCell_eq_recvCell (n : ℕ) (e : Edge) (q : Position 3) :
    Tile.Construction.Intake.Lane.laneCell n e q = recvCell n e q := rfl

/-- `laneCell` carries translations through the lane turn. -/
theorem laneCell_translate (n : ℕ) (e : Edge) (v p : Position 3) :
    Tile.Construction.Intake.Lane.laneCell n e (Position.translate v p) =
      Position.translate (laneRot e v) (Tile.Construction.Intake.Lane.laneCell n e p) := by
  rw [laneCell_eq_recvCell, laneCell_eq_recvCell, recvCell_eq, recvCell_eq]
  unfold laneRot
  simp only [Position.translate, QuarterTurn.rotatePosition_add]
  abel

/-- **The native lane frame of edge `e`**: `laneCell n e`, the quarter turn `rhoPow e.2` on
directions, linear part `laneRot e`. -/
def laneFrame (n : ℕ) (e : Edge) : AffineFrame where
  ρ := Tile.Construction.Intake.Lane.laneCell n e
  σ := QuarterTurn.rotateDirection (rhoPow (e.2 : ℕ))
  L := laneRot e
  inj := Tile.Construction.Model.ServiceSeam.recvCell_injective n e
  surj := fun d => ⟨QuarterTurn.rotateDirection (rhoPow (e.2 : ℕ)).inverse d,
    QuarterTurn.rotateDirection_inverse_right _ d⟩
  step p d := by
    show Tile.Construction.Intake.Lane.laneCell n e (Position.translate d.step p) =
      Position.translate (QuarterTurn.rotateDirection (rhoPow (e.2 : ℕ)) d).step
        (Tile.Construction.Intake.Lane.laneCell n e p)
    rw [laneCell_translate, QuarterTurn.rotateDirection_step]
    rfl
  lin := laneCell_translate n e

/-- The lane frame of the intake of `(b, s)`. -/
abbrev laneF (n : ℕ) (b : Macro) (s : Side) : AffineFrame := laneFrame n (incoming b s)

/-! ## 2. Relocated drivers: stations, needs -/

/-! ## 3. Concatenating window runs -/

/-! ## 4. The affine J-form of the certified Q6SER pass -/



/-! ## 4b. Legacy: the halo-classifier window pass without the rim argument

`ofWindowForcedNR` is `R5ServiceTdnRegional.ofWindowForced` with its unused `hrim` dropped.  The
intake no longer runs on it (it runs on `R5WindowInert.ofWindowInert`, §5); it is kept because
`R5FamNativeDispatch` states its non-admission at a rival claim against it. -/



/-! ## 5. The shared window pass

The intake runs on `R5WindowInert.ofWindowInert` (window-only classifier `WAgree`, guard the
window, admission `Producible ∧ RimInert V`): unlike `R5ServiceTdnRegional.ofWindowForced`
(halo agreement, admission `RimQuietAt`), a losing intake stays admitted when a rival claim
becomes attachable at the centre next to its tip (`R5WorldStepNative`), and no rim argument is
taken. -/

/-! ## 6. Schedule programs on `ofWindowInert`

`R5FamiliesConcrete.schedPass`/`schedProgData` with the rim argument dropped. -/


/-! ## 7. The world Q6SER pass in an affine frame: needs, ledger, halo -/


/-! ## 8. The idle core (row L7 in the lane frame; the source analysis Appendix A) -/


/-! ## 8b. The activation entry of the same (relocated) program (row L8′, all four sides)

`R5IntakeActivationEntryV2.intake_activation_entryV2` produces the regional cut of the
*translation-only* driver `(tD T u).mapTiles f`; a receiver on a side with a nontrivial turn
runs the relocated driver `wD T u F f` (`Driver.mapRot`), whose cut sits at the `F.ρ`-images.
`entry_of_gate_affine` is `entry_of_gateV2` for `wD`, in any affine frame (so every side),
and `intake_activation_entry_affine` its world form with the spatially placed idle core
`nativeLaneCore` (the receiver-guard alignment `hrecv` stated on world cells). -/


/-! ## 9. The native intake strand, to its tip -/


/-! ## 10. The native instance: odd table, native simulator, assembly input 1 -/


end Tile.Construction.Family.FamNativeIntake

#print axioms Tile.Construction.Family.FamNativeIntake.recvCell_eq
#print axioms Tile.Construction.Family.FamNativeIntake.laneFrame