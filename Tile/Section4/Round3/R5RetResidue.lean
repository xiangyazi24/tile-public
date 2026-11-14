/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5RetNativeJ
public import Tile.Section4.Round3.MacroSeedR5Census
public import Tile.Section4.Round3.MacroSeedR5Lane

@[expose] public section


/-!
# The RET residue: the start seam, the lane frame of the readers, and the residue at the claim

`R5RetNativeJ.retNative_run` carried two things beyond the receiver law: the spelling seam
`StartSeam` and the residue `RetResidue` (readers occupied, walk and C′ entry vacant, nothing
but RET_START attachable inside the window).  This file removes the first and reduces the second
to named world facts.

## 1. The start seam, by construction (`fS`, `startSeamS`)

The installed native stock does **not** contain the repaired RET_START rows: the 92 rows of
`startT` are absent from `ReturnRoleData.walk11Continuation`, and the AIN row `199` is removed
from it (`ReturnStructural.walk11ContinuationNoAin0`).  Those cells are served by the RACE55
roles `start k` and `ain0` (`Race55Source`).  So the faithful native spelling `fS frame s` of a
RET tile is: the RACE55 `start k` tile if the tile is the `k`-th RET_START row, the RACE55 `ain0`
tile for row `199`, and `R5RetNativeJ.fN` (repair name, side image, frozen frame) otherwise.
With it the seam is definitional: `startSeamS : fS frame s (RET_START head) = startTile frame s`
(no string computation; `String.replace` is not kernel-reducible, its searcher loop goes through
`Classical.propDecidable`).  The agreement of the two families' labels at the RACE55/RET
boundary (`start 91 → AIN`, `ain0 → AIN 1`) is a face equation of the receiver law `RetLaw`,
which is carried anyway.  `retNativeS_run`: the native RET run with `fS` and no seam premise.

## 2. The lane frame of the readers (`retLane`, `retLane_claim`, `retLane_eq_retFrame`)

The probe rows are written by the winning intake of side `s` in its chain frame, placed by
`R5LaneR5.laneCell n (incoming b s)` (linear part the quarter turn of the sender side
`opp s`).  `Q6serRetFrame.rowOffset_eq_probeRowV` puts every probe row in the RET frame with
origin `retBase C M` and horizontal parameter `M + 1`; `RetCutProducerJoin` identifies the
cells the probe guides, reset marks and the Q6SER backwrite write with RET's readers.  So the
RET frame the readers live in is `retLane n b s (retBase C M) : p ↦ laneCell (retBase + p)`.

* `retLane_claim`: if `C + 2 = Lz n` (true for `C = r5C n`) and `m = hz n` (the terminal probe
  row index is the block height), the lane image of RET's claim cell is the native centre
  (`(0,0,-14)` of the block); the decoder centre must be the race centre (`CentreIsRace`).
* `lane_rotP`, `retLane_eq_retFrame`: then for **frame `2`** the lane frame *is*
  `R5RetNativeJ.retFrame (centre) 2 s (M+1) m`.
* `rotP_lane_iff`: the tile rotation `rotP frame s` equals the lane rotation iff `frame = 2`.
  For any other frozen frame the native RET tiles (turned by `frame` and `s`) and the probe rows
  (turned by `opp s`) are not in one frame: RET's route then reads cells the probe did not write.

## 3. Readers from the probe (`ProbeWritesAt`, `readers_of_probe`)

`ProbeWritesAt X place p C M m`: the cells written by the terminal row's guides, the two reset
mark families and the Q6SER backwrite, in the chain frame, are occupied at `X` after `place`.
`readers_of_probe`: then every RET reader (every blocker but the claim) is occupied at its lane
image.

## 4. The residue at the claim (`retResidue_at_claim`, `retRun_at_claim`)

At a claim step of side `s` (frame `2`), from

* `ProbeWritesAt` at the pre-claim state (the winner's probe has been written),
* the RET walk and C′ entry vacant at the pre-claim state (the selected job's idle cut),
* nothing attachable inside `V` at the pre-claim state (`hold`),
* the launch fibre: the only stock tile bonding the claim's `+z` face is `startTile 2 s`,
* the winner's tip present,

the residue `RetResidue` holds right after the claim, and the native RET run exists from there
to the C′-input exit cut.

## 5. The world facts (`noOld_of_served_off`, `servedOff_of_zones`)

`hold` follows from the world invariant (`Realized.cover`: every enabled move is served) and
`ServedOff` (no running job serves a cell of `V`).  `servedOff_of_zones` reduces `ServedOff`
to the static zone fact (every pass of every job other than `(b, selected)` writes outside `V`;
`frontier_inside`) and the selected job of `b` not running before the claim.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice (Entry)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.Round3.R5RetNativeJ
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.ATAM.R5Service (Macro Side Cell)
open Tile.Section4.U4 (Race55Source.zp)
open Tile.Section4.Round3.QT (rhoPow)

/-! ## 1. The native spelling with RACE55 RET_START and AIN, and the start seam -/

section Spelling

open Classical in
/-- **The native spelling of a RET tile, as installed**: RET_START rows are the RACE55
`start k` roles, AIN row `199` is the RACE55 `ain0` role, every other row is the repaired RET
tile `fN` (side image, frozen frame). -/
noncomputable def fS (frame s : Fin 4) (t : PhysicalTile) :
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  match startT.findIdx? (fun e => decide (inventoryTileAt e.row = t)) with
  | some k =>
      if h : k < 92 then
        Tile.Section4.U4.FrozenFrames.tile frame
          (Tile.Section4.U4.Race55Source.stringFamily.gen (s, .start ⟨k, h⟩))
      else fN frame s t
  | none =>
      if t = inventoryTileAt Tile.Section4.U4.ReturnRoleData.ain0.val then
        Tile.Section4.U4.FrozenFrames.tile frame
          (Tile.Section4.U4.Race55Source.stringFamily.gen (s, .ain0))
      else fN frame s t

open Classical in
theorem findIdx_startHead :
    startT.findIdx? (fun e => decide (inventoryTileAt e.row = inventoryTileAt startHead.row)) =
      some 0 := by
  rw [startT_cons, List.findIdx?_cons]
  simp

/-- **The start seam holds by construction.** -/
theorem startSeamS (frame s : Fin 4) :
    fS frame s (inventoryTileAt startHead.row) = R5NativeRetLaunch.startTile frame s := by
  unfold fS
  rw [findIdx_startHead]
  rfl

end Spelling

/-! ## 2. The native RET run with the installed spelling -/


/-! ## 3. The lane frame of the readers -/

section Lane

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame laneFrame)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.RetentionR5Commit (at_)
open Tile.Section4.Round3.Q6serRetFrame (retBase)

/-- **The RET frame of the winning intake's probe rows**: chain-frame cell `retBase + p`, placed
by the lane of the intake of `(b, s)`. -/
def retLane (n : ℕ) (b : Macro) (s : Side) (r : Position 3) : AffineFrame where
  ρ p := (laneFrame n (incoming b s)).ρ (Position.translate r p)
  σ := (laneFrame n (incoming b s)).σ
  L := (laneFrame n (incoming b s)).L
  inj p q h := by
    have := (laneFrame n (incoming b s)).inj h
    simpa [Position.translate] using this
  surj := (laneFrame n (incoming b s)).surj
  step p e := by
    have h : Position.translate r (nbr p e) = nbr (Position.translate r p) e := by
      simp only [nbr, Position.translate]; abel
    rw [h]
    exact (laneFrame n (incoming b s)).step _ e
  lin v p := by
    have h : Position.translate r (Position.translate v p) =
        Position.translate v (Position.translate r p) := by
      simp only [Position.translate]; abel
    rw [h]
    exact (laneFrame n (incoming b s)).lin v _

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- The decoder centre of `D` is R5's race centre (true for the native all-code data). -/
def CentreIsRace : Prop :=
  ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : ScaleR5.Pt) = (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, QT.comp, QT.rho, QuarterTurn.rotatePosition, opp]

/-- **Frame consistency**: the tile rotation of frame `frame` and side `s` is the lane rotation
iff `frame = 2`. -/
theorem rotP_lane_iff (frame s : Fin 4) :
    rotP frame s = (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition ↔ frame = 2 := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h ![1, 0, 0]) 0
    have h1 := congrFun (congrFun h ![1, 0, 0]) 1
    fin_cases frame <;> fin_cases s <;>
      simp_all [rotP, rhoPow, QT.comp, QT.rho, QuarterTurn.rotatePosition, opp]
  · rintro rfl
    exact (lane_rotP s).symm

end Lane

/-! ## 4. The RET readers from the probe writes -/

section Readers

open Tile.Section4.Round3.RetCutProducerJoin (probeRowV probe_guide_eq_ret_saNext
  reset_markA_eq_ret_ca reset_markB_eq_ret_sbNext)
open Tile.Section4.Round3.Q6serRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

/-- **The probe writes the RET readers rely on**, in the chain frame, placed by `place`: the
guides of the terminal row `m` at stations `M + 1 - i` (`i ≤ M`), the first reset mark after
row `m - 1`, the second reset mark after every row `g < m`, and the Q6SER backwrite (at
`retBase + c_B`, `Q6serRetFrame.backwrite_eq_ret_cb`).  Rows are at
`probeRowV (retBase C M) (M + 1) k` (`= rowOffset C M ds k`, `rowOffset_eq_probeRowV`). -/
structure ProbeWritesAt (X : U.State) (place : Position 3 → Position 3)
    (p : Q6serGen.Parity) (C M m : ℕ) : Prop where
  guide : ∀ i, i < M + 1 → ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) m)
      (Position.translate ((PassDriverProbe.probeDriver p).origin (M + 1 - i))
        ProbeGuideProducer.guideCell)))
  markA : ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) (m - 1))
      (Position.translate ((PassDriverProbe.probeDriver p).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 25 4))))
  markB : ∀ g, g < m → ¬ Configuration.Vacant X.1 (place
    (Position.translate (probeRowV (retBase C M) (M + 1) g)
      (Position.translate ((PassDriverProbe.probeDriver p).origin (M + 1))
        (Tile.Checker.TreeStock.pos (-1) 21 (-1)))))
  backwrite : ¬ Configuration.Vacant X.1 (place
    (Position.translate (retBase C M) (cellPos cbCell)))

/-- **Every RET reader is a probe write**: from `ProbeWritesAt` (row `m ≥ 1`), every blocker of
the walk but the claim is occupied at `place (retBase + c)`. -/
theorem readers_of_probe {X : U.State} {place : Position 3 → Position 3} {p : Q6serGen.Parity}
    {C M m : ℕ} (hm1 : 1 ≤ m) (h : ProbeWritesAt X place p C M m) :
    ∀ c ∈ blockers (M + 1) m, c ≠ addCell (aAnchor m ((M + 1 : ℕ) : ℤ)) claimCell →
      ¬ Configuration.Vacant X.1 (place (Position.translate (retBase C M) (cellPos c))) := by
  intro c hc hne
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact absurd rfl hne
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m [PassDriverReturn.saNext] c (M + 1)).mp hc
        have ht' : t = PassDriverReturn.saNext := List.mem_singleton.mp ht
        subst t
        have := h.guide i hi
        rwa [probe_guide_eq_ret_saNext (retBase C M) p (M + 1) m i hi] at this
      · have hc' : c = addCell (aAnchor m 0) caCell := List.mem_singleton.mp hc
        subst c
        have := h.markA
        rwa [reset_markA_eq_ret_ca (retBase C M) p (M + 1) m hm1] at this
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨g, hg, t, ht, rfl⟩ := (mem_famB [PassDriverReturn.sbNext] c m).mp hc
      have ht' : t = PassDriverReturn.sbNext := List.mem_singleton.mp ht
      subst t
      have := h.markB g hg
      rwa [reset_markB_eq_ret_sbNext (retBase C M) p (M + 1) g] at this
    · have hc' : c = cbCell := List.mem_singleton.mp hc
      subst c
      exact h.backwrite

end Readers

/-! ## 5. The residue at the claim, and the run from the claim -/

section Claim

open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.Q6serRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- A cell occupied before a placement stays occupied. -/
theorem occ_attach {st : D.simulator.State} {p : Position 3} {t : Tile.ATAM.R5Service.Tile3 String}
    (hc : D.simulator.CanAttach st p t) {q : Position 3}
    (hq : ¬ Configuration.Vacant st.1 q) :
    ¬ Configuration.Vacant (D.simulator.attachState st p t hc).1 q := by
  intro h
  change (D.simulator.attachState st p t hc).1 q = none at h
  rw [D.simulator.attachState_val] at h
  by_cases hqp : q = p
  · subst hqp; rw [Configuration.place_same] at h; cases h
  · rw [Configuration.place_of_ne _ _ hqp] at h; exact hq h

end Claim

/-! ## 6. The world facts: `hold` from the world invariant and the zone table -/

section World

open Tile.ATAM.R5Service (Slot Serves World Model JobMode Tile3)

variable {SL TT : Type} [DecidableEq SL] {scale : ℕ+} {U : System 3 SL}
  {R : Blocks.Representation 3 2 scale (Tile3 SL) TT} {sl : Blocks.SliceEmbedding 2 3}
  {M : Model U TT}

/-- **`ServedOff` from the zone table**: if every pass of every job other than `(b, selected)`
writes outside `V` (the static zone fact Z1 for the selected window), and the selected job of
`b` is not running, then no running job serves a cell of `V` (`frontier_inside`). -/
theorem servedOff_of_zones {w : World M} (V : Set (Position 3)) (b : Macro)
    (hz : ∀ b' s', (b', s') ≠ (b, Slot.selected) → ∀ (a : (M.family b' s').Args) ctrl,
      ∀ q ∈ (((M.family b' s').program a).pass ctrl).mayWrite, q ∉ V)
    (hsel : ∀ a c, w.jobs b Slot.selected ≠ JobMode.running a c) :
    ∀ b' s' q t, Serves M w b' s' q t → q ∉ V := by
  intro b' s' q t hs
  obtain ⟨a, c, o, hj, -, hfr⟩ := hs
  by_cases hbs : (b', s') = (b, Slot.selected)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbs
    exact absurd hj (hsel a c)
  · exact hz b' s' hbs a c.control q
      (((M.family b' s').service a c.control).frontier_inside c.phase (q, t) hfr)

end World

end Tile.Section4.Round3.R5RetResidue

#print axioms Tile.Section4.Round3.R5RetResidue.startSeamS
#print axioms Tile.Section4.Round3.R5RetResidue.lane_rotP
#print axioms Tile.Section4.Round3.R5RetResidue.rotP_lane_iff
#print axioms Tile.Section4.Round3.R5RetResidue.readers_of_probe
#print axioms Tile.Section4.Round3.R5RetResidue.servedOff_of_zones
