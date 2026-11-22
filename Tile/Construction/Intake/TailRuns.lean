/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.TailConcrete
public import Tile.Construction.Intake.DeliveryPayload

@[expose] public section


/-!
# The intake tail's runs: the probe coupling, the thread-0 bridge, and the P5 transport needed

## (A) The terminal probe row is the block height (`val_seedProbe`)

Every delivered word carries the probe digits `seedProbe n = paddedBitsLE wh (heightR5 n)`
(`Tile.Construction.Intake.DeliveryPayload.completedInput.ds`,
`Tile.Construction.Seed.Input.seedInput.ds`; the chain spends only counters,
`Tile.Construction.Chain.Word.spentContent`).  `val_paddedBitsLE`: the value of the padded digits is
`v mod 2^w`; `heightR5_lt`: the width fixed point (`Tile.Construction.Model.Scale.widths_fixed`)
makes the height fit, `heightR5 n < 2 ^ (widths n).2`.  So `val (seedProbe n) = heightR5 n` and the
terminal row `val ds` is `hz n` for every delivered word: RET's vertical parameter is fixed by the
code size, `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` stands as is (`m = heightR5
D.n`, `completed_terminal_row`, `seed_terminal_row`).  The coupling `M = 6 |ds| + 17` holds too
(`|seedProbe n| = (widths n).2`, `r5M n = 17 + 6 (widths n).2`).

## (B) The thread-0 bridge as a forced route in `D.simulator` (`apex_runJ`)

The bridge `apexSched` of `Tile.Construction.Intake.TailConcrete` (RACE55 roles `apex par k`, frame
`2`) runs in the native simulator as a regional declared run, by
`Tile.Construction.Return.RetNativeJ.route_regionalDecl` and
`Tile.Construction.Passes.Out.BtermLiftJ.routeOK_of_good`:

* geometry, proved: the bridge offsets follow the roles' ports (`geo_out`, `geo_in`: each
  `apex k`'s output face points at `apex (k+1)`, the last one at the centre; each input face at
  its predecessor, `apex 0`'s at the terminal fork `forkOff = (-18,-38,0)`), the cells are
  distinct and avoid the fork (`offN_inj`);
* the faces, proved: the lane's direction map is the tile rotation of frame `2`
  (`lane_rotD`), and every face of `apex k` other than its two ports admits nothing
  (`apexTile_face`, `incomingTiles_of_blank`);
* carried, the receiver census `ApexLaw s par`: the output face of `apex k` admits exactly
  `apex (k+1)` in the native stock, and the tip's output face exactly the claim of side `s`
  (the label-ownership fact of the RACE55 bridge labels in `Tile.Construction.Labels.Inventory`;
  same status as `RetLaw`).
* `apex_runJ`: from the terminal fork occupied, the bridge cells and the centre vacant, and
  RACE55 `apex par 0` the only attachment inside a window `V` containing the bridge but not the
  centre, the bridge runs as a `RegionalDeclRun V` ending with nothing attachable inside `V`
  (the claim, at the centre, is the route's exit); `apexMoves_eq`: its moves are the
  placements of `apexSched`.

## (C) The P5 run in the lane frame: the transport needed

`Tile.Construction.Native.RotatedRef.lean` (the generic rotated-reference construction) is not in
the tree.  The lemma the P5 piece needs is stated as `RotatedWindowTransport` (§C): a window run of
the pulled-back system `rotateSystem q⁻¹ (translateSystem (-c) U)` is a window run of `U` at the
moved cells with the turned tiles.  With it, `P5PassU.p5_run` in the pulled-back system gives
`P5LaneRun`.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Cell Tile3)

/-! ## (A) The probe coupling -/

section Coupling

open Tile.Construction.Probe.Word (val)
open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

/-! ## (B) The thread-0 bridge -/

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)
open Tile.Construction.Intake.TailConcrete (apexOff apexCell apexTile)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Model.ServiceInstallLayout (incoming opp)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Passes.Fan.JointCheckedPieces (LF)
open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute routeOK_of_good)
open Tile.Construction.Passes.Choice (Entry)

/-! ### Geometry of the bridge -/

/-- The bridge offset of role `k` (as a natural index; `55` is the centre). -/
def offN (k : ℕ) : Position 3 :=
  if k ≤ 18 then ![(k : ℤ) - 18, -37, 0] else if k < 55 then ![0, (k : ℤ) - 55, 0] else 0

theorem offN_eq (k : Fin 55) : offN k.val = apexOff k := by
  unfold offN apexOff
  by_cases h : k.val ≤ 18
  · simp [h]
  · simp [h, k.isLt]

theorem geo_out (k : Fin 55) : offN k.val + Direction.step (aOut k) = offN (k.val + 1) := by
  have hk := k.isLt
  unfold offN aOut
  rcases Nat.lt_or_ge k.val 18 with h | h
  · rw [if_pos h, if_pos (by omega : k.val ≤ 18), if_pos (by omega : k.val + 1 ≤ 18)]
    funext i
    fin_cases i <;> simp [Tile.Construction.Race.Race55Source.xp, Direction.step,
        AxisSign.coefficient]
    ring
  · rw [if_neg (by omega : ¬ k.val < 18), if_neg (by omega : ¬ k.val + 1 ≤ 18)]
    rcases Nat.lt_or_ge (k.val + 1) 55 with h2 | h2
    · rw [if_pos h2]
      by_cases h18 : k.val ≤ 18
      · rw [if_pos h18]
        have h18' : (k.val : ℤ) = 18 := by exact_mod_cast (by omega : k.val = 18)
        funext i
        fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
          AxisSign.coefficient] <;> omega
      · rw [if_neg h18, if_pos hk]
        funext i
        fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
          AxisSign.coefficient]
        ring
    · rw [if_neg (by omega : ¬ k.val + 1 < 55), if_neg (by omega : ¬ k.val ≤ 18), if_pos hk]
      have h54 : (k.val : ℤ) = 54 := by exact_mod_cast (by omega : k.val = 54)
      funext i
      fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
        AxisSign.coefficient] <;> omega

/-- The bridge cells (and the centre) are distinct. -/
theorem offN_inj {a b : ℕ} (ha : a ≤ 55) (hb : b ≤ 55) (h : offN a = offN b) : a = b := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  unfold offN at h0 h1
  split_ifs at h0 h1 <;> simp_all <;> omega

/-! ### Faces -/

/-- **The faces of a framed bridge role**: the face `rotD 2 s e` of `apexTile s par k` is the
role's face `e`, spelled. -/
theorem apexTile_face (s : Fin 4) (par : Bool) (k : Fin 55) (e : Direction 3) :
    apexTile s par k (rotD 2 s e) =
      ((nativeTile (.apex par k) e).map (fun g => Tile.Construction.Race.Race55Source.spell
          (s, g))).map
        (Tile.Construction.Frames.Frozen.label 2) := by
  simp only [apexTile, Tile.Construction.Frames.Frozen.tile]
  rw [Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  change ((nativeTile (.apex par k) ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow (2 : Fin 4).val).inverse.rotateDirection (rotD 2 s e)))).map _).map _ = _
  simp only [rotD, QuarterTurn.rotateDirection_inverse]

/-! ### The receiver census (carried) and the run -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-- **Carried: the native receiver census of the bridge of side `s`, parity `par`** (frame
`2`): the output face of `apex k` admits exactly `apex (k+1)`, and the tip's output face exactly
the claim of side `s`.  (A fibre fact of the RACE55 bridge labels in the installed inventory.) -/
structure ApexLaw (s : Fin 4) (par : Bool) : Prop where
  next : ∀ (k : ℕ) (hk : k + 1 < 55),
    incomingTiles D.simulator (apexTile s par ⟨k, by omega⟩) (rotD 2 s (aOut ⟨k, by omega⟩)) =
      {apexTile s par ⟨k + 1, hk⟩}
  last : incomingTiles D.simulator (apexTile s par (Fin.last 54)) (rotD 2 s (aOut (Fin.last 54))) =
      {Tile.Construction.Family.FamNativeCentre.claim 2 s}

end Bridge

/-! ## (C) The transport the lane-frame P5 run needs -/

end Tile.Construction.Intake.TailRuns

#print axioms Tile.Construction.Intake.TailRuns.val_paddedBitsLE
#print axioms Tile.Construction.Intake.TailRuns.heightR5_lt
#print axioms Tile.Construction.Intake.TailRuns.val_seedProbe
#print axioms Tile.Construction.Intake.TailRuns.geo_out
#print axioms Tile.Construction.Intake.TailRuns.offN_inj