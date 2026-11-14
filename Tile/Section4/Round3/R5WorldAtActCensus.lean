/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5CrossExit
import Tile.Section4.Round3.R5DispatchPresenterChainA
import Tile.Section4.Round3.R5FootCrossFace
import Tile.Section4.Round3.R5NativeBoardS
import Tile.Section4.Round3.R5SeedAwayOut
import Tile.Section4.Round3.R5SeedReceiptNative
import Tile.Section4.Round3.R5SelectSeedFree
import Tile.Section4.Round3.R5SelectSpellInjProved
import Tile.Section4.Round3.R5SpellStoreClassProved
import Tile.Section4.U4.SelectTraceTable
import Tile.Section4.Round3.R5P5InTailNative
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# Field 8: the static class censuses of `SelWorld9` at Assembly 7's board

Checked on the 4.33 overlay: 0 errors, standard axioms.

`R5ResidualsAssembly9.SelWorld9` asks, per produced endpoint `x₀` and side `d`, for
`R5WorldAtActPath.PathReq` of the intake, selected, dispatch and outgoing classes, plus
`ClaimStationOpen` and the active-block arguments.  `R5WorldAtActPath.pathReq_of_inertCensus`
discharges a class whose moves place SELECT-inert tiles off the centre, station and gate cells
(`InertCensus`).  This file does the census at the board `X = Asm2DataS.legacy (nativeX … c)` of
Assembly 7 (intake law `nativeIntakeLaw … c.beta c.Xq c.intake`, P5 spelling `fPN`,
C′/D′ renderer `nativeCd`, dispatch `nativeDispatch c`, OUT `c.out.chain`).

## 1. Intake: the census holds (`intakeInertCensus9`, `pathReq_intake9`)

A served intake move of `(b, s)` is a placement of the native schedule
`totalSched = wSched (Q6SER) ++ p5N ++ apexN` (`intake_serves_sched`: the frontier of a schedule
pass is its scheduled move).

* **Labels** (`sched_tiles`).  Q6SER tiles are `fQ (opp s) t₀`, P5 tiles `fPN s t₁`
  (`seamSpell`: off the output face the Q6SER spelling, `seamSpell_face_off`; on it, at the two
  terminal forks, the race seam key `seamLabel`), bridge tiles `apexTile`.  Every label is
  * a framed Z10B codebook entry `label j (labelName g)`, or
  * a framed race spelling `c43-r1-reset-start…`, `c43-r1-edge…`, `c43-r1-R5-centre-port…`.
  A race spelling begins with a literal head that is prefix-incomparable with `c43-r1-BF` and is a
  prefix of no `FUP`/`LFT` launch (`HeadInert`, three `decide`s on the head literals).  The Z10B
  entries are the one generated table involved: `Z10BLabelsInert` (carried, a statement about the
  codebook `Z10BLabelData` only, the same status as `R5BFNamespaceCensus.Q6ECodebookBF`).
  Off-line: none of the 107,720 entries begins with `c43-r1-BF` or contains `c43-r1-FUP` or
  `kLFT1.H` (a launch label ends in `]]]`, a frame suffix begins with `@`, so a framed entry
  equal to a framed launch would contain the launch body).  It can be discharged by the indexed
  kernel check of `Z10BCodebook.labelAt_zstem` with this predicate.
* **Cells** (`sched_cells`).  Every intake cell is `cellAt n b (rot u (opp s))` with `u` in the
  lane-home quadrant (`QuadBox0`) and `u` off the two lane points `(·, gY + 15, 0)` (stations) and
  `(gX, gY + 17, 0)` (the gate) (`IntakeCell`):
  - Q6SER: `u = tailOffset (cp col c)` with `c` a geometry cell; no odd Q6SER geometry cell has
    `z = 0` and `y ∈ {16, 18}` (`qGeoFree_true`, one `decide` over the seven geometries, the
    analogue of `P7RegionShallow.qGeoBoxOK_true`);
  - P5: chain pieces carry no `(·, 16, 0)` and no `(32m − 1, 18, 0)` (`chainTmpl_free`, one
    `decide` per template), probe rows have `z ≤ −7`, reset pieces `y ≥ 19` (`schedCell_free`);
  - the RACE55 bridge has centred `z = −14`.
  The station of `(B, d, k)` and the gate of `(B, d)` are `at_ n B (rot v d)` with `v` the lane
  points above; the centre is `at_ n B (0, 0, −14)`.  Different blocks are separated by
  `blockIndex`; in one block, `rot u k = rot v d` with both in the quadrant forces `k = d` and
  `u = v` (`rot_quad_eq`), which `CentredFree` excludes; the centre has `x = y = 0`
  (`rot_ne_centre`).  So the intake never places a gate tile, nor at a station or the centre.

A by-product (`intakeMiss9`): the intake of **any** lane, the winner lane included, never serves a
SELECT birth, statically.  This is the intake part of field 9's `OtherSlotsMiss` without the
dynamic `WinnerIdleAtGate`.

## 2. Selected, dispatch, outgoing: the inert census is false; the exact split

* **selected**: its schedule `lsel2 = rc ++ schedJ` places the SELECT row of turn `x.a.d`
  (`R5FamNativeSelected2.lsel2`), side-`d` SELECT tiles at the side-`d` stations when the turn is
  `d`: every face label of such a tile is `DigitBF` or a launch (`R5SelInert.sel_label`), and the
  commit cell is a station.  So `SelInert` and station-avoidance both fail at the commit tile.
* **dispatch**: the contract `ChainAInput.native` places `CbpSourceTile`s (`head`, `rows`,
  `returns`: CBP station and keyed tiles of a free side), the FUP route (`fupRender fupSide`,
  whose head carries the `FUP` launch of `launchSet`), and the FAN route (`fanRenderS fanSide`,
  carrying `ln[e,e:kH.out,0]` = `DigitBF`).  None of `fupSide`, `fanSide`, the CBP side is tied to
  the dispatch turn by the contract.
* **outgoing**: the OUT body (`OutConcreteLU`) places the LFT lifts (the `LFT1.H` launch is in
  `launchSet`) and the FAN gate (`gateScheduleU`, `FanLawS`) at the SELECT's `H.out` port (the
  `outTails` of `R5BFNamespaceCensus`, `DigitBF` labels).

For these classes `pathReq_of_split` asks, per move, either the inert form (`InertMove`, as for
the intake) or the **done** form (`DoneMove`): the SELECT of side `d` is complete (`SC`) in every
even block of `p` and of its six neighbours, a side-`d` SELECT tile placed bonds within its block,
and no non-SELECT tile lands on an even gate cell.  `newTileOK_of_done` proves `NewTileOK` from
it (all seven fields; `blockSC` is vacuous because a placement completes `SC` only of its own
block, `blk_of_sc_new`).  The `SC` premises are the `SelDoneS2`-dependent part; the gate premise
is the selected class's `pfx` history (`R5WorldClauseFix.pfx_selected2`) for the BGATE birth.

## 3. Static facts for the dispatch and outgoing chains

* `chainCells_ne_gate`, `chainCells_ne_station`, `chainCells_ne_centre`: no own-chain template
  cell of any block (`R5ChainFootprint.chainCells`) is a gate, station or centre cell of **any**
  block (`pt_not_chain`: the argument of `R5ZoneTable.zone_chain_disjoint` for an arbitrary
  block; gate and stations are deep SELECT points, `gatePt_deep`, `commitPt_deep`).
* `outgoing_static`: parts 3, 4 of `DoneMove` for the outgoing class; part 4 from the window
  contract (`OutZoneH`, at the board `R5NativeBoardS.native_out_zone`) alone, part 3 from an OUT
  contract fact.  `outgoing_inertMove`: an outgoing move with an inert tile is an `InertMove`
  (all cell conditions static).
* `dispatch_static`: parts 3, 4 of `DoneMove` for the dispatch class from two dispatch contract
  facts (the dispatch window `nativeDispZone` does not exclude the gate cell).
* `dispatch_serves_sched`, `outgoing_serves_sched`: a served move is a placement of its chain.

The file imports only modules that `R5ResidualsAssembly9` imports (or their dependencies), so A9
can consume it; the premise-free intake instantiation is in `R5WorldAtActCensusZ10B`.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the three race heads, the
eight chain templates and the seven odd Q6SER geometries (fixed literal tables, no stock).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5WorldAtActCensus

/-! ## 1. `NewTileOK` from a completed SELECT (the `done` form) -/

section Done

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.R5SelectConfine

variable (code : CanonicalTargetCode 2) (d : Fin 4)

/-- A placement keeps every occupied cell occupied. -/
theorem occ_place {x : RawAssembly 3 (GluePort String)} {p c : Position 3}
    {t : TileType 3 (GluePort String)} (h : ∃ σ, x c = some σ) :
    ∃ σ, x.place p t c = some σ := by
  obtain ⟨σ, hσ⟩ := h
  by_cases hc : c = p
  · subst hc
    exact ⟨t, Configuration.place_same _ _ _⟩
  · exact ⟨σ, by rw [Configuration.place_of_ne _ _ hc]; exact hσ⟩

end Done

/-! ## 2. Labels: SELECT-inert spellings -/

section Labels

open Tile.ATAM Tile.Geometry Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

/-- A label that is no side-digit BF label and no `FUP`/`LFT` launch of any side. -/
def LabelInert (ℓ : String) : Prop :=
  ¬ SelectStoreSpelling.bfChars <+: ℓ.toList ∧ ∀ i : Fin 4, ℓ ∉ SelectStoreSpelling.launchSet i

/-- A tile all of whose labels are `LabelInert`. -/
def TileInert (t : TileType 3 (GluePort String)) : Prop :=
  ∀ (e : Direction 3) (ℓ : String), t e = some ℓ → LabelInert ℓ

/-- A literal head that separates from `c43-r1-BF` and begins no launch label. -/
def HeadInert (H : List Char) : Prop :=
  ¬ H <+: SelectStoreSpelling.bfChars ∧ ¬ SelectStoreSpelling.bfChars <+: H ∧
    ∀ i : Fin 4, ∀ L ∈ SelectStoreSpelling.launchSet i, ¬ H <+: L.toList

instance (H : List Char) : Decidable (HeadInert H) := by
  unfold HeadInert
  infer_instance

/-- **A label with an inert head is inert.** -/
theorem labelInert_of_head {H : List Char} {ℓ : String} (hH : HeadInert H)
    (hp : H <+: ℓ.toList) : LabelInert ℓ := by
  refine ⟨fun hb => ?_, fun i hl => hH.2.2 i ℓ hl hp⟩
  rcases List.prefix_or_prefix_of_prefix hb hp with h | h
  · exact hH.2.1 h
  · exact hH.1 h

theorem head_reset : HeadInert ("c43-r1-" ++ "reset-start").toList := by decide +kernel
theorem head_edge : HeadInert ("c43-r1-" ++ "edge").toList := by decide +kernel
theorem head_centre : HeadInert ("c43-r1-" ++ "R5-centre-port").toList := by decide +kernel

/-- A framed race spelling begins with `c43-r1-` and its family name. -/
theorem race_head (j s : Fin 4) (g : Race55Source.BaseLabel) (fam : String)
    (args : List String) (hg : Race55Source.baseSpell g = SourceSpell.rlab fam args) :
    ("c43-r1-" ++ fam).toList <+: (FrozenFrames.label j (Race55Source.spell (s, g))).toList := by
  have h : FrozenFrames.label j (Race55Source.spell (s, g)) =
      ("c43-r1-" ++ fam) ++ ("[" ++ String.intercalate "," args ++ "]" ++
        ("#side" ++ toString s.val) ++ FrozenFrames.suffix j) := by
    simp only [FrozenFrames.label, Race55Source.spell, SourceSpell.side, SourceSpell.suffix, hg,
      SourceSpell.rlab, SourceSpell.lab, String.append_assoc]
  rw [h]
  exact ⟨_, String.toList_append.symm⟩

/-- **The race labels of the bridge and the seam key are inert.** -/
theorem race_label_inert (j s : Fin 4) (p : Bool) (g : Race55Source.BaseLabel)
    (hg : g = .resetTerminal p ∨ (∃ k, g = .apexEdge p k) ∨ g = .centre) :
    LabelInert (FrozenFrames.label j (Race55Source.spell (s, g))) := by
  rcases hg with rfl | ⟨k, rfl⟩ | rfl
  · exact labelInert_of_head head_reset
      (race_head j s _ "reset-start" [Race55Source.parityName p, "terminal"] rfl)
  · exact labelInert_of_head head_edge
      (race_head j s _ "edge" ["R5-apex39", Race55Source.parityName p, toString k.val] rfl)
  · exact labelInert_of_head head_centre (race_head j s _ "R5-centre-port" [] rfl)

/-- The two port labels of bridge role `k`. -/
theorem apex_label_cases (p : Bool) (k : Fin 55) (g : Race55Source.BaseLabel)
    (hg : g = Race55Source.aInLabel p k ∨ g = Race55Source.aOutLabel p k) :
    g = .resetTerminal p ∨ (∃ k', g = .apexEdge p k') ∨ g = .centre := by
  rcases hg with rfl | rfl
  · unfold Race55Source.aInLabel
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · unfold Race55Source.aOutLabel
    split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

/-- A port of bridge role `k` carries its input or its output label. -/
theorem port_apex_label {p : Bool} {k : Fin 55} {d : Direction 3} {g : Race55Source.BaseLabel}
    (h : Race55Source.Port (.apex p k) d g) :
    g = Race55Source.aInLabel p k ∨ g = Race55Source.aOutLabel p k := by
  cases h with
  | apexIn => exact Or.inl rfl
  | apexOut => exact Or.inr rfl

/-- **Bridge tiles are inert.** -/
theorem apexTile_inert (s : Fin 4) (par : Bool) (k : Fin 55) :
    TileInert (R5IntakeTailConcrete.apexTile s par k) := by
  intro e ℓ h
  unfold R5IntakeTailConcrete.apexTile at h
  rw [FrozenFrames.tile_apply, R5FamNativeCentre.stringFamily_face] at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hm
  have hport := (Race55Source.nativeTile_some_iff (.apex par k) _ g).mp hg
  exact race_label_inert 2 s par g (apex_label_cases par k g (port_apex_label hport))

/-- **Carried (codebook only): every framed Z10B dictionary entry is inert.**  A statement about
the generated table `Z10BLabelData` (through `Z10BString.labelName`); no stock is involved. -/
def Z10BLabelsInert : Prop :=
  ∀ (g : Tile.Section4.Round3.Q6serGen.Label) (j : Fin 4),
    LabelInert (FrozenFrames.label j (Z10BString.labelName g))

/-- A framed Z10B-spelled tile (`fQ j`, `nativeSpell j`) is inert. -/
theorem lifted_inert (hZ : Z10BLabelsInert) (j : Fin 4)
    (t0 : PhysicalTile 3 Tile.Section4.Round3.Q6serGen.Label) :
    TileInert (FrozenFrames.tile j (GlueLift.liftTile Z10BString.labelName t0)) := by
  intro e ℓ h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [GlueLift.liftTile_apply] at hm
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact hZ g j

/-- An attachable tile at temperature one has a face. -/
theorem face_of_canAttach {U : System 3 String} (hτ : U.temperature = 1) {x : U.State}
    {p : Position 3} {t : TileType 3 (GluePort String)} (hc : U.CanAttach x p t) :
    ∃ (e : Direction 3) (ℓ : String), t e = some ℓ := by
  have hen : EnabledAt 1 U.glue.interactionLaw x.1 p t := by
    simpa only [hτ] using hc.2
  obtain ⟨-, f, a, -, hbond⟩ :=
    (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor _ _ p t).1 hen
  obtain ⟨ℓ, h1, -, -⟩ := (GluePhysics.bond_pos_iff U.glue (t f) (a f.opposite)).1 hbond
  exact ⟨f, ℓ, h1⟩

end Labels

/-! ## 3. Cells: the PROBE6 schedule avoids the station and gate lane points -/

section P5

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord (val rowWord probeWord)
open Tile.Section4.Round3.ProbeRowFrame (rowParity probeTail)
open Tile.Section4.Round3.ProbeScheduleIdx

/-- A chain-frame key off the station lane points `(·, 16, 0)` and the gate lane point
`(−1, 18, 0)`. -/
def KFree (q : Key) : Prop :=
  ¬ (q.2.1 = 16 ∧ q.2.2 = 0) ∧ ¬ (q.1 = -1 ∧ q.2.1 = 18 ∧ q.2.2 = 0)

/-- The eight chain templates: no `(·, 16, 0)`, no `(x, 18, 0)` with `x ≡ 31 (mod 32)`. -/
theorem chainTmpl_free (k : CKind) :
    (chainTmpl k).all (fun e => decide (¬ (e.2.1 = 16 ∧ e.2.2.1 = 0) ∧
      ¬ (e.2.1 = 18 ∧ e.2.2.1 = 0 ∧ e.1 % 32 = 31))) = true := by
  cases k <;> decide +kernel

theorem chainRouteIdx_free :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx parts → KFree e.1
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_free part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simp only [KFree, addKey, col, Entry.cell, zero_add]
        omega
      · exact chainRouteIdx_free parts e he

/-- Probe rows: `z ≤ v.z + 7`. -/
theorem probePassIdx_z (p : Parity) (v : Key) (s : PState) (word : List Bool) (e : IdxEntry)
    (he : e ∈ probePassIdx p v s word) : e.1.2.2 ≤ v.2.2 + 7 := by
  change e ∈ passKeys (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries v
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0)) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 (fst_mem_zip _ _ u hu)
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

/-- Reset columns: `y ≥ 2`. -/
theorem resetColumnsIdx_y2 (p : Parity) (n : ℕ) (s : Bool) (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) : 2 ≤ e.1.2.1 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ)))
      ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_bound p s') u hu
  simp only [decide_eq_true_eq] at hb
  simp only [addKey, col, entryIdx, Entry.cell, zero_add]
  omega

/-- Reset pieces: `y ≥ 2`. -/
theorem resetIdx_y2 (p : Parity) (n : ℕ) (e : IdxEntry) (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_bound p) u hu
    simp only [decide_eq_true_eq] at hb
    simp only [entryIdx, Entry.cell]
    omega
  · exact resetColumnsIdx_y2 p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_bound p) u hu
    simp only [decide_eq_true_eq] at hb
    simp only [addKey, col, entryIdx, Entry.cell, zero_add]
    omega

/-- A round: the probe row sits at `z ≤ −7`, the reset at `y ≥ 19`. -/
theorem roundIdx_free (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) : KFree e.1 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · have hb := probePassIdx_z (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k)) e hProbe
    simp only [rowOffsetKey] at hb
    simp only [KFree]
    omega
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := resetIdx_y2 (rowParity k) (probeTail ds k).length u hu
    simp only [KFree, addKey, rowOffsetKey]
    omega

theorem entryScheduleIdx_free (C M : ℕ) (ds : List Bool) :
    ∀ (k : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds k → KFree e.1
  | 0, e, he => by
      change e ∈ chainIdx C M at he
      unfold chainIdx at he
      exact chainRouteIdx_free _ e he
  | k + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · exact entryScheduleIdx_free C M ds k e h
      · exact roundIdx_free C M ds k e h

/-- **No PROBE6 schedule cell is a station or gate lane point.** -/
theorem schedCell_free {C M : ℕ} {ds : List Bool} {q : Key} (hq : SchedCell C M ds q) :
    KFree q := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_free C M ds (val ds) e h
  · have hb := probePassIdx_z _ _ _ _ e h
    simp only [rowOffsetKey] at hb
    simp only [KFree]
    omega

end P5

/-! ## 4. Cells: intake cells, stations, gates, centres -/

section Cells

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Tile3)
open Tile.Section4.Round3.R5ZoneTable (cellAt QuadBox0 Turned quad_inCube)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.RetentionR5Commit (at_ InCube)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming opp gX gY)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)

/-- A centred point off the station lane points and the gate lane point. -/
def CentredFree (n : ℕ) (u : Pt) : Prop :=
  ¬ (u.2.1 = gY n + 15 ∧ u.2.2 = 0) ∧ ¬ (u.1 = gX n ∧ u.2.1 = gY n + 17 ∧ u.2.2 = 0)

/-- **An intake cell** of block `b` on lane turn `k`: the turned centred cell of a point of the
lane-home quadrant, off the station and gate lane points. -/
def IntakeCell (n : ℕ) (b : Macro) (k : Fin 4) (p : Position 3) : Prop :=
  ∃ u : Pt, p = cellAt n b (rot u k) ∧ QuadBox0 n u ∧ CentredFree n u

theorem centredFree_of_kfree (n : ℕ) (q : ProbeScheduleIdx.Key) (hq : KFree q) :
    CentredFree n (R5P5InTailNative.tailOffset n q) := by
  obtain ⟨x, y, z⟩ := q
  simp only [KFree] at hq
  simp only [CentredFree, R5P5InTailNative.tailOffset, gX, gY]
  omega

/-- Two quadrant points turned to the same cell: same turn, same point. -/
theorem rot_quad_eq {u v : Pt} {k k' : Fin 4} (h : rot u k = rot v k')
    (hu1 : u.1 ≤ 0) (hu2 : u.2.1 < 0) (hv1 : v.1 ≤ 0) (hv2 : v.2.1 < 0) :
    k = k' ∧ u = v := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := v
  fin_cases k <;> fin_cases k' <;> simp [rot, rot1] at * <;> omega

/-- A turned point with `y < 0` is not the centre offset. -/
theorem rot_ne_centre {u : Pt} {k : Fin 4} (hu2 : u.2.1 < 0) : rot u k ≠ (0, 0, -14) := by
  obtain ⟨x, y, z⟩ := u
  intro h
  fin_cases k <;> simp [rot, rot1] at * <;> omega

/-- A bounded block offset is the centred cell `at_`. -/
theorem cellOf_eq_at (n : ℕ) (B : Position 3) {q : Position 3} (hq : R5SelectSites.Bounded n q) :
    Blocks.cellOf (ReprR5.blockScale n) B (ReprR5.blockOff n q) = at_ n B (q 0, q 1, q 2) := by
  funext i
  have hv : vec (q 0, q 1, q 2) i = q i := by fin_cases i <;> rfl
  show Blocks.scaleInt (ReprR5.blockScale n) * B i + (((ReprR5.blockOff n q i : Fin _) : ℕ) : ℤ) =
    Blocks.scaleInt (ReprR5.blockScale n) * B i + ReprR5.halfScale n + vec (q 0, q 1, q 2) i
  rw [R5SelectSites.blockOff_coe_of_bounded hq i, hv]
  ring

theorem IntakeCell.blk {n : ℕ} {b : Macro} {k : Fin 4} {p : Position 3}
    (h : IntakeCell n b k p) :
    Blocks.blockIndex (ReprR5.blockScale n) p = Paper.GridLayout.slice.embed b := by
  obtain ⟨u, rfl, hq, -⟩ := h
  exact RetentionR5Commit.blockIndex_at n _ (quad_inCube n (k := k) ⟨u, hq, rfl⟩)

/-! ### The gate cell against the chains (static `DoneMove` part 4 for the outgoing class) -/

/-- A point of the deep SELECT box, turned, lies in no receiving strip. -/
theorem deep_noStrip (n : ℕ) {v : Pt} (hv : R5ZoneTable.SelBoxD0 n v) (d f : Fin 4) :
    ¬ RetentionR5Commit.InStrip (ReprR5.halfScale n) f (rot v d) := by
  intro hs
  obtain ⟨x, y, z⟩ := v
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hv
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := R5ChainFootprint.params n
  rw [hH] at hs
  fin_cases d <;> fin_cases f <;> simp [rot, rot1, RetentionR5Commit.InStrip] at * <;> omega

/-- The centred point of the SELECT gate cell (before the side turn). -/
def gatePt (n : ℕ) : Pt :=
  (R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 0,
    R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 1,
    R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 2)

/-- The gate point lies in the deep SELECT box. -/
theorem gatePt_deep (n : ℕ) : R5ZoneTable.SelBoxD0 n (gatePt n) := by
  have g0 : R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 0 =
      -(32 * (ScaleR5.wordLengthR5 n : ℤ) + 17) + 32 * ((0 : ℕ) : ℤ) + (-1 - 0) := rfl
  have g1 : R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 1 =
      -(ScaleR5.radiusR5 n : ℤ) + 1 + 16 + (1 - -1) := rfl
  have g2 : R5SelectRowGeom.rowPt n 0 (Tile.Section4.Round3.PassDriverSelect.pos (-1) 1 0) 2 =
      0 + (0 - 0) := rfl
  have ha : (ScaleR5.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    show (ScaleR5.radiusR5 n : ℤ) = 17 * (ScaleR5.heightR5 n : ℤ) + 57
    exact_mod_cast (ScaleR5.scaleR5_closed_form n).1
  have hz0 : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  simp only [R5ZoneTable.SelBoxD0, R5ZoneTable.SelBox0, gatePt, g0, g1, g2, ha, Lz]
  omega

/-- The station cell of any block is the turned commit point, a deep SELECT point. -/
theorem stationCell_eq_at (code : CanonicalTargetCode 2) (B : Position 3) (d : Fin 4) (j : ℕ)
    (hj : j < R5SelectSites.siteCount code.tiles.length) :
    R5TakeLastClosed.stationCell code B d j =
      at_ code.tiles.length B (rot (R5SelectSites.commitNative code.tiles.length j 0,
        R5SelectSites.commitNative code.tiles.length j 1,
        R5SelectSites.commitNative code.tiles.length j 2) d) := by
  have hbnd := R5SelectSites.station_bounded code.tiles.length d j hj
  unfold R5TakeLastClosed.stationCell R5SelectSites.station
  rw [cellOf_eq_at _ _ hbnd, R5ZoneTable.rotQn_eq_vec_rot]
  rfl

theorem commitPt_deep (code : CanonicalTargetCode 2) (j : ℕ)
    (hj : j < R5SelectSites.siteCount code.tiles.length) :
    R5ZoneTable.SelBoxD0 code.tiles.length (R5SelectSites.commitNative code.tiles.length j 0,
      R5SelectSites.commitNative code.tiles.length j 1,
      R5SelectSites.commitNative code.tiles.length j 2) := by
  have c0 : R5SelectSites.commitNative code.tiles.length j 0 =
      -(32 * (ScaleR5.wordLengthR5 code.tiles.length : ℤ) + 17) +
        32 * (R5SelectSites.siteBit code.tiles.length
          (ScaleR5.widths code.tiles.length).1 j : ℤ) := rfl
  have c1 : R5SelectSites.commitNative code.tiles.length j 1 =
      -(ScaleR5.radiusR5 code.tiles.length : ℤ) + 1 + 16 := rfl
  have c2 : R5SelectSites.commitNative code.tiles.length j 2 = 0 := rfl
  have ha : (ScaleR5.radiusR5 code.tiles.length : ℤ) = 17 * hz code.tiles.length + 57 := by
    show (ScaleR5.radiusR5 code.tiles.length : ℤ) =
      17 * (ScaleR5.heightR5 code.tiles.length : ℤ) + 57
    exact_mod_cast (ScaleR5.scaleR5_closed_form code.tiles.length).1
  have hsb := R5SelectSites.siteBit_add_le_wordLength code.tiles.length
    (ScaleR5.widths code.tiles.length).1 (ScaleR5.widths code.tiles.length).2 j hj
  change R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j + 20 ≤
    ScaleR5.wordLengthR5 code.tiles.length at hsb
  have hz0 : (0 : ℤ) ≤ hz code.tiles.length := by unfold hz; positivity
  simp only [R5ZoneTable.SelBoxD0, R5ZoneTable.SelBox0, c0, c1, c2, ha, Lz]
  omega

/-- No odd Q6SER geometry cell has `z = 0` and `y ∈ {16, 18}`. -/
def qGeoFree : Bool :=
  (List.range 7).all fun g => (R5ServiceSeam.qGeo true g).all fun q =>
    decide (¬ (q.2.2 = 0 ∧ (q.2.1 = 16 ∨ q.2.1 = 18)))

theorem qGeoFree_true : qGeoFree = true := by decide +kernel

/-- **The P5 part of an intake schedule**: intake cells, tiles `fP t₁`. -/
theorem p5_intakeCell {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (D : R5Witness.R5CodeData Tile.Section4.U4.R5Platform.platform
      Tile.Section4.U4.R5Platform.tileIndex code hcode)
    (fP : P5LawU.PTile → Tile3 String) (b : Macro) (s : Side) (pl : D.simulator.Placement)
    (hpl : pl ∈ R5IntakeTailConcrete.tailP5 D fP (r5C D.n) (r5M D.n)
      (MacroSeedR5Word.seedProbe D.n) b s) :
    IntakeCell D.n b (opp s) pl.position ∧ ∃ t1, pl.tile = fP t1 := by
  simp only [R5IntakeTailConcrete.tailP5, List.mem_map] at hpl
  obtain ⟨p1, hp1, rfl⟩ := hpl
  have hk := R5P5InTailNative.schedCell_of_complete_mem P5LawU.refP5 (r5C D.n) (r5M D.n)
    (MacroSeedR5Word.seedProbe D.n) hp1
  exact ⟨⟨_, R5P5InTailNative.laneCell_local D.n b s p1.position,
    R5P5InTailNative.native_key_quad D.n _ hk, centredFree_of_kfree D.n _ (schedCell_free hk)⟩,
    p1.tile, rfl⟩

end Cells

/-! ## 5. The model: served intake moves, split censuses -/


/-! ## 6. At the board of Assembly 7/9: the intake class -/


end Tile.Section4.Round3.R5WorldAtActCensus

#print axioms Tile.Section4.Round3.R5WorldAtActCensus.apexTile_inert
#print axioms Tile.Section4.Round3.R5WorldAtActCensus.schedCell_free
#print axioms Tile.Section4.Round3.R5WorldAtActCensus.qGeoFree_true