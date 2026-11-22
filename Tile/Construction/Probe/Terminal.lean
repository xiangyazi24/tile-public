/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Probe
import Tile.Construction.Orientation.RaceRet
import Tile.Construction.Family.FSideSource
import Tile.Construction.Race.Spell
import Tile.Construction.Family.ProbeTailCensusSeamTransfer
import Tile.Construction.Probe.ForkIdentity
import Tile.Construction.FrameZero.ProbeTailApexHeadRace55

/-!
# The PROBE terminal port: its whole-U* receiver is the RACE55 apex head

The final decision fork of a PROBE station (`forkTile p s b` with `(step s b).2 = .done true`)
carries the reset start `resetStart p terminalKey` on `yp`
(`Tile.Construction.Probe.Contact.TerminalPort`). Installed in the lane frame `j` it is the seam
fork (`terminal_stile`: `stile j a = seamFork j p`) and its output face `outputDir j = turn j yp`
carries the RACE55 terminal seam key `seamLabel (j+2) p` (`seamFork_output`).

`seam_receiver`: the only U5 tile carrying `seamLabel s p` on the receiving face
`(outputDir (s+2)).opposite` is the apex head `apexHead s p`, by family:

* the seventeen non-owner families: `Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent`
  (the seam key is in the P5 class, `Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn`);
* F: `Tile.Construction.Family.FSide.seam_absent` (the side-tag aware F walk);
* the six seam forks (inserted keys):
  `Tile.Construction.Family.ProbeTailCensusSeamTransfer.seamFork_apex_receiving_ne`;
* Z10B and structural Q6E: a framed class label is read in its own frame (`frame_two`); in frame
  two the frame-zero receiver is a PROBE station, a PROBE reset role or a seal launch
  (`Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem` / `q6e_fibre_mem`); reset ports and
  typed station labels are closed, the seam key is not; the one side-zero face of a repaired
  terminal fork is `yp`, while the receiving face is `ym` in frame two (`station_no`, `reset_no`);
* RACE55 frames other than two:
  `Tile.Construction.FrameZero.ProbeTailApexHeadRace55.framed_spell_ne_seamLabel`;
* RACE55 frame two (`race55_two`): the spelling is injective at the reset-terminal key
  (`spell_rt_inj`: side tag and constructor head `cls11`), and the native port relation
  (`Race55Source.Port`) puts `resetTerminal p` on `ym` only at the apex head `apex p 0` (the fork
  carries it on `yp`).  No generator enumeration.

`star_seam_receiver`: the same in U* (new deposit tiles never carry it, `N_no_head`).
`station_case_full`: **every positive contact of a PROBE station source** is on its input, or
with a PROBE source whose input is the opposite face, or with the RACE55 apex source
`.race 2 (j+2) (.apex p 0)` of `Tile.Construction.Orientation.RaceRet` whose input `θ(ym)` is the
opposite face.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir)
open Tile.Construction.Probe.TailOwnPlatform (Inv inst Owner)
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn installed mem_installed_cases)
open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)
open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)
open Tile.Construction.Probe.StationFaces (TS)
open Tile.Construction.Probe.Receivers (stile)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-! ## 1. The terminal fork and its output -/

/-- **The installed terminal fork is the seam fork.** -/
theorem terminal_stile (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) :
    stile j a = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q := by
  obtain ⟨⟨⟨p, s, b⟩, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ha
  by_cases hk : k = Tile.Construction.FrameZero.ProbeSemantics.finalForkIndex p s b
  · subst hk
    have hf := Tile.Construction.FrameZero.ProbeSemantics.stationTile_finalFork p s b
    change Tile.Construction.Prefix.ProbeFamily.stationTile _ yp = _ at hq
    rw [hf, Tile.Construction.FrameZero.ProbeSemantics.fork_reset_port] at hq
    have hq' := Option.some.inj hq
    injection hq' with hpq hkey
    subst hpq
    have hdone := (Tile.Construction.FrameZero.ProbeSemantics.resetKey_eq_terminalKey_iff _).mp hkey
    change inst j (Tile.Construction.FrameZero.Probe.repair
      (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationTile _))) = _
    rw [hf, Tile.Construction.FrameZero.Probe.repair,
      if_pos ((Tile.Construction.FrameZero.ProbeSemantics.terminalFork_finalFork_iff p s b).mpr
          hdone),
      P5StructuralForkIdentity.terminal_fork_physical _ _ _ hdone]
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p
  · exfalso
    have hlt : k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length := by
      have hjlt := k.isLt
      change k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b ++
        [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p s
            b)]).length at hjlt
      have hval : k.val ≠ (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length :=
        fun h => hk (Fin.ext h)
      simp only [List.length_append, List.length_singleton] at hjlt
      omega
    have heq : (Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt =
        (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b)[k.val]'hlt :=
      List.getElem_append_left (as := Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s
          b)
        (bs := [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p
            s b)]) hlt
    apply Tile.Construction.FrameZero.ProbeSemantics.stationPrefix_yp_ne_resetStart p s b _
      (List.getElem_mem hlt) q .terminalKey
    change ((Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt).2 yp = _ at hq
    rw [heq] at hq
    exact hq

theorem side_add (j : Fin 4) : j + 2 + 2 = j := by
  revert j
  decide

/-- The seam fork of frame `j` sends `seamLabel (j+2) q` on `outputDir j`. -/
theorem seamFork_output (j : Fin 4) (q : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (outputDir j) =
        some (seamLabel (j + 2) q) := by
  have h := (Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead (j + 2) q).1
  rw [side_add] at h
  exact h

/-! ## 2. The terminal seam spelling -/

/-- The terminal seam spelling of side `s`. -/
abbrev X (s : Fin 4) (p : Bool) : String := Tile.Construction.Race.Race55Source.spell
    (s, .resetTerminal p)

theorem X_eq (s : Fin 4) (p : Bool) :
    X s p = Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val) := rfl

theorem seamLabel_eq (s : Fin 4) (p : Bool) : seamLabel s p =
    Tile.Construction.Frames.Frozen.label 2 (X s p) := rfl

theorem X_not_closed (s : Fin 4) (p : Bool) : ¬ Closed (X s p) := by
  rw [X_eq]
  exact Tile.Construction.Family.ProbeTailOwnStrings.side_not_closed _ s

theorem X_cls (s : Fin 4) (p : Bool) : P5Cls (X s p) := by
  rw [X_eq]
  exact Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append
      (Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn p) _

theorem side_len (k : Fin 4) : ("#side" ++ toString k.val).toList.length = 6 := by
  revert k
  decide

theorem side_inj : ∀ a b : Fin 4, "#side" ++ toString a.val = "#side" ++ toString b.val → a =
    b := by
  decide

/-- A side-zero tagged seam spelling has side zero. -/
theorem X_side0 {s : Fin 4} {p : Bool} {m : String} (h : X s p = m ++ "#side0") : s = 0 := by
  rw [X_eq] at h
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨-, hr⟩ := List.append_inj' ht (by rw [← String.toList_append, side_len]; rfl)
  rw [← String.toList_append] at hr
  exact side_inj s 0 (String.toList_injective hr)

/-- **The spelling is injective at the reset-terminal key.** -/
theorem spell_rt_inj (g : Tile.Construction.Race.Race55Source.Label) (s : Fin 4) (p : Bool)
    (h : Tile.Construction.Race.Race55Source.spell g = X s p) : g = (s, .resetTerminal p) := by
  obtain ⟨s', b⟩ := g
  change Tile.Construction.Race.Race55Source.baseSpell b ++ ("#side" ++ toString s'.val) =
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val) at h
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl, hr⟩ := List.append_inj' ht (by
    rw [← String.toList_append, ← String.toList_append, side_len, side_len])
  rw [← String.toList_append, ← String.toList_append] at hr
  have hs := side_inj s' s (String.toList_injective hr)
  have hb := String.toList_injective hl
  subst hs
  have hc := Tile.Construction.Race.Spell.cls11_eq hb
  cases b with
  | resetTerminal p' =>
    cases p <;> cases p'
    · rfl
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
    · rfl
  | _ => exact absurd hc (by simp only [Tile.Construction.Race.Spell.cls11] <;> decide)

/-- The seam spelling has a head separated from the DELAY deposit query heads. -/
theorem X_head (s : Fin 4) (p : Bool) : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head
    (X s p) := by
  left
  rw [X_eq]
  apply Tile.Construction.Passes.Delay.DepositPrefixForeign.PrefixHead.append
  cases p
  · exact ⟨"c43-r1-reset-start[e,t".toList, by decide, by decide⟩
  · exact ⟨"c43-r1-reset-start[o,t".toList, by decide, by decide⟩

/-! ## 3. RACE55 -/

theorem rot_face (s : Fin 4) :
    (Tile.Construction.Race.Race55Source.rot s).symm ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)).symm
      (outputDir (s + 2)).opposite) = ym := by
  revert s
  decide

/-- The native port relation puts the reset-terminal key on `ym` only at the apex head. -/
theorem port_rt_ym {r : Tile.Construction.Race.Race55Source.Role} {d : Direction 3}
    {g : Tile.Construction.Race.Race55Source.BaseLabel}
    (h : Tile.Construction.Race.Race55Source.Port r d g) (p : Bool) (hd : d = ym)
        (hg : g = .resetTerminal p) :
    r = .apex p 0 := by
  cases h with
  | forkGuide p' => cases hg
  | forkReset p' => exact absurd hd (by decide)
  | forkLaunch p' => cases hg
  | apexIn p' k =>
    unfold Tile.Construction.Race.Race55Source.aInLabel at hg
    split at hg
    · next hk =>
      cases hg
      have : k = 0 := Fin.ext hk
      rw [this]
    · cases hg
  | apexOut p' k =>
    unfold Tile.Construction.Race.Race55Source.aOutLabel at hg
    split at hg <;> cases hg
  | claimIn => cases hg
  | claimOut => cases hg
  | startIn k =>
    unfold Tile.Construction.Race.Race55Source.sInLabel at hg
    split at hg <;> cases hg
  | startOut k =>
    unfold Tile.Construction.Race.Race55Source.sOutLabel at hg
    split at hg <;> cases hg
  | ainIn => cases hg
  | ainOut => cases hg

/-- **RACE55, frame two**: the receiver is the apex head. -/
theorem race55_two (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ (Inv.family (.race55 2)).stock)
    (hD : x (outputDir (s + 2)).opposite = some (seamLabel s p)) :
    x = Tile.Construction.FrameZero.ApexSeamRepair.apexHead s p := by
  rw [Tile.Construction.Probe.TailOwnPlatform.race55_stock] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨s', r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hD
  obtain ⟨l, hl, hll⟩ := Option.map_eq_some_iff.mp hD
  have hl2 : l = X s p := Tile.Construction.Frames.Frozen.label_injective 2 hll
  subst hl2
  change (Tile.Construction.Race.Race55Source.typedTile (s', r) _).map
      Tile.Construction.Race.Race55Source.spell = some _ at hl
  obtain ⟨g, hg, hgs⟩ := Option.map_eq_some_iff.mp hl
  have hge := spell_rt_inj g s p hgs
  subst hge
  unfold Tile.Construction.Race.Race55Source.typedTile at hg
  obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.mp hg
  simp only [Prod.mk.injEq] at hbe
  obtain ⟨rfl, rfl⟩ := hbe
  rw [rot_face] at hb
  have hr := port_rt_ym ((Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb) p
      rfl rfl
  subst hr
  rfl

/-- **RACE55, other frames**: no receiver. -/
theorem race55_other (j' : Fin 4) (hj : j' ≠ 2) (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ (Inv.family (.race55 j')).stock) (D : Direction 3)
    (hD : x D = some (seamLabel s p)) : False := by
  rw [Tile.Construction.Probe.TailOwnPlatform.race55_stock] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hD
  obtain ⟨l, hl, hll⟩ := Option.map_eq_some_iff.mp hD
  obtain ⟨g, rfl⟩ := Tile.Construction.FrameZero.ApexSeamRepair.race55_face_spell hl
  exact Tile.Construction.FrameZero.ApexSeamRepair.framed_spell_ne_seamLabel j' hj g s p hll

/-! ## 4. Z10B and structural Q6E -/

/-- A framed class label of a frozen-frame family is read in frame two, on the turned face. -/
theorem frame_two {F0 : Tile.Construction.Family.Family String}
    (hcls : Tile.Construction.FrameZero.ProbeTailOwnFibre.ClassShaped F0 P5Cls)
    {j' : Fin 4} {y : PhysicalTile 3 String} (hy : y ∈ F0.stock) {D : Direction 3}
    {s : Fin 4} {p : Bool} (h : Tile.Construction.Frames.Frozen.tile j' y D =
        some (seamLabel s p)) :
    j' = 2 ∧ y ((turn 2).symm D) = some (X s p) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases h0 : j' = 0
  · subst h0
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hc : P5Cls m := by
        rw [hml]; exact Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn s p
    exact absurd hml (hcls y hy _ m hm hc 2 (by decide) (X s p))
  · have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h1 : some (Tile.Construction.Family.ProbeTailOwnStrings.digit j') =
        some (Tile.Construction.Family.ProbeTailOwnStrings.digit 2) := by
      rw [← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label h0
          m, ← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label h2 (X s p),
        hml]
      rfl
    have hj := Tile.Construction.Family.ProbeTailOwnStrings.digit_injective h0 h2
        (Option.some.inj h1)
    subst hj
    have hmX : m = X s p := Tile.Construction.Frames.Frozen.label_injective 2 hml
    subst hmX
    exact ⟨rfl, hm⟩

/-- A repaired face is the source face, or the side-zero tag on `yp`. -/
theorem repair_face_yp (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ (d = yp ∧ ∃ ℓ0, ℓ = ℓ0 ++ "#side0") := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h with hd
    · obtain ⟨ℓ0, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨hd, ℓ0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

theorem recv_face_ne_yp : (turn 2).symm (outputDir (0 + 2)).opposite ≠ yp := by decide

/-- No frame-zero PROBE station carries the seam spelling on the frame-two receiving face. -/
theorem station_no {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (s : Fin 4) (p : Bool) (h : y ((turn 2).symm (outputDir (s + 2)).opposite) = some (X s p)) :
    False := by
  obtain ⟨a, -, rfl⟩ := Tile.Construction.Probe.Receivers.station_typed hy
  rcases repair_face_yp _ _ _ h with h' | ⟨hd, ℓ0, hℓ⟩
  · obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp h'
    exact X_not_closed s p (hl ▸ Tile.Construction.Probe.Receivers.probe_closed l)
  · have hs := X_side0 hℓ
    subst hs
    exact recv_face_ne_yp hd

/-- No retained PROBE reset role carries the seam spelling. -/
theorem reset_no {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.resetFamily.stock)
    {d : Direction 3} (s : Fin 4) (p : Bool) (h : y d = some (X s p)) : False := by
  obtain ⟨r, -, -, g, -, hg⟩ := Tile.Construction.Probe.Receivers.reset_pull hy h
  exact X_not_closed s p (hg ▸ Tile.Construction.Probe.Receivers.reset_closed g)

theorem launch_no (s : Fin 4) (p : Bool) (l : Label) : X s p ≠ labelSpell l := by
  intro h
  exact X_not_closed s p (h ▸ Tile.Construction.Probe.Receivers.probe_closed l)

/-! ## 5. The U5 and U* receivers -/

set_option linter.constructorNameAsVariable false in
/-- **The U5 receiver of the terminal seam key is the apex head.** -/
theorem seam_receiver (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hD : x (outputDir (s + 2)).opposite = some (seamLabel s p)) :
    x = Tile.Construction.FrameZero.ApexSeamRepair.apexHead s p := by
  obtain ⟨k, hk⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  have hk' : x ∈ (installed (Inv.family k)).stock := hk
  by_cases ho : Owner k
  · rcases mem_installed_cases hk' with ⟨hold, -⟩ | ⟨j'', q, hj'', rfl, -⟩
    · cases k with
      | z10b j' =>
        exfalso
        rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock] at hold
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
        obtain ⟨rfl, hy2⟩ := frame_two Tile.Construction.FrameZero.ProbeTailOwnBase.classShaped_base
            hy hD
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem _ (X s p) (X_cls s p) y
            (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hy2⟩) with h | h | ⟨-, -, hl⟩
        · exact station_no h s p hy2
        · exact reset_no h s p hy2
        · exact launch_no s p _ hl
      | q6e j' =>
        exfalso
        rw [Tile.Construction.Probe.TailOwnPlatform.q6e_stock] at hold
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
        obtain ⟨rfl, hy2⟩ :=
            frame_two (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e P5Cls) hy hD
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem _ (X s p) (X_cls s p) y
            (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hy2⟩) with h | h | ⟨-, -, hl⟩
        · exact station_no h s p hy2
        · exact reset_no h s p hy2
        · exact launch_no s p _ hl
      | race55 j' =>
        by_cases hj : j' = 2
        · subst hj
          exact race55_two s p hold hD
        · exact (race55_other j' hj s p hold _ hD).elim
      | f j' => exact absurd hD (Tile.Construction.Family.FSide.seam_absent j' s p x hk _)
      | _ => exact (ho : False).elim
    · exact absurd hD
        (Tile.Construction.Family.ProbeTailCensusSeamTransfer.seamFork_apex_receiving_ne j'' q s p
        hj'')
  · exact absurd hD
      (Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k ho _
          (Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn s p) x hk _)

/-- **The whole-U* receiver of the terminal port of a PROBE station is the apex head.** -/
theorem star_seam_receiver (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock)
    (hD : u (outputDir j).opposite = some (seamLabel (j + 2) q)) :
    u = Tile.Construction.FrameZero.ApexSeamRepair.apexHead (j + 2) q := by
  have hy0 : stile j a (outputDir j) = some (Tile.Construction.Frames.Frozen.label 2
      (X (j + 2) q)) := by
    rw [terminal_stile j ha hq, seamFork_output]
    rfl
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨hold, _⟩ | hnew
  · apply seam_receiver (j + 2) q hold
    rw [side_add]
    exact hD
  · exact absurd hD (Tile.Construction.Prefix.WorkingResetContact.N_no_head (X_head (j + 2) q) 2
      (stile j a)
      (Tile.Construction.Probe.Receivers.stile_mem_U5 j ha) (outputDir j) hy0 u hnew _)

/-! ## 6. The PROBE station law with the RACE55 apex child -/

theorem apex_input (j : Fin 4) :
    (turn j yp).opposite =
      Tile.Construction.Race.Labels.theta 2 (j + 2) (Tile.Construction.Orientation.RaceRet.din
          (.apex false 0)) := by
  revert j
  decide

theorem apex_input' (j : Fin 4) (q : Bool) :
    (turn j yp).opposite =
      Tile.Construction.Race.Labels.theta 2 (j + 2) (Tile.Construction.Orientation.RaceRet.din
          (.apex q 0)) :=
  apex_input j

/-- **Station sources, full law**: every positive contact of a PROBE station source with a U*
tile is on its input, or the partner is a PROBE source whose input is the opposite face, or the
partner is the RACE55 apex source (of `Tile.Construction.Orientation.RaceRet`) whose input is the
opposite face (the terminal port). -/
theorem station_case_full (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Probe.tileRaw (.station j a ha)) u e) :
    e = Tile.Construction.Orientation.Probe.input (.station j a ha) ∨
      (∃ s' : Tile.Construction.Orientation.Probe.Src, Tile.Construction.Orientation.Probe.tileRaw
          s' = u ∧
        e.opposite = Tile.Construction.Orientation.Probe.input s') ∨
      ∃ s' : Tile.Construction.Orientation.RaceRet.Src,
          Tile.Construction.Orientation.RaceRet.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.RaceRet.input s' := by
  rcases Tile.Construction.Orientation.Probe.station_case j a ha u e hu hpos with h | ⟨q, hq, rfl⟩
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right
    right
    obtain ⟨g, hxg, hug⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    have hs : stile j a (outputDir j) = some (seamLabel (j + 2) q) := by
      rw [terminal_stile j ha hq]
      exact seamFork_output j q
    have hg : g = seamLabel (j + 2) q := Option.some.inj (hxg.symm.trans hs)
    subst hg
    have hu' := star_seam_receiver j ha hq hu hug
    subst hu'
    exact ⟨.race 2 (j + 2) (.apex q 0) (Tile.Construction.Orientation.RaceRet.serial_apex q 0) hu,
        rfl,
      apex_input' j q⟩

end Tile.Construction.Probe.Terminal

#print axioms Tile.Construction.Probe.Terminal.terminal_stile
#print axioms Tile.Construction.Probe.Terminal.spell_rt_inj
#print axioms Tile.Construction.Probe.Terminal.race55_two
#print axioms Tile.Construction.Probe.Terminal.seam_receiver
#print axioms Tile.Construction.Probe.Terminal.star_seam_receiver
#print axioms Tile.Construction.Probe.Terminal.station_case_full
