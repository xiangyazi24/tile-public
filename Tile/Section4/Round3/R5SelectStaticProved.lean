/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectReachTable
public import Tile.Section4.U4.SelectSpellHead
public import Tile.Section4.U4.SelectStockSpell
public import Tile.Section4.U4.SelectKeyedSep
public import Tile.Section4.U4.SelectGateKinds
public import Tile.Section4.U4.SelectCrossSide
public import Tile.Section4.U4.SelectPathSep
public import Tile.Section4.Round3.R5SelectConfine
import all Init.Data.Repr

@[expose] public section


/-!
# Static SELECT facts of `R5SelectConfine.Facts`, proved


Field 8 (`take_last`) reduces, under `R5SpellStoreClassProved.staticFacts`, to the two parent
facts, which `R5SelectConfine` proves from `Facts` (static `R5SelectWorldFacts.StaticSel`, word
facts, the dynamic `WorldClause`). This file collects the static components as they are proved:

* `reachNo d`: the forward closure of `H.sel` (state `3`) through non-live states never reaches
  `0`, `1`, `2` (every non-live row from a state `≥ 3` targets a state `≥ 3`,
  `SelectReachTable.step_*`);
* `start3 d`: state `3` is not live;
* `entryNotPort d`: the commit entry label `(101, [r.s])` is no foreign BF port
  (`SelectStoreSpelling.entry_not_foreign`: the head `:north[north17[base,sa` of template `101`
  separates from every `bfTails` tail; mock-checked with `ForeignBF`, `bfTails`, `rlab` verbatim);
* `h0 k : R5SelectFibres.SpellNamespaced k` (H0): every even stock label spells as
  `c43-r1-BF<k>…` (`SelectStoreSpelling.stock_digitBF`, one `stockCheck` per even table;
  mock-checked with `StockLabel`, `SpellNamespaced`, `bfStem`, `DigitBF`, `evenData` verbatim);
* `launchSep d`, `headSep d`: the even launch `(5, [t])` (`t ≠ 0, 2`) and head label `(37, [v])`
  are spelled by no elbowed odd stock label and no keyed port (`SelectStoreSpelling.launch_noOdd`,
  `launch_noKeyed`, `head_noOdd`, `head_noKeyed`; odd stock validity `stockCheckP_BF*o`;
  mock-checked with `NoOddKeyed` verbatim and the real `FamilySelect.oddData`);
* `gateKinds d`: a side-`d` SELECT tile carrying the even gate port is the `LU` tile of a row from
  state `3` (even: `SelectStoreSpelling.even_eq_launch3`, `launch3_tile`; odd and keyed:
  `launch_noOdd`, `launch_noKeyed` at `t = 3`; mock-checked with `renderSelect`, `σk`, `σk_opp`,
  `render_eq`, `render_face_opp`, `selPortE`, `ED`, `Fam`, `rtile` verbatim and the real
  `FamilySelect`);
* `crossSide d`: a label shared between tiles of two sides is no `BStem`
  (`SelectStoreSpelling.side_label`: every label is `c43-r1-BF…` or a framed keyed `FUP`/`LFT`
  launch, and those are side-specific; mock-checked with `bfStem`, `BFNs`, `BSep`, `BStem`,
  `BStem.not_BFNs` verbatim and the real `FamilySelect`);
* `pathSep d`: every internal even path label is spelled by no odd stock label and no keyed port
  (`SelectStoreSpelling.path_noOdd`, `path_noKeyed`; mock-checked with `NoOddKeyed`, `boundary`,
  `shapeLen`, `ED` verbatim and the real `FamilySelect`).

No new premise; no `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectStaticProved

open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Data Row)
open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)

theorem evenData_step (k : Fin 4) : SelectReachTable.StepGeThree (FamilySelect.evenData k) :=
  match k with
  | 0 => SelectReachTable.step_BF
  | 1 => SelectReachTable.step_BF1e
  | 2 => SelectReachTable.step_BF2e
  | 3 => SelectReachTable.step_BF3e

theorem evenData_start (k : Fin 4) : 4 ≤ (FamilySelect.evenData k).keyOf 3 :=
  match k with
  | 0 => SelectReachTable.keyOf_three_BF
  | 1 => SelectReachTable.keyOf_three_BF1e
  | 2 => SelectReachTable.keyOf_three_BF2e
  | 3 => SelectReachTable.keyOf_three_BF3e

theorem reach_ge_three {D : Data} (h : SelectReachTable.StepGeThree D) {s : ℕ}
    (hr : R5SelectConfine.Reach D s) : 3 ≤ s := by
  induction hr with
  | start => exact Nat.le_refl 3
  | step r hr _ hk ih => exact SelectReachTable.row_ge_three h r hr ih hk

/-- **`Facts.reachNo`.** -/
theorem reachNo (d : Fin 4) :
    ∀ s, R5SelectConfine.Reach (R5SelectConfine.ED d) s → s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 := by
  intro s hs
  have := reach_ge_three (evenData_step (sideIdx d)) hs
  omega

/-- **`Facts.start3`.** -/
theorem start3 (d : Fin 4) : 4 ≤ (R5SelectConfine.ED d).keyOf 3 :=
  evenData_start (sideIdx d)

/-- **`Facts.entryNotPort`.** -/
theorem entryNotPort (d : Fin 4) : ∀ r ∈ (R5SelectConfine.ED d).rows,
    ¬ R5BFNamespaceCensus.ForeignBF
      (R5SelExhaustion.σk (sideIdx d) PassDriverSelect.xp).opposite
      (R5SelectFibres.rlab (sideIdx d) (101, [r.s])) := by
  intro r _
  rintro ⟨d', k, T, hT, heq, -⟩
  exact SelectStoreSpelling.entry_not_foreign (sideIdx d) r.s
    (CBPElbow.cbpFrameIndex (sideIdx d)) d' k T hT heq

theorem evenData_stockCheck (k : Fin 4) :
    SelectStoreSpelling.stockCheck (FamilySelect.evenData k) = true :=
  match k with
  | 0 => SelectStoreSpelling.stockCheck_BF
  | 1 => SelectStoreSpelling.stockCheck_BF1e
  | 2 => SelectStoreSpelling.stockCheck_BF2e
  | 3 => SelectStoreSpelling.stockCheck_BF3e

/-- **H0 (`Facts.h0`).** -/
theorem h0 (k : Fin 4) : R5SelectFibres.SpellNamespaced k := by
  intro l hl
  obtain ⟨rest, h⟩ := SelectStoreSpelling.stock_digitBF (FamilySelect.evenData k)
    (evenData_stockCheck k) k l hl
  exact ⟨rest, h⟩

theorem oddData_stockCheck (k : Fin 4) :
    SelectStoreSpelling.stockCheckP true (FamilySelect.oddData k).elbow = true :=
  match k with
  | 0 => SelectStoreSpelling.stockCheckP_BF0o
  | 1 => SelectStoreSpelling.stockCheckP_BF1o
  | 2 => SelectStoreSpelling.stockCheckP_BF2o
  | 3 => SelectStoreSpelling.stockCheckP_BF3o

/-- **`Facts.launchSep`.** -/
theorem launchSep (d : Fin 4) : ∀ t : ℕ, t ≠ 0 → t ≠ 2 →
    R5SelectConfine.NoOddKeyed (sideIdx d) PassDriverSelect.zp (5, [t]) :=
  fun t h0 h2 =>
    ⟨fun s' hs' l' hl' => by
      obtain ⟨-, v, hv⟩ := SelectStoreSpelling.stock_validP true _
        (oddData_stockCheck (sideIdx d)) l' ⟨s', hs', _, hl'⟩
      exact SelectStoreSpelling.launch_noOdd (sideIdx d) t h0 h2 l' v hv,
    fun parity key p => SelectStoreSpelling.launch_noKeyed (sideIdx d) t h0 h2 parity key p⟩

/-- **`Facts.headSep`.** -/
theorem headSep (d : Fin 4) : ∀ v : ℕ,
    R5SelectConfine.NoOddKeyed (sideIdx d) PassDriverSelect.yp (37, [v]) :=
  fun w =>
    ⟨fun s' hs' l' hl' => by
      obtain ⟨-, v, hv⟩ := SelectStoreSpelling.stock_validP true _
        (oddData_stockCheck (sideIdx d)) l' ⟨s', hs', _, hl'⟩
      exact SelectStoreSpelling.head_noOdd (sideIdx d) w l' v hv,
    fun parity key p => SelectStoreSpelling.head_noKeyed (sideIdx d) w parity key p⟩

section GateKinds

open Tile.ATAM Tile.Geometry
open PassDriverSelect (Slot PTile)
open R5SelectConfine (selPortE Fam ED rtile)
open R5SelExhaustion (σk σk_opp render_eq liftTile_comp)
open R5SelectFibres (render_face_opp)
open R5NativeSelectClassifier (renderSelect)

theorem evenData_gateCheck (k : Fin 4) :
    SelectStoreSpelling.gateCheck (FamilySelect.evenData k) = true :=
  match k with
  | 0 => SelectStoreSpelling.gateCheck_BF
  | 1 => SelectStoreSpelling.gateCheck_BF1e
  | 2 => SelectStoreSpelling.gateCheck_BF2e
  | 3 => SelectStoreSpelling.gateCheck_BF3e

/-- The even gate port is the framed spelling of the even launch `(5, [3])`. -/
theorem selPortE_eq (d : Fin 4) :
    selPortE d = FrozenFrames.label (CBPElbow.cbpFrameIndex (sideIdx d))
      (FamilySelectSpelling.spell (sideIdx d) (false, (5, [3]))) := by
  rw [SelectStoreSpelling.launch3_exact]
  unfold selPortE FrozenFrames.label
  match d with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

/-- **`Facts.gateKinds`.** -/
theorem gateKinds (d : Fin 4) : ∀ σ ∈ Fam d, ∀ e : Direction 3, σ e = some (selPortE d) →
    ∃ (bb bp : Bool) (y : Slot) (r : Row), ((ED d).slots bb bp)[0]? = some y ∧
      r ∈ (ED d).rows ∧ r.b = bb ∧ r.bp = bp ∧ r.s = 3 ∧ σ = rtile d y r := by
  intro σ hσ e he
  let g := ((FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex (sideIdx d)).val)).symm
    e).opposite
  have hg : (σk (sideIdx d) g).opposite = e := by
    have h1 : σk (sideIdx d) g.opposite = e := by
      simp only [g, Direction.opposite_opposite]
      exact Equiv.apply_symm_apply _ _
    rw [σk_opp, h1]
  have hface : ∀ (odd : Bool) (s : PTile), renderSelect (sideIdx d) odd s e = some (selPortE d) →
      ∃ l, s g.opposite = some l ∧ FamilySelectSpelling.spell (sideIdx d) (odd, l) =
        FamilySelectSpelling.spell (sideIdx d) (false, (5, [3])) := by
    intro odd s hs
    rw [← hg, render_face_opp, selPortE_eq] at hs
    obtain ⟨l, hl, hL⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨l, hl, FrozenFrames.label_injective _ hL⟩
  have hσ' := hσ
  unfold Fam at hσ'
  rw [FamilySelect.stock_physicalFamily] at hσ'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hσ'
  rw [FamilySelect.stringFamily, Family.stock_union, Finset.mem_union] at hv
  rcases hv with hv | hv
  · rw [FamilySelect.stationStringFamily, Family.stock_lift, FamilySelect.cbp_data,
      CBPElbow.stock_cbpFamily] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex (sideIdx d))
          (GlueLift.liftTile (FamilySelectSpelling.spell (sideIdx d))
            (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect (sideIdx d) false s' :=
        (render_eq (sideIdx d) s').symm
      rw [hre] at he ⊢
      obtain ⟨l, hl, hsp⟩ := hface false s' he
      obtain ⟨-, v0, hv0⟩ := SelectStoreSpelling.stock_valid (FamilySelect.evenData (sideIdx d))
        (evenData_stockCheck (sideIdx d)) l ⟨s', hs', _, hl⟩
      have hl5 := SelectStoreSpelling.even_eq_launch3 (sideIdx d) l v0 hv0 hsp
      subst hl5
      obtain ⟨bb, bp, y, r, hy, hr, hb, hbp, hs3, rfl⟩ := SelectStoreSpelling.launch3_tile _
        (evenData_gateCheck (sideIdx d)) s' hs' _ hl
      exact ⟨bb, bp, y, r, hy, hr, hb, hbp, hs3, rfl⟩
    · exfalso
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex (sideIdx d))
          (GlueLift.liftTile (FamilySelectSpelling.spell (sideIdx d))
            (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect (sideIdx d) true s' := by
        rw [liftTile_comp]; rfl
      rw [hre] at he
      obtain ⟨l, hl, hsp⟩ := hface true s' he
      obtain ⟨-, v0, hv0⟩ := SelectStoreSpelling.stock_validP true _
        (oddData_stockCheck (sideIdx d)) l ⟨s', hs', _, hl⟩
      exact SelectStoreSpelling.launch_noOdd (sideIdx d) 3 (by decide) (by decide) l v0 hv0 hsp
  · exfalso
    obtain ⟨idx, hidx⟩ := Family.mem_stock.mp hv
    subst hidx
    rw [selPortE_eq] at he
    change ((FamilySelectKeyedRouteStructural.sourceTile (sideIdx d) idx) _).map _ = _ at he
    obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact SelectStoreSpelling.launch_noKeyed (sideIdx d) 3 (by decide) (by decide) idx.parity
      idx.key pt (FrozenFrames.label_injective _ hL')

end GateKinds


section PathSep

open Tile.ATAM Tile.Geometry
open PassDriverSelect (Slot Sel evalSel)
open R5SelectConfine (ED NoOddKeyed)
open R5SelectShapeFacts (boundary)

theorem evenData_intCheck (k : Fin 4) :
    SelectStoreSpelling.intCheck (FamilySelect.evenData k) = true :=
  match k with
  | 0 => SelectStoreSpelling.intCheck_BF
  | 1 => SelectStoreSpelling.intCheck_BF1e
  | 2 => SelectStoreSpelling.intCheck_BF2e
  | 3 => SelectStoreSpelling.intCheck_BF3e

theorem boundary_eq (b : Bool) (j : ℕ) (f : Direction 3) :
    boundary b j f = SelectStoreSpelling.boundaryU b j f := rfl

/-- **`Facts.pathSep`.** -/
theorem pathSep (d : Fin 4) : ∀ (bb bp : Bool) (j : ℕ) (y : Slot) (f : Direction 3) (c : ℕ)
    (A : List Sel),
    ((ED d).slots bb bp)[j]? = some y → y.2.1.face f = some (c, A) → boundary bb j f = false →
    ∀ r ∈ (ED d).rows, r.b = bb → r.bp = bp →
      NoOddKeyed (sideIdx d) f (c, A.map (evalSel (ED d).keyOf r)) := by
  intro bb bp j y f c A hy hf hb r hr hrb hrbp
  have hc := SelectStoreSpelling.int_class _ (evenData_intCheck (sideIdx d)) bb bp j y f c A hy hf
    (by rw [← boundary_eq]; exact hb)
  have hst : (ED d).tile y.2.1 r ∈ (ED d).stock := by
    unfold Data.stock
    rw [List.mem_toFinset, List.mem_append, List.mem_flatMap]
    left
    refine ⟨r, hr, ?_⟩
    unfold Data.stationTiles
    rw [hrb, hrbp]
    exact List.mem_map.mpr ⟨y, List.mem_of_getElem? hy, rfl⟩
  have hface : (ED d).tile y.2.1 r f = some (c, A.map (evalSel (ED d).keyOf r)) := by
    unfold Data.tile
    rw [hf]
    rfl
  obtain ⟨-, v, hv⟩ := SelectStoreSpelling.stock_valid _ (evenData_stockCheck (sideIdx d)) _
    ⟨_, hst, f, hface⟩
  exact ⟨fun s' hs' l' hl' => by
      obtain ⟨-, v', hv'⟩ := SelectStoreSpelling.stock_validP true _
        (oddData_stockCheck (sideIdx d)) l' ⟨s', hs', _, hl'⟩
      exact SelectStoreSpelling.path_noOdd (sideIdx d) _ hc v hv l' v' hv',
    fun parity key p => SelectStoreSpelling.path_noKeyed (sideIdx d) _ hc v hv parity key p⟩

end PathSep

end Tile.Section4.Round3.R5SelectStaticProved

#print axioms Tile.Section4.Round3.R5SelectStaticProved.reachNo
#print axioms Tile.Section4.Round3.R5SelectStaticProved.start3
#print axioms Tile.Section4.Round3.R5SelectStaticProved.entryNotPort
#print axioms Tile.Section4.Round3.R5SelectStaticProved.h0
#print axioms Tile.Section4.Round3.R5SelectStaticProved.launchSep
#print axioms Tile.Section4.Round3.R5SelectStaticProved.headSep
#print axioms Tile.Section4.Round3.R5SelectStaticProved.gateKinds
#print axioms Tile.Section4.Round3.R5SelectStaticProved.pathSep
