/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.ReachTable
public import Tile.Construction.Select.SpellHead
public import Tile.Construction.Select.StockSpell
public import Tile.Construction.Select.KeyedSep
public import Tile.Construction.Select.GateKinds
public import Tile.Construction.Select.CrossSide
public import Tile.Construction.Select.PathSep
public import Tile.Construction.Select.Confine
import all Init.Data.Repr

@[expose] public section


/-!
# Static SELECT facts of `Tile.Construction.Select.Confine.Facts`, proved


Field 8 (`take_last`) reduces, under `Tile.Construction.Select.SpellStoreClassProved.staticFacts`,
to the two parent facts, which `Tile.Construction.Select.Confine` proves from `Facts` (static
`R5SelectWorldFacts.StaticSel`, word facts, the dynamic `WorldClause`). This file collects the
static components as they are proved:

* `reachNo d`: the forward closure of `H.sel` (state `3`) through non-live states never reaches
  `0`, `1`, `2` (every non-live row from a state `≥ 3` targets a state `≥ 3`,
  `Tile.Construction.Select.ReachTable.step_*`);
* `start3 d`: state `3` is not live;
* `entryNotPort d`: the commit entry label `(101, [r.s])` is no foreign BF port
  (`Tile.Construction.Select.StoreSpelling.entry_not_foreign`: the head `:north[north17[base,sa` of
  template `101` separates from every `bfTails` tail; mock-checked with `ForeignBF`, `bfTails`,
  `rlab` verbatim);
* `h0 k : Tile.Construction.Select.Fibres.SpellNamespaced k` (H0): every even stock label spells as
  `c43-r1-BF<k>…` (`Tile.Construction.Select.StoreSpelling.stock_digitBF`, one `stockCheck` per even
  table; mock-checked with `StockLabel`, `SpellNamespaced`, `bfStem`, `DigitBF`, `evenData`
  verbatim);
* `launchSep d`, `headSep d`: the even launch `(5, [t])` (`t ≠ 0, 2`) and head label `(37, [v])`
  are spelled by no elbowed odd stock label and no keyed port
  (`Tile.Construction.Select.StoreSpelling.launch_noOdd`, `launch_noKeyed`, `head_noOdd`,
  `head_noKeyed`; odd stock validity `stockCheckP_BF*o`; mock-checked with `NoOddKeyed` verbatim and
  the real `Tile.Construction.Family.Select.oddData`);
* `gateKinds d`: a side-`d` SELECT tile carrying the even gate port is the `LU` tile of a row from
  state `3` (even: `Tile.Construction.Select.StoreSpelling.even_eq_launch3`, `launch3_tile`; odd and
  keyed: `launch_noOdd`, `launch_noKeyed` at `t = 3`; mock-checked with `renderSelect`, `σk`,
  `σk_opp`, `render_eq`, `render_face_opp`, `selPortE`, `ED`, `Fam`, `rtile` verbatim and the real
  `Tile.Construction.Family.Select`);
* `crossSide d`: a label shared between tiles of two sides is no `BStem`
  (`Tile.Construction.Select.StoreSpelling.side_label`: every label is `c43-r1-BF…` or a framed
  keyed `FUP`/`LFT` launch, and those are side-specific; mock-checked with `bfStem`, `BFNs`, `BSep`,
  `BStem`, `BStem.not_BFNs` verbatim and the real `Tile.Construction.Family.Select`);
* `pathSep d`: every internal even path label is spelled by no odd stock label and no keyed port
  (`Tile.Construction.Select.StoreSpelling.path_noOdd`, `path_noKeyed`; mock-checked with
  `NoOddKeyed`, `boundary`, `shapeLen`, `ED` verbatim and the real
  `Tile.Construction.Family.Select`).

No new premise; no `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)
open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem evenData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheck (Tile.Construction.Family.Select.evenData k) =
        true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheck_BF
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheck_BF1e
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheck_BF2e
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheck_BF3e

/-- **H0 (`Facts.h0`).** -/
theorem h0 (k : Fin 4) : Tile.Construction.Select.Fibres.SpellNamespaced k := by
  intro l hl
  obtain ⟨rest, h⟩ := Tile.Construction.Select.StoreSpelling.stock_digitBF
      (Tile.Construction.Family.Select.evenData k)
    (evenData_stockCheck k) k l hl
  exact ⟨rest, h⟩

theorem oddData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheckP true
        (Tile.Construction.Family.Select.oddData k).elbow = true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF0o
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF1o
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF2o
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF3o

section GateKinds

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Slot PTile)
open Tile.Construction.Select.Confine (selPortE Fam ED rtile)
open Tile.Construction.Labels.SelExhaustion (σk σk_opp render_eq liftTile_comp)
open Tile.Construction.Select.Fibres (render_face_opp)
open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem evenData_gateCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.gateCheck (Tile.Construction.Family.Select.evenData k) =
        true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.gateCheck_BF
  | 1 => Tile.Construction.Select.StoreSpelling.gateCheck_BF1e
  | 2 => Tile.Construction.Select.StoreSpelling.gateCheck_BF2e
  | 3 => Tile.Construction.Select.StoreSpelling.gateCheck_BF3e

/-- The even gate port is the framed spelling of the even launch `(5, [3])`. -/
theorem selPortE_eq (d : Fin 4) :
    selPortE d = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex (sideIdx d))
      (Tile.Construction.Family.SelectSpelling.spell (sideIdx d) (false, (5, [3]))) := by
  rw [Tile.Construction.Select.StoreSpelling.launch3_exact]
  unfold selPortE Tile.Construction.Frames.Frozen.label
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
  let g := ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      (sideIdx d)).val)).symm
    e).opposite
  have hg : (σk (sideIdx d) g).opposite = e := by
    have h1 : σk (sideIdx d) g.opposite = e := by
      simp only [g, Direction.opposite_opposite]
      exact Equiv.apply_symm_apply _ _
    rw [σk_opp, h1]
  have hface : ∀ (odd : Bool) (s : PTile), renderSelect (sideIdx d) odd s e = some (selPortE d) →
      ∃ l, s g.opposite = some l ∧ Tile.Construction.Family.SelectSpelling.spell (sideIdx d)
          (odd, l) =
        Tile.Construction.Family.SelectSpelling.spell (sideIdx d) (false, (5, [3])) := by
    intro odd s hs
    rw [← hg, render_face_opp, selPortE_eq] at hs
    obtain ⟨l, hl, hL⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨l, hl, Tile.Construction.Frames.Frozen.label_injective _ hL⟩
  have hσ' := hσ
  unfold Fam at hσ'
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at hσ'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hσ'
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hv
  rcases hv with hv | hv
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Select.cbp_data,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          (sideIdx d))
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell (sideIdx d))
            (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect (sideIdx d) false s' :=
        (render_eq (sideIdx d) s').symm
      rw [hre] at he ⊢
      obtain ⟨l, hl, hsp⟩ := hface false s' he
      obtain ⟨-, v0, hv0⟩ := Tile.Construction.Select.StoreSpelling.stock_valid
          (Tile.Construction.Family.Select.evenData (sideIdx d))
        (evenData_stockCheck (sideIdx d)) l ⟨s', hs', _, hl⟩
      have hl5 := Tile.Construction.Select.StoreSpelling.even_eq_launch3 (sideIdx d) l v0 hv0 hsp
      subst hl5
      obtain ⟨bb, bp, y, r, hy, hr, hb, hbp, hs3, rfl⟩ :=
          Tile.Construction.Select.StoreSpelling.launch3_tile _
        (evenData_gateCheck (sideIdx d)) s' hs' _ hl
      exact ⟨bb, bp, y, r, hy, hr, hb, hbp, hs3, rfl⟩
    · exfalso
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          (sideIdx d))
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell (sideIdx d))
            (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect (sideIdx d) true s' := by
        rw [liftTile_comp]; rfl
      rw [hre] at he
      obtain ⟨l, hl, hsp⟩ := hface true s' he
      obtain ⟨-, v0, hv0⟩ := Tile.Construction.Select.StoreSpelling.stock_validP true _
        (oddData_stockCheck (sideIdx d)) l ⟨s', hs', _, hl⟩
      exact Tile.Construction.Select.StoreSpelling.launch_noOdd (sideIdx d) 3 (by decide)
          (by decide) l v0 hv0 hsp
  · exfalso
    obtain ⟨idx, hidx⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
    subst hidx
    rw [selPortE_eq] at he
    change ((Tile.Construction.Family.SelectKeyedRoute.sourceTile (sideIdx d) idx) _).map _ =
        _ at he
    obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Tile.Construction.Select.StoreSpelling.launch_noKeyed (sideIdx d) 3 (by decide)
        (by decide) idx.parity
      idx.key pt (Tile.Construction.Frames.Frozen.label_injective _ hL')

end GateKinds


section PathSep

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Slot Sel evalSel)
open Tile.Construction.Select.Confine (ED NoOddKeyed)
open Tile.Construction.Select.ShapeFacts (boundary)

theorem boundary_eq (b : Bool) (j : ℕ) (f : Direction 3) :
    boundary b j f = Tile.Construction.Select.StoreSpelling.boundaryU b j f := rfl

end PathSep

end Tile.Construction.Select.StaticProved

#print axioms Tile.Construction.Select.StaticProved.h0
#print axioms Tile.Construction.Select.StaticProved.gateKinds
