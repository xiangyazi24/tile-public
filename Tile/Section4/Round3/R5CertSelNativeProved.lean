/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SelExhaustion
import Tile.Section4.Round3.R5NativeWritersSound
import Tile.Section4.Round3.R5SeedInputsNative
import Tile.Section4.Round3.R5SelectSpellInjProved
import Tile.Section4.Round3.R5CodebookPremisesProved
import Tile.Section4.U4.FanStructuralOpenFaces

/-!
# The native SELECT certificate `CertSel` is inhabited (receiver image law, even renderer)

`R5FamNativeSelect.ArgsD` carries `cert : CertSel T S₀ f (sigSel d) D.simulator X`, the receiver
image law of the pinned even renderer `renderSelect (sideIdx d) false`.  `R5SelExhaustion`
reduces the certificate (at the largest admissible exception set `X0`, source system `srcSys`)
to five facts `H0`–`H4` on the labels of the checked template faces (`pinnedCert_installed`).
This file proves them for the four even tables `tab k` and assembles

* `certSel_installed k` :
  `CertSel (tab k) (srcSys (tab k)) (renderSelect k false) (σk k) U (X0 (tab k))`
  for every temperature-one system `U` on the installed stock;
* `exhaustEven_proved D d` : `R5WinnerArgs.ExhaustEven D d` at every code data `D`, hence at
  the native data `nD code hcode hseed scalePred decoder` (`exhaustEven_native`);
* `argsOfWord D d w` : a pinned `ArgsD D` from any word datum (`R5WinnerArgs.mkArgs`).

## The checked faces (template geometry)

`Checked T t e` says `t` is a template tile of some slot `x` and the `e`-neighbour of `x` is
neither the parent cell `(-1,1,0)` nor a carried guard.  `faceCheck` (one Boolean pass over the
four shapes) classifies every such face: the class is internal (`intClasses`), or it is the
fork's head face `(37, [key])` on `+y`, or the fork's launch face `(5, [t])` on `+z`.
`optCheck` says every target state is `≥ 4` (no row targets the keyed stations `H.al`, `H.out`,
`H.pa`, `H.sel`), so the launch labels are separated from every odd, keyed and foreign port.

## `H1`: exact injectivity from canonical injectivity

`R5SelectSpellInjProved.h1` gives the same values and the same class up to the three duplicate
template pairs `226≡277`, `233≡284`, `234≡285`.  `classCheck` shows the left members occur
only
in the read-one shape with written bit `0`, the right members only in the read-one shape with
written bit `1`, always with value `[s]`, and never on an extra.  A cross-duplicate pair would
need one state with both read-one options; `readOneCheck` says every state has exactly one.

## `H4`: no non-SELECT tile receives a checked label

The census `bf_census` only says such a label would be a foreign BF port, and the FAN
`H.out` reader-start port `ln[e,e:kH.out,0]` *is* the spelling of the checked label `(4, [1])`
(`LU(1)`'s `+x` face).  So `H4` is proved with the concrete foreign predicate "some non-CBP
tile carries the label on that face" (`FBc`): gate families carry BF labels on `+z` only
(`bgate_dir`, …), the FAN-owned stock never carries `.bfReaderStart`
(`FanStructuralOpenFaces.station_face_private_or_entry`, and a walk of the route roles), and
every other BF port differs from every checked label by a literal head or field
(`checked_tail`).  Note that `R5WinnerArgs2.EvenSelTables.H4` (stated through `ForeignBF`) is
false at that label, so `EvenSelTables k` is uninhabited; this file does not go through it.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the fixed shapes, option tables,
template heads and short literals; no evaluation over the generated stock.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.U4.FamilySelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames
  stationStateNames stationPositiveQOrder)
open Tile.Section4.U4.SelectStoreSpelling
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (StateName)
open Tile.Section4.Round3.R5SelectFibres (StockLabel)
open Tile.Section4.Round3.R5SelectCertNative (Checked X0 SelExhaustion exhaustion_of_certSel)
open Tile.Section4.Round3.R5SelExhaustion (CL tab oddD σk σk_opp pinnedCert_installed DigitBF)
open Tile.Section4.Round3.R5BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)
open Tile.Section4.Round3.R5NativeSelectClassifier (renderSelect)
open Tile.Section4.Round3.R5SelectCertSel (CertSel)

/-! ## 1. The table checks -/

section Checks

/-- The four shapes. -/
def shapes4 : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_shapes4 (b bp : Bool) : (b, bp) ∈ shapes4 := by
  cases b <;> cases bp <;> decide

/-- The six duplicate template classes (`R5SelectFibres.canon`). -/
def dupList : List ℕ := [226, 277, 233, 284, 234, 285]

/-- The written bit of the read-one shape carrying a duplicate class. -/
def dupBp (c : ℕ) : Bool := decide (c = 277 ∨ c = 284 ∨ c = 285)

/-- **One checked face**: exempt (parent or read guard), internal, the fork head face, or the
fork launch face. -/
def faceOK (b : Bool) (x : Slot) (e : Direction 3) : Bool :=
  match x.2.1.face e with
  | none => true
  | some (c, A) =>
      decide (nbr x.1 e = pos (-1) 1 0) || decide (nbr x.1 e = Data.readGuard b) ||
      decide (c ∈ intClasses) ||
      (decide (c = 37) && decide (A = [Sel.key]) && decide (e = yp)) ||
      (decide (c = 5) && decide (A = [Sel.t]) && decide (e = zp))

/-- `faceOK` on every face of every slot of the four shapes. -/
def faceCheck (D : Data) : Bool :=
  shapes4.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun e =>
    faceOK bb.1 x e

/-- **The class constraints**: a duplicate class sits in the read-one shape of its written bit
with value `[s]`; class `4` never sits on `-z`. -/
def classOK (b bp : Bool) (κ : Kind) (e : Direction 3) : Bool :=
  match κ.face e with
  | none => true
  | some (c, A) =>
      (!(decide (c ∈ dupList)) || (b && decide (bp = dupBp c) && decide (A = [Sel.s]))) &&
      (decide (c ≠ 4) || decide (e ≠ zm))

/-- No extra carries a duplicate class. -/
def extraOK (v : PTile) (e : Direction 3) : Bool :=
  match v e with
  | none => true
  | some (c, _) => !(decide (c ∈ dupList))

def classCheck (D : Data) : Bool :=
  (shapes4.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun e =>
    classOK bb.1 bb.2 x.2.1 e) &&
  (D.extras.all fun v => (directions 3).all fun e => extraOK v e)

/-- Every target state is `≥ 4`. -/
def optCheck (D : Data) : Bool := D.optTable.all fun l => l.all fun o => decide (4 ≤ o.2)

/-- Every read-one entry of the option table has exactly one option. -/
def readOneCheck (D : Data) : Bool :=
  allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0 D.optTable

theorem faceCheck_BF : faceCheck BF.data = true := by decide +kernel
theorem faceCheck_BF1e : faceCheck BF1e.data = true := by decide +kernel
theorem faceCheck_BF2e : faceCheck BF2e.data = true := by decide +kernel
theorem faceCheck_BF3e : faceCheck BF3e.data = true := by decide +kernel

theorem classCheck_BF : classCheck BF.data = true := by decide +kernel
theorem classCheck_BF1e : classCheck BF1e.data = true := by decide +kernel
theorem classCheck_BF2e : classCheck BF2e.data = true := by decide +kernel
theorem classCheck_BF3e : classCheck BF3e.data = true := by decide +kernel

theorem optCheck_BF : optCheck BF.data = true := by decide +kernel
theorem optCheck_BF1e : optCheck BF1e.data = true := by decide +kernel
theorem optCheck_BF2e : optCheck BF2e.data = true := by decide +kernel
theorem optCheck_BF3e : optCheck BF3e.data = true := by decide +kernel

theorem readOneCheck_BF : readOneCheck BF.data = true := by decide +kernel
theorem readOneCheck_BF1e : readOneCheck BF1e.data = true := by decide +kernel
theorem readOneCheck_BF2e : readOneCheck BF2e.data = true := by decide +kernel
theorem readOneCheck_BF3e : readOneCheck BF3e.data = true := by decide +kernel

theorem faceCheck_tab (k : Fin 4) : faceCheck (tab k).base.data = true :=
  match k with
  | 0 => faceCheck_BF
  | 1 => faceCheck_BF1e
  | 2 => faceCheck_BF2e
  | 3 => faceCheck_BF3e

theorem classCheck_tab (k : Fin 4) : classCheck (tab k).base.data = true :=
  match k with
  | 0 => classCheck_BF
  | 1 => classCheck_BF1e
  | 2 => classCheck_BF2e
  | 3 => classCheck_BF3e

theorem optCheck_tab (k : Fin 4) : optCheck (tab k).base.data = true :=
  match k with
  | 0 => optCheck_BF
  | 1 => optCheck_BF1e
  | 2 => optCheck_BF2e
  | 3 => optCheck_BF3e

theorem readOneCheck_tab (k : Fin 4) : readOneCheck (tab k).base.data = true :=
  match k with
  | 0 => readOneCheck_BF
  | 1 => readOneCheck_BF1e
  | 2 => readOneCheck_BF2e
  | 3 => readOneCheck_BF3e

theorem tab_data (k : Fin 4) : (tab k).base.data = FamilySelect.evenData k := by
  fin_cases k <;> rfl

theorem oddD_eq (k : Fin 4) : oddD k = FamilySelect.oddData k := by
  fin_cases k <;> rfl

/-! ### Reading the checks -/

theorem faceOK_of {D : Data} (hf : faceCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : faceOK b x e = true := by
  unfold faceCheck at hf
  have h1 := List.all_eq_true.mp hf (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem classOK_of {D : Data} (hc : classCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : classOK b bp x.2.1 e = true := by
  simp only [classCheck, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.1 (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem extraOK_of {D : Data} (hc : classCheck D = true) (v : PTile) (hv : v ∈ D.extras)
    (e : Direction 3) : extraOK v e = true := by
  simp only [classCheck, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.2 v hv
  exact List.all_eq_true.mp h1 e (mem_directions e)

theorem classOK_dup {b bp : Bool} {κ : Kind} {e : Direction 3} (h : classOK b bp κ e = true)
    {c : ℕ} {A : List Sel} (hf : κ.face e = some (c, A)) (hc : c ∈ dupList) :
    b = true ∧ bp = dupBp c ∧ A = [Sel.s] := by
  unfold classOK at h
  rw [hf] at h
  have h' : ((!(decide (c ∈ dupList)) || (b && decide (bp = dupBp c) && decide (A = [Sel.s]))) &&
      (decide (c ≠ 4) || decide (e ≠ zm))) = true := h
  rw [decide_eq_true hc] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2⟩

theorem classOK_four {b bp : Bool} {κ : Kind} {e : Direction 3} (h : classOK b bp κ e = true)
    {c : ℕ} {A : List Sel} (hf : κ.face e = some (c, A)) (hc : c = 4) : e ≠ zm := by
  unfold classOK at h
  rw [hf] at h
  subst hc
  have h' : ((!(decide ((4 : ℕ) ∈ dupList)) ||
      (b && decide (bp = dupBp 4) && decide (A = [Sel.s]))) &&
      (decide ((4 : ℕ) ≠ 4) || decide (e ≠ zm))) = true := h
  simp only [Bool.and_eq_true] at h'
  intro hzm
  rw [hzm] at h'
  exact absurd h'.2 (by decide)

theorem extraOK_spec {v : PTile} {d : Direction 3} (h : extraOK v d = true) {c : ℕ}
    {A : List ℕ} (hv : v d = some (c, A)) : c ∉ dupList := by
  unfold extraOK at h
  rw [hv] at h
  intro hc
  have h' : (!(decide (c ∈ dupList))) = true := h
  rw [decide_eq_true hc] at h'
  cases h'

theorem optTable_opts {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.optTable[2 * s + b.toNat]? = some (D.opts s b) := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem opts_mem {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.opts s b ∈ D.optTable :=
  List.mem_of_getElem? (optTable_opts hW s hs b)

/-- **Every target state is `≥ 4`.** -/
theorem target_ge {D : Data} (hW : D.WF) (ho : optCheck D = true) (r : Row) (hr : r ∈ D.rows) :
    4 ≤ r.t := by
  obtain ⟨hs, hmem⟩ := (D.mem_rows r).1 hr
  have h1 := List.all_eq_true.mp ho _ (opts_mem hW r.s hs r.b)
  have h2 := List.all_eq_true.mp h1 _ hmem
  exact of_decide_eq_true h2

/-- **Every state has one read-one option.** -/
theorem readOne {D : Data} (hW : D.WF) (h : readOneCheck D = true) (s : ℕ) (hs : s < D.n) :
    (D.opts s true).length = 1 := by
  have hidx := optTable_opts hW s hs true
  have h1 := allIdx_get _ 0 D.optTable (2 * s + Bool.toNat true) (D.opts s true) h hidx
  simp only [Nat.zero_add, Bool.toNat_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1

/-- Two read-one rows of one state have the same written bit. -/
theorem row_bp_eq {D : Data} (hW : D.WF) (h1 : readOneCheck D = true) (r r' : Row)
    (hr : r ∈ D.rows) (hr' : r' ∈ D.rows) (hb : r.b = true) (hb' : r'.b = true)
    (hs : r'.s = r.s) : r.bp = r'.bp := by
  obtain ⟨hsn, hm⟩ := (D.mem_rows r).1 hr
  obtain ⟨-, hm'⟩ := (D.mem_rows r').1 hr'
  rw [hb] at hm
  rw [hb', hs] at hm'
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp (readOne hW h1 r.s hsn)
  rw [ho, List.mem_singleton] at hm hm'
  exact (Prod.mk.inj (hm.trans hm'.symm)).1

end Checks

/-! ## 2. The checked faces, unpacked -/

section Checked

/-- The three kinds of checked face label. -/
abbrev FaceKind (c : ℕ) (A : List Sel) (e : Direction 3) : Prop :=
  c ∈ intClasses ∨ (c = 37 ∧ A = [Sel.key] ∧ e = yp) ∨ (c = 5 ∧ A = [Sel.t] ∧ e = zp)

set_option backward.isDefEq.respectTransparency false in
/-- **A checked face is a non-exempt slot face at a row of its shape**, carrying an internal
class, the fork head label or the fork launch label. -/
theorem checked_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (t : PTile)
    (e : Direction 3) (hc : Checked T t e) (l : Label) (hte : t e = some l) :
    ∃ (r : Row) (x : Slot) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨s, σ, final, m, hm, rfl, hn⟩ := hc
  change m ∈ (T.base.data.slots σ.1 (T.base.data.pick s σ.1 σ.2).1).map
    (T.base.data.slotEntry (T.base.data.rowOf s σ.1 σ.2) (T.base.data.altOf s σ.1 σ.2)) at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hr : T.base.data.rowOf s σ.1 σ.2 ∈ T.base.data.rows :=
    T.base.wf.rowOf_mem s s.isLt σ.1 σ.2
  change T.base.data.tile x.2.1 (T.base.data.rowOf s σ.1 σ.2) e = some l at hte
  rw [Data.tile_apply] at hte
  obtain ⟨⟨c, A⟩, hface, hl⟩ := Option.map_eq_some_iff.mp hte
  change Tile.ATAM.nbr x.1 e ∉
    ({Data.readGuard σ.1, Data.exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0} at hn
  have hnp : Tile.ATAM.nbr x.1 e ≠ pos (-1) 1 0 := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hng : Tile.ATAM.nbr x.1 e ≠ Data.readGuard σ.1 := fun h =>
    hn (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _))
  have hok := faceOK_of hf σ.1 (T.base.data.pick s σ.1 σ.2).1 x hx e
  unfold faceOK at hok
  rw [hface] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨T.base.data.rowOf s σ.1 σ.2, x, c, A, hr, hx, hface, hl.symm, ?_⟩
  rcases hok with (((h1 | h2) | h3) | h4) | h5
  · exact absurd h1 hnp
  · exact absurd h2 hng
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)
  · exact Or.inr (Or.inr ⟨h5.1.1, h5.1.2, h5.2⟩)

/-- `checked_data` for a checked label (`CL`). -/
theorem cl_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (l : Label)
    (hl : CL T l) :
    ∃ (r : Row) (x : Slot) (e : Direction 3) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨t, e, hc, hte⟩ := hl
  obtain ⟨r, x, c, A, hr, hx, hface, hl, hk⟩ := checked_data T hf t e hc l hte
  exact ⟨r, x, e, c, A, hr, hx, hface, hl, hk⟩

/-- A checked label is a stock label. -/
theorem cl_stock (k : Fin 4) (l : Label) (hl : CL (tab k) l) : StockLabel k l := by
  obtain ⟨r, x, e, c, A, hr, hx, hface, rfl, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  refine ⟨(tab k).base.data.tile x.2.1 r, ?_, e, ?_⟩
  · rw [← tab_data k]
    exact (tab k).base.data.tile_mem_stock r hr x hx
  · rw [Data.tile_apply, hface]
    rfl

/-- A checked label spells. -/
theorem cl_valid (k : Fin 4) (l : Label) (hl : CL (tab k) l) :
    ∃ v, nativeSpell? false l = some v :=
  (stock_valid _ (R5SelectStaticProved.evenData_stockCheck k) l (cl_stock k l hl)).2

end Checked

/-! ## 3. `H0`, `H2`, `H3` -/

section H023

/-- **`H0`**: every checked label spells into the side-`k` namespace. -/
theorem H0 (k : Fin 4) : ∀ l, CL (tab k) l → DigitBF k (spell k (false, l)) :=
  fun l hl => R5SelectStaticProved.h0 k l (cl_stock k l hl)

/-- **`H2`**: no elbowed odd stock label spells a checked label. -/
theorem H2 (k : Fin 4) : ∀ l, CL (tab k) l → ∀ s ∈ (oddD k).elbow.stock, ∀ d l',
    s d = some l' → spell k (true, l') ≠ spell k (false, l) := by
  intro l hl s hs d l' hsd
  rw [oddD_eq] at hs
  obtain ⟨-, v', hv'⟩ := stock_validP true _ (R5SelectStaticProved.oddData_stockCheck k) l'
    ⟨s, hs, d, hsd⟩
  obtain ⟨v, hv⟩ := cl_valid k l hl
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, hcase⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  rcases hcase with hint | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · have hc : l.1 ∈ intClasses := by rw [hleq]; exact hint
    exact path_noOdd k l hc v hv l' v' hv'
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    exact head_noOdd k _ l' v' hv'
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    have ht := target_ge (tab k).base.wf (optCheck_tab k) r hr
    exact launch_noOdd k r.t (by omega) (by omega) l' v' hv'

/-- **`H3`**: no keyed-return port spells a checked label. -/
theorem H3 (k : Fin 4) : ∀ l, CL (tab k) l → ∀ parity key p,
    FamilySelectKeyedRouteStructural.spell k parity key p ≠ spell k (false, l) := by
  intro l hl parity key p
  obtain ⟨v, hv⟩ := cl_valid k l hl
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, hcase⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  rcases hcase with hint | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · have hc : l.1 ∈ intClasses := by rw [hleq]; exact hint
    exact path_noKeyed k l hc v hv parity key p
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    exact head_noKeyed k _ parity key p
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    have ht := target_ge (tab k).base.wf (optCheck_tab k) r hr
    exact launch_noKeyed k r.t (by omega) (by omega) parity key p

end H023

/-! ## 4. `H1`: exact injectivity on checked labels -/

section H1

/-- Two classes with one canonical class are equal or one of the three duplicate pairs. -/
theorem canon_cross {c c' : ℕ} (h : R5SelectFibres.canon c' = R5SelectFibres.canon c)
    (hne : c' ≠ c) :
    (c = 226 ∧ c' = 277) ∨ (c = 277 ∧ c' = 226) ∨ (c = 233 ∧ c' = 284) ∨
      (c = 284 ∧ c' = 233) ∨ (c = 234 ∧ c' = 285) ∨ (c = 285 ∧ c' = 234) := by
  unfold R5SelectFibres.canon at h
  split_ifs at h <;> omega

/-- **No cross-duplicate bond**: two station faces carrying a duplicate pair with the same
values would need one state with both read-one options. -/
theorem dup_contra {D : Data} (hW : D.WF) (hcl : classCheck D = true) (h1 : readOneCheck D = true)
    {r r' : Row} {x x' : Slot} {e d : Direction 3} {c c' : ℕ} {A A' : List Sel}
    (hr : r ∈ D.rows) (hx : x ∈ D.slots r.b r.bp) (hface : x.2.1.face e = some (c, A))
    (hr' : r' ∈ D.rows) (hx' : x' ∈ D.slots r'.b r'.bp) (hface' : x'.2.1.face d = some (c', A'))
    (hval : A'.map (evalSel D.keyOf r') = A.map (evalSel D.keyOf r))
    (hdc : c ∈ dupList) (hdc' : c' ∈ dupList) (hbp : dupBp c ≠ dupBp c') : False := by
  obtain ⟨hb, hbp1, hA⟩ := classOK_dup (classOK_of hcl r.b r.bp x hx e) hface hdc
  obtain ⟨hb', hbp1', hA'⟩ := classOK_dup (classOK_of hcl r'.b r'.bp x' hx' d) hface' hdc'
  subst hA hA'
  have hs : r'.s = r.s := by simpa [evalSel] using hval
  have hbb := row_bp_eq hW h1 r r' hr hr' hb hb' hs
  exact hbp (by rw [← hbp1, ← hbp1', hbb])

/-- **`H1`**: a stock label spelling like a checked label is that label. -/
theorem H1 (k : Fin 4) : ∀ l, CL (tab k) l → ∀ s ∈ (tab k).base.data.stock, ∀ d l',
    s d = some l' → spell k (false, l') = spell k (false, l) → l' = l := by
  intro l hl s hs d l' hsd hsp
  have hsl : StockLabel k l := cl_stock k l hl
  have hsl' : StockLabel k l' := ⟨s, by rw [← tab_data k]; exact hs, d, hsd⟩
  obtain ⟨hcan, hval⟩ := R5SelectSpellInjProved.h1 k l l' hsl hsl' hsp
  by_cases hc1 : l'.1 = l.1
  · exact Prod.ext hc1 hval
  exfalso
  have hd3 : l.1 ∈ dupList ∧ l'.1 ∈ dupList ∧ dupBp l.1 ≠ dupBp l'.1 := by
    rcases canon_cross hcan hc1 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [h1, h2]; decide)
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  have hcl : l.1 = c := by subst hleq; rfl
  have hlA : l.2 = A.map (evalSel (tab k).base.data.keyOf r) := by subst hleq; rfl
  rcases ((tab k).base.data.mem_stock s).1 hs with ⟨r', hr', x', hx', rfl⟩ | hex
  · rw [Data.tile_apply] at hsd
    obtain ⟨⟨c', A'⟩, hface', hl'⟩ := Option.map_eq_some_iff.mp hsd
    have hc' : l'.1 = c' := by subst hl'; rfl
    have hA' : l'.2 = A'.map (evalSel (tab k).base.data.keyOf r') := by subst hl'; rfl
    rw [hcl, hc'] at hd3
    rw [hA', hlA] at hval
    exact dup_contra (tab k).base.wf (classCheck_tab k) (readOneCheck_tab k) hr hx hface hr' hx'
      hface' hval hd3.1 hd3.2.1 hd3.2.2
  · obtain ⟨c', A'⟩ := l'
    exact extraOK_spec (extraOK_of (classCheck_tab k) s hex d) hsd hd3.2.1

end H1

/-! ## 5. Strings: no checked label spells a foreign BF port, except `(4, [1])` as the FAN
reader-start tail -/

section Strings

/-- The FAN reader-start tail (`R5BFNamespaceCensus.bfTails[4]`). -/
def lnE : String := ":north[north17[base,ln[e,e:kH.out,0]]]"

/-- The head of the two `ln` templates `4`, `6`. -/
def P4 : String := ":north[north17[base,ln[e,e:k"

theorem P4_noB : NoB P4 := by decide

/-- The trailing field `",D]]]"`, structured. -/
def fld (D : Char) : String := "," ++ (String.singleton D ++ "]]]")

theorem fld_noB (D : Char) (hD : D = '0' ∨ D = '1') : NoB (fld D) := by
  rcases hD with rfl | rfl <;> decide

theorem fld_pos (D : Char) (hD : D = '0' ∨ D = '1') : 0 < (fld D).utf8ByteSize := by
  rcases hD with rfl | rfl <;> decide

theorem evenTemplates_4 :
    evenTemplates[4]? = some (1, false, ("c43-r1-BF0" ++ P4) ++ ("{0}" ++ fld '0')) := by
  decide +kernel

theorem evenTemplates_6 :
    evenTemplates[6]? = some (1, false, ("c43-r1-BF0" ++ P4) ++ ("{0}" ++ fld '1')) := by
  decide +kernel

/-- The exact spelling of an `ln` label (as `SelectStoreSpelling.lo_spell`). -/
theorem ln_spell (k : Fin 4) (l : Label) (v : String) (B : String) (hBn : NoB B)
    (hB0 : 0 < B.utf8ByteSize)
    (ht : evenTemplates[l.1]? = some (1, false, ("c43-r1-BF0" ++ P4) ++ ("{0}" ++ B)))
    (hv : nativeSpell? false l = some v) :
    ∃ (a : ℕ) (ha : a < stationNames.size), l.2 = [a] ∧ spell k (false, l) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P4 ++ (stationNames[a] ++ B))) := by
  obtain ⟨a, ha, hl2, rfl⟩ := nativeSpell_one_inv_station false l _ v (by simpa using ht) hv
  refine ⟨a, ha, hl2, ?_⟩
  unfold spell
  rw [hv, Option.getD_some]
  exact spell_one_exact k P4 B _ P4_noB hBn (stationName_noB a ha) (by decide) hB0

/-- The station named `H.sel` is state `3`. -/
theorem stationNames_sel' (n : ℕ) (s : String) (h : stationNames[n]? = some s)
    (hs : s.toList = "H.sel".toList) : n = 3 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  subst ht
  have hsel : a = .sel := by
    cases a with
    | q k =>
      exfalso
      have := congrArg List.head? hs
      simp [StateName.text, String.toList_append] at this
    | sel => rfl
    | al | pa | out => simp [StateName.text] at hs
  subst hsel
  have hn := stationStateNames_hdr_index n .sel (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

/-- The station named `H.out` is state `1`. -/
theorem stationNames_out' (n : ℕ) (s : String) (h : stationNames[n]? = some s)
    (hs : s.toList = "H.out".toList) : n = 1 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  subst ht
  have hout : a = .out := by
    cases a with
    | q k =>
      exfalso
      have := congrArg List.head? hs
      simp [StateName.text, String.toList_append] at this
    | out => rfl
    | al | pa | sel => simp [StateName.text] at hs
  subst hout
  have hn := stationStateNames_hdr_index n .out (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

/-- Peeling the common `c43-r1-BF<digit>` prefix. -/
theorem peel_bf {c1 c2 : Char} {A B : List Char}
    (h : (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c1]) ++ A =
      (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c2]) ++ B) : A = B :=
  (List.append_inj h (by simp)).2

/-- A framed spelling with literal head `P` equal to a foreign-port string: the tails agree
after the side digit. -/
theorem tail_eq_of (k d j k' : Fin 4) (l : Label) (P rest T : String)
    (hs : spell k (false, l) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P ++ rest)
    (h : FrozenFrames.label j (spell k (false, l)) =
      "c43-r1-BF" ++ toString d.val ++ T ++ FrozenFrames.suffix k') :
    P.toList ++ (rest.toList ++ (FrozenFrames.suffix j).toList) =
      T.toList ++ (FrozenFrames.suffix k').toList := by
  unfold FrozenFrames.label at h
  have hl := congrArg String.toList h
  rw [hs] at hl
  obtain ⟨c1, hc1⟩ := toString_fin4 k
  obtain ⟨c2, hc2⟩ := toString_fin4 d
  simp only [String.toList_append, List.append_assoc, hc1, hc2] at hl
  have hl' : (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c1]) ++
      (P.toList ++ (rest.toList ++ (FrozenFrames.suffix j).toList)) =
      (['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ [c2]) ++
      (T.toList ++ (FrozenFrames.suffix k').toList) := by
    simpa using hl
  exact peel_bf hl'

/-- The six tails, listed. -/
theorem bfTails_cases (T : String) (hT : T ∈ bfTails) :
    T = ":north[north17[base,lo[e,e:kH.sel,3]]]" ∨
    T = ":north[north17[base,lo[o,o:kH.sel,3]]]" ∨
    T = ":north[north17[base,lo[e,e:kH.out,3]]]" ∨
    T = ":north[north17[base,lo[o,o:kH.out,3]]]" ∨
    T = lnE ∨ T = ":north[north17[base,ln[o,o:kH.out,0]]]" := by
  simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
  exact hT

/-- The heads of the internal classes other than `4`, `6`, `91`, `92`, `93`: `headsPE` without
the `ln[e` head. -/
def headsPE' : List (List Char) :=
  headsPE.filter fun h => decide (h ≠ nbChars ++ ['l', 'n', '[', 'e'])

theorem headsPE'_noB : ∀ h ∈ headsPE', NoB (String.ofList h) :=
  fun h hm => headsPE_noB h (List.mem_filter.mp hm).1

/-- Every head of `headsPE'` is prefix-incomparable with every foreign tail. -/
theorem sepPE'_tails : ∀ h ∈ headsPE', ∀ T ∈ bfTails,
    ¬ h <+: T.toList ∧ ¬ T.toList <+: h := by
  decide +kernel

/-- Every internal class but `4, 6, 91, 92, 93` has a `headsPE'` head. -/
def evenHeadCheck' : Bool :=
  intClasses.all fun c => decide (c ∈ [4, 6, 91, 92, 93]) ||
    match evenTemplates[c]? with
    | some e =>
      match Q6ECodebook.asciiDecode e.2.2.toByteArray.data.toList with
      | some cs => headListOK headsPE' cs
      | none => false
    | none => false

theorem evenHeadCheck'_ok : evenHeadCheck' = true := by decide +kernel

/-- **An internal even label (but `4, 6, 91, 92, 93`) spells with a `headsPE'` head**
(`SelectStoreSpelling.even_int_head`, with the `ln[e` head excluded). -/
theorem even_int_head' (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses)
    (hn : l.1 ∉ [4, 6, 91, 92, 93]) (v : String) (hv : nativeSpell? false l = some v) :
    ∃ h ∈ headsPE', ∃ R', spell k (false, l) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ String.ofList h ++ R' := by
  have h1 := List.all_eq_true.mp evenHeadCheck'_ok l.1 hc
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · exact absurd (of_decide_eq_true h2) hn
  · split at h2
    · rename_i e he
      split at h2
      · rename_i cs hcs
        obtain ⟨hd, hm, R, hR⟩ := headListOK_spec (Q6ECodebook.asciiDecode_toList _ cs hcs) h2
        obtain ⟨ar, km, t⟩ := e
        simp only at hR
        subst hR
        exact ⟨hd, hm, spell_head_some false k l _ R ar km (by simpa using he)
          (headsPE'_noB hd hm) v hv⟩
      · cases h2
    · cases h2

/-- After a shared literal prefix `P`, a `station ++ fld D` tail against `nm ++ fld E`:
the station names agree and `D = E`. -/
theorem field_eq {P nm st : String} {D E : Char} {suf suf' : List Char}
    (hnm : ',' ∉ nm.toList) (hst : ',' ∉ st.toList)
    (h : P.toList ++ ((st ++ fld D).toList ++ suf) = (P ++ (nm ++ fld E)).toList ++ suf') :
    st.toList = nm.toList ∧ D = E := by
  unfold fld at h
  simp only [String.toList_append, List.append_assoc] at h
  have h2 := List.append_cancel_left h
  have h3 : st.toList ++ ',' :: (D :: (']' :: ']' :: ']' :: suf)) =
      nm.toList ++ ',' :: (E :: (']' :: ']' :: ']' :: suf')) := by
    simpa using h2
  obtain ⟨hs, hd⟩ := sep_inj ',' _ _ _ _ hst hnm h3
  exact ⟨hs, (List.cons.inj hd).1⟩

/-- **Master string lemma**: a checked label that spells (framed) as a foreign BF port is the
reader-start label `(4, [1])`, and the port is the FAN reader-start tail. -/
theorem checked_tail (k : Fin 4) (l : Label) (hl : CL (tab k) l) (j d k' : Fin 4) (T : String)
    (hT : T ∈ bfTails)
    (h : FrozenFrames.label j (spell k (false, l)) =
      "c43-r1-BF" ++ toString d.val ++ T ++ FrozenFrames.suffix k') :
    l = (4, [1]) ∧ T = lnE := by
  obtain ⟨v, hv⟩ := cl_valid k l hl
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, hcase⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  have hT6 := bfTails_cases T hT
  have hlnE : lnE = P4 ++ ("H.out" ++ fld '0') := by decide
  have hsel : (":north[north17[base,lo[e,e:kH.sel,3]]]" : String) = P5 ++ ("H.sel" ++ fld '3') := by
    decide
  have hout : (":north[north17[base,lo[e,e:kH.out,3]]]" : String) = P5 ++ ("H.out" ++ fld '3') := by
    decide
  rcases hcase with hint | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · -- internal classes
    have hc : l.1 ∈ intClasses := by rw [hleq]; exact hint
    by_cases h4 : l.1 = 4
    · obtain ⟨a, ha, hl2, hs⟩ := ln_spell k l v (fld '0') (fld_noB _ (Or.inl rfl))
        (fld_pos _ (Or.inl rfl))
        (by rw [h4]; exact evenTemplates_4) hv
      have hs' : spell k (false, l) =
          "c43-r1-" ++ ("BF" ++ toString k.val) ++ P4 ++ (stationNames[a] ++ fld '0') := by
        rw [hs]; simp only [String.append_assoc]
      have heq := tail_eq_of k d j k' l P4 _ T hs' h
      rcases hT6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · rw [hlnE] at heq
        obtain ⟨hst, -⟩ := field_eq (by decide) (stationName_comma a ha) heq
        have ha1 := stationNames_out' a _ (Array.getElem?_eq_getElem ha) hst
        refine ⟨?_, rfl⟩
        exact Prod.ext h4 (by rw [hl2, ha1])
      · exact (prefix_contra heq (by decide) (by decide)).elim
    by_cases h6 : l.1 = 6
    · obtain ⟨a, ha, hl2, hs⟩ := ln_spell k l v (fld '1') (fld_noB _ (Or.inr rfl))
        (fld_pos _ (Or.inr rfl))
        (by rw [h6]; exact evenTemplates_6) hv
      have hs' : spell k (false, l) =
          "c43-r1-" ++ ("BF" ++ toString k.val) ++ P4 ++ (stationNames[a] ++ fld '1') := by
        rw [hs]; simp only [String.append_assoc]
      have heq := tail_eq_of k d j k' l P4 _ T hs' h
      rcases hT6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · rw [hlnE] at heq
        obtain ⟨-, hD⟩ := field_eq (by decide) (stationName_comma a ha) heq
        exact absurd hD (by decide)
      · exact (prefix_contra heq (by decide) (by decide)).elim
    by_cases h9 : l.1 ∈ [91, 92, 93]
    · -- the three `lo` classes: last field `0`, `1`, `2`, never `3`
      obtain ⟨D, hD, hBn, hB0, ht⟩ := lo_cases l.1 h9
      obtain ⟨a, ha, hs⟩ := lo_spell k l v _ hBn hB0 ht hv
      have hs' : spell k (false, l) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++
          (stationNames[a] ++ fld D) := by
        rw [hs]; unfold fld; simp only [String.append_assoc]
      have heq := tail_eq_of k d j k' l P5 _ T hs' h
      rcases hT6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hsel] at heq
        obtain ⟨-, hD3⟩ := field_eq (by decide) (stationName_comma a ha) heq
        exact absurd hD3 hD
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · rw [hout] at heq
        obtain ⟨-, hD3⟩ := field_eq (by decide) (stationName_comma a ha) heq
        exact absurd hD3 hD
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
      · exact (prefix_contra heq (by decide) (by decide)).elim
    · -- every other internal class: a `headsPE'` head
      have hn : l.1 ∉ [4, 6, 91, 92, 93] := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · exact h4 h
        · exact h6 h
        · exact h9 (by simp [h])
        · exact h9 (by simp [h])
        · exact h9 (by simp [h])
      obtain ⟨hd, hm, R', hs⟩ := even_int_head' k l hc hn v hv
      have heq := tail_eq_of k d j k' l (String.ofList hd) R' T hs h
      rw [String.toList_ofList] at heq
      exact (prefix_contra heq (sepPE'_tails hd hm T hT).1 (sepPE'_tails hd hm T hT).2).elim
  · -- the fork head label `(37, [w])`
    obtain ⟨w, hw⟩ : ∃ w, l = (37, [w]) := ⟨_, by subst hleq; rfl⟩
    subst hw
    have hwl : w < keyNames.size := by
      by_contra hw'
      rw [nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37)
        (by simpa using hw')] at hv
      cases hv
    obtain ⟨R', hs⟩ := head_prefix k w hwl
    have heq := tail_eq_of k d j k' _ P37 R' T hs h
    rcases hT6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (prefix_contra heq (by decide) (by decide)).elim
  · -- the fork launch label `(5, [t])`, `t ≥ 4`
    have ht4 := target_ge (tab k).base.wf (optCheck_tab k) r hr
    obtain ⟨t, ht, ht'⟩ : ∃ t, l = (5, [t]) ∧ t = r.t := ⟨_, by subst hleq; rfl, rfl⟩
    subst ht
    have htl : t < stationNames.size := by
      by_contra ht''
      rw [nativeSpell_one_none false 5 t false _ (by simpa using evenTemplates_5)
        (by simpa using ht'')] at hv
      cases hv
    have hs' : spell k (false, (5, [t])) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++
        (stationNames[t] ++ fld '3') := by
      rw [launch_exact k t htl, show (",3]]]" : String) = fld '3' by decide]
      simp only [String.append_assoc]
    have heq := tail_eq_of k d j k' _ P5 _ T hs' h
    rcases hT6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hsel] at heq
      obtain ⟨hst, -⟩ := field_eq (by decide) (stationName_comma t htl) heq
      have := stationNames_sel' t _ (Array.getElem?_eq_getElem htl) hst
      omega
    · exact (prefix_contra heq (by decide) (by decide)).elim
    · rw [hout] at heq
      obtain ⟨hst, -⟩ := field_eq (by decide) (stationName_comma t htl) heq
      have := stationNames_out' t _ (Array.getElem?_eq_getElem htl) hst
      omega
    · exact (prefix_contra heq (by decide) (by decide)).elim
    · exact (prefix_contra heq (by decide) (by decide)).elim
    · exact (prefix_contra heq (by decide) (by decide)).elim

end Strings

/-! ## 6. The FAN-owned stock never carries the reader-start label -/

section Fan

open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralGuide (Pt toward)
open Tile.Section4.U4.FanStructuralCore (gateTile westTile)

/-- No face of `t` is a BF reader-start label. -/
def NoReader (t : PhysicalTile 3 FanStructuralCore.Label) : Prop :=
  ∀ (e : Direction 3) (q : FanStructuralCore.Parity), t e ≠ some (.bfReaderStart q)

/-- The outgoing port of a serial tile (`FanStructuralRoute.serialTile`, verbatim). -/
def selPort (outPort : Option (Direction 3 × FanStructuralCore.Label)) (e : Direction 3) :
    Option FanStructuralCore.Label :=
  match outPort with
  | some (d, g) => if e = d then some g else none
  | none => none

theorem noReader_twoport (din : Direction 3) (gin : FanStructuralCore.Label)
    (outPort : Option (Direction 3 × FanStructuralCore.Label))
    (hin : ∀ q, gin ≠ .bfReaderStart q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfReaderStart q) :
    NoReader (fun e => if e = din then some gin else selPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

set_option backward.isDefEq.respectTransparency false in
theorem noReader_serialTile (xs : List Pt) (producer : Pt)
    (incoming : FanStructuralCore.Label) (edge : ℕ → FanStructuralCore.Label)
    (finalPort : Option (Direction 3 × FanStructuralCore.Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfReaderStart q)
    (hedge : ∀ k q, edge k ≠ .bfReaderStart q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfReaderStart q) :
    NoReader (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfReaderStart q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfReaderStart q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noReader_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noReader_tailFork (p : FanStructuralCore.Parity) : NoReader (tailForkTile p) := by
  intro e q
  simp only [tailForkTile]
  split_ifs <;> simp

theorem noReader_middleFork (p : FanStructuralCore.Parity) : NoReader (middleForkTile p) := by
  intro e q
  simp only [middleForkTile]
  split_ifs <;> simp

theorem noReader_west (p : FanStructuralCore.Parity) (i : Fin 30) : NoReader (westTile p i) := by
  intro e q
  simp only [westTile]
  split_ifs <;> simp

theorem noReader_gate (p : FanStructuralCore.Parity) (k : FanStructuralCore.Bay) :
    NoReader (gateTile p k) := by
  intro e q
  simp only [gateTile]
  split_ifs <;> simp

theorem noReader_head (p : FanStructuralCore.Parity) (x : ℤ) (i : Fin (headPoints x).length) :
    NoReader (headTile p x i) := by
  intro e q h
  simp only [headTile] at h
  split_ifs at h with hz
  · split at h
    · simp at h
    · exact noReader_serialTile (headPoints x) (x, 8, 5) (.route p .upperStart)
        (fun k => .route p (.headEdge k)) none i (fun q h => by cases h)
        (fun k q h => by simp at h) (fun d g h => by cases h) e q h
  · exact noReader_serialTile (headPoints x) (x, 8, 5) (.route p .upperStart)
      (fun k => .route p (.headEdge k)) none i (fun q h => by cases h)
      (fun k q h => by simp at h) (fun d g h => by cases h) e q h

/-- **No route role carries the reader-start label.** -/
theorem roleTile_noReader (p : FanStructuralCore.Parity) (r : Role) : NoReader (roleTile p r) := by
  cases r with
  | tail i =>
    change NoReader (serialTile (tailPoints 31) (31, 1, 0)
      (.resetStart p .live) (fun k => .route p (.tailEdge k))
      (some (Tile.Checker.TreeStock.xm, .route p .tailFork)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | tailFork => exact noReader_tailFork p
  | lowerFirst i =>
    change NoReader (serialTile (lowerPoints true 31) (31, 8, 5)
      (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
      (some (Tile.Checker.TreeStock.xm, .west p .entrance)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | lowerMiddle i =>
    change NoReader (serialTile (lowerPoints false 31) (31, 8, 5)
      (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
      (some (Tile.Checker.TreeStock.xm, .west p .entrance)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | west i => exact noReader_west p i
  | middleFork => exact noReader_middleFork p
  | head i => exact noReader_head p (-1) i
  | gate bay => exact noReader_gate p bay

set_option backward.isDefEq.respectTransparency false in
/-- **No FAN-owned source tile carries the reader-start label.**  Station pieces: every shared
label occurrence is the header LU's launch (`station_face_private_or_entry`); route roles: the
walk above. -/
theorem own_noReader (i : FanString.ownFamily.Index) (e : Direction 3)
    (q : FanStructuralCore.Parity) :
    FanString.ownFamily.gen i e ≠ some (.bfReaderStart q) := by
  cases i with
  | inl i =>
    intro h
    change FanStructuralStation.stationTile i e = some _ at h
    have hm : ((FanStructuralStation.stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) ∈
        FanStructuralStation.stationPiece i.1.1 i.1.2.1 i.1.2.2 := List.getElem_mem i.2.isLt
    rcases FanStructuralOpenFaces.station_face_private_or_entry _ _ _ _ hm e _ h with
      hp | ⟨-, -, -, hg⟩
    · exact hp (by simp [FanStructuralOpenFaces.SharedStationLabel])
    · cases hg
  | inr i => exact roleTile_noReader i.1 i.2 e q

/-- `R5BFNamespaceCensus.bf_pre_tac`, verbatim. -/
macro "fan_pre" : tactic =>
  `(tactic| repeat (first | apply R5BFNamespaceCensus.Pre.append | exact R5BFNamespaceCensus.Pre.lit (by decide)))

open Tile.Section4.U4.FanStructuralSpelling (northPortSpell northBase guidePortSpell
  excursionPortSpell routePortSpell) in
open Tile.Section4.U4.FanStructuralCore (westPortSpell gateWireSpell) in
/-- The source FAN labels: the two launchers, the reader start, or a `FAN0`-namespace label
(`R5BFNamespaceCensus.fan_spell_cases`, with the two BF constructors kept apart). -/
theorem fan_g_cases (g : FanStructuralCore.Label) :
    (∃ p, g = .bfLaunch p) ∨ (∃ p, g = .bfReaderStart p) ∨
      Pre "c43-r1-FAN0" (FanStructuralSpelling.spell g) := by
  cases g with
  | bfLaunch p => exact Or.inl ⟨p, rfl⟩
  | bfReaderStart p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  | north g =>
    right; right
    cases g <;> (dsimp only [FanStructuralSpelling.spell, northPortSpell, northBase]; try simp only []) <;> fan_pre
  | guide p s g =>
    right; right
    cases g <;> (dsimp only [FanStructuralSpelling.spell, guidePortSpell]; try simp only []) <;> fan_pre
  | excursion p s b g =>
    right; right
    cases g <;> (dsimp only [FanStructuralSpelling.spell, excursionPortSpell]; try simp only []) <;> fan_pre
  | resetStart p k =>
    right; right
    (dsimp only [FanStructuralSpelling.spell]; try simp only []); fan_pre
  | west p g =>
    right; right
    cases g <;> (dsimp only [FanStructuralSpelling.spell, westPortSpell]; try simp only []) <;> fan_pre
  | route p g =>
    right; right
    cases g <;> (dsimp only [FanStructuralSpelling.spell, routePortSpell]; try simp only []) <;> fan_pre
  | gateWire p k =>
    right; right
    (dsimp only [FanStructuralSpelling.spell, gateWireSpell]; try simp only []); fan_pre

/-- The launcher labels, spelled: the two `lo` `H.out` tails. -/
theorem launch_tail (p : FanStructuralCore.Parity) : ∃ T ∈ bfTails, T ≠ lnE ∧
    FanStructuralSpelling.spell (.bfLaunch p) = "c43-r1-" ++ ("BF0" ++ T) := by
  cases p
  · exact ⟨":north[north17[base,lo[e,e:kH.out,3]]]", by simp [bfTails], by decide, by decide⟩
  · exact ⟨":north[north17[base,lo[o,o:kH.out,3]]]", by simp [bfTails], by decide, by decide⟩

end Fan

/-! ## 7. `H4`: no non-SELECT installed tile receives a checked label -/

section H4

/-- **The concrete foreign predicate**: some non-CBP installed tile carries `ℓ` on face `d`. -/
def FBc (d : Direction 3) (ℓ : String) : Prop :=
  ∃ fam : R5Inventory.Fam, (∀ s, fam ≠ .cbp s) ∧
    ∃ i, (R5Inventory.r5Inventory.family fam).gen i d = some ℓ

theorem σk_zm (k : Fin 4) : σk k zm = zm := by
  have h1 : σk k zp = zp := R5TakeLastClosed.framePerm_zp k
  have h2 := σk_opp k zp
  rw [h1] at h2
  exact h2.symm

/-- A face received through `+z` is a `-z` source face. -/
theorem e_zm_of (k : Fin 4) (e : Direction 3) (hd : (σk k e).opposite = zp) : e = zm := by
  have h1 : σk k e = zm := by
    rw [← Direction.opposite_opposite (σk k e), hd]
    rfl
  rw [← σk_zm k] at h1
  exact (R5TakeLastClosed.framePerm k).injective h1

set_option backward.isDefEq.respectTransparency false in
/-- **`H4`.** -/
theorem H4 (k : Fin 4) : ∀ t e l, Checked (tab k) t e → t e = some l →
    ¬ FBc (σk k e).opposite
      (FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l))) := by
  intro t e l hc hte ⟨fam, hf, i, h⟩
  have hl : CL (tab k) l := ⟨t, e, hc, hte⟩
  have hLd : DigitBF k (FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l))) :=
    (H0 k l hl).append _
  have hb : BFNs (FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l))) :=
    hLd.BFNs
  -- the `(4, [1])` label is never on a `-z` face
  have hne4 : e = zm → l ≠ (4, [1]) := by
    intro hzm h41
    obtain ⟨r, x, c, A, hr, hx, hface, hleq, -⟩ :=
      checked_data (tab k) (faceCheck_tab k) t e hc l hte
    have hc4 : c = 4 := by rw [h41] at hleq; exact (Prod.mk.inj hleq).1.symm
    exact classOK_four (classOK_of (classCheck_tab k) r.b r.bp x hx e) hface hc4 hzm
  -- a foreign port on a `+z`-received face: contradiction
  have hport : ∀ hd : (σk k e).opposite = zp,
      ForeignBF (σk k e).opposite
        (FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l))) → False := by
    rintro hd ⟨d, k', T, hT, heq, -⟩
    exact hne4 (e_zm_of k e hd) (checked_tail k l hl _ d k' T hT heq).1
  cases fam with
  | cbp s => exact hf s rfl
  | bgate j =>
    exact hport (R5BFNamespaceCensus.bgate_dir j i _ _ h hb)
      (R5BFNamespaceCensus.bgate_census j i _ _ h hb)
  | bgateSide side outer =>
    rcases R5LabelOwnershipR1Gates.installed_side_sound side outer i _ _ h with
      ⟨-, hl'⟩ | ⟨hne, -⟩
    · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
      have hl'' : FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l)) =
          "c43-r1-r" ++ ("et[D,gate]#side" ++ toString side.val ++ FrozenFrames.suffix outer) := by
        rw [hl']
        unfold FrozenBgateSideFrames.inputLabel FrozenFrames.label
        rw [hsplit]
        simp only [String.append_assoc]
      rw [hl''] at hb
      exact absurd hb (((R5BFNamespaceCensus.Stem.lit (by decide)).append _).not_BFNs)
    · exact hport (R5BFNamespaceCensus.bgateSide_dir side outer i _ _ h hne hb)
        (R5BFNamespaceCensus.bgateSide_census side outer i _ _ h hb)
  | originGate j =>
    have hF := R5BFNamespaceCensus.originGate_census j i _ _ h hb
    change (FamilyOriginE.gate j).gen i _ = some _ at h
    have hmem : (FamilyOriginE.gate j).gen i ∈ (FamilyOriginE.gate j).stock :=
      Family.gen_mem_stock _ i
    have heq : (FamilyOriginE.gate j).gen i = FamilyOriginE.gateTile j := by
      simp only [FamilyOriginE.gate, Family.stock_ofList, List.mem_toFinset,
        List.mem_singleton] at hmem
      exact hmem
    rw [heq] at h
    exact hport (R5BFNamespaceCensus.originGate_dir j _ _ h hb) hF
  | fan side =>
    change FrozenFrames.tile (FanString.outerFrame side) ((FanString.sourceFamily side).gen i) _ =
      some _ at h
    rw [FrozenFrames.tile_apply] at h
    obtain ⟨s, hs, hl'⟩ := Option.map_eq_some_iff.mp h
    change (FanString.ownFamily.gen i _).map (FanString.labelName side) = some s at hs
    obtain ⟨g, hg, hgs⟩ := Option.map_eq_some_iff.mp hs
    subst hgs
    rcases fan_g_cases g with ⟨p, rfl⟩ | ⟨p, rfl⟩ | hpre
    · obtain ⟨T, hTm, hTne, hTe⟩ := launch_tail p
      have hL : FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l)) =
          "c43-r1-BF" ++ toString side.val ++ T ++
            FrozenFrames.suffix (FanString.outerFrame side) := by
        rw [← hl']
        unfold FrozenFrames.label FanString.labelName
        rw [hTe, R5BFNamespaceCensus.fan_side_bf side T hTm]
      exact hTne (checked_tail k l hl _ side _ T hTm hL).2
    · exact own_noReader i _ p hg
    · rw [← hl'] at hb
      unfold FanString.labelName at hb
      exact absurd hb (((R5BFNamespaceCensus.fan_fan0_stem side _ hpre).label _).not_BFNs)
  | cdprime j => exact absurd hb ((R5BFNamespaceCensus.cdprime_faceB j).noBF i _ _ h)
  | drp j => exact absurd hb ((R5BFNamespaceCensus.drp_faceB j).noBF i _ _ h)
  | f j => exact absurd hb ((R5BFNamespaceCensus.f_faceB j).noBF i _ _ h)
  | fup side => exact absurd hb ((R5BFNamespaceCensus.fup_faceB side).noBF i _ _ h)
  | leg j => exact absurd hb ((R5BFNamespaceCensus.leg_faceB j).noBF i _ _ h)
  | originProbeRace j =>
    exact absurd hb ((R5BFNamespaceCensus.originProbeRace_faceB j).noBF i _ _ h)
  | originRetCd j => exact absurd hb ((R5BFNamespaceCensus.originRetCd_faceB j).noBF i _ _ h)
  | originSeal j => exact absurd hb ((R5BFNamespaceCensus.originSeal_faceB j).noBF i _ _ h)
  | q6d j => exact absurd hb ((R5BFNamespaceCensus.q6d_faceB j).noBF i _ _ h)
  | q6eStitch j => exact absurd hb ((R5BFNamespaceCensus.q6eStitch_faceB j).noBF i _ _ h)
  | q6e j =>
    exact absurd hb
      (R5BFNamespaceCensus.q6e_noBF R5CodebookPremisesProved.q6eCodebookBF j i _ _ h)
  | race55 j => exact absurd hb ((R5BFNamespaceCensus.race55_faceB j).noBF i _ _ h)
  | ret j =>
    exact absurd hb
      ((R5BFNamespaceCensus.ret_faceB R5CodebookPremisesProved.retCodebookBF j).noBF i _ _ h)
  | retSide side j =>
    exact absurd hb
      ((R5BFNamespaceCensus.retSide_faceB R5CodebookPremisesProved.retCodebookBF side j).noBF
        i _ _ h)
  | seed => exact absurd hb (R5BFNamespaceCensus.seed_faceB.noBF i _ _ h)
  | z10b j => exact absurd hb ((R5BFNamespaceCensus.z10b_faceB j).noBF i _ _ h)

end H4

/-! ## 8. The certificate, the exhaustion and the pinned argument -/

section Assembly

/-- **The pinned SELECT certificate at installed index `k`**, on every temperature-one system
over the installed stock (`R5Platform.installedInventory`). -/
theorem certSel_installed (k : Fin 4) (U : System 3 String) (hτ : U.temperature = 1)
    (hU : U.tileSet = R5Platform.installedInventory.stock) (hpos : ∀ g, 0 < U.glue.strength g) :
    CertSel (tab k) (R5SelExhaustion.srcSys (tab k)) (renderSelect k false) (σk k) U
      (X0 (tab k)) :=
  pinnedCert_installed k U hτ hU hpos R5CodebookPremisesProved.cbpCodebookNamespaced FBc
    (fun f hf i _e _ℓ h _ => ⟨f, hf, i, h⟩) (H0 k) (H1 k) (H2 k) (H3 k) (H4 k)

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Section4.Round3.R5CertSelNativeProved

#print axioms Tile.Section4.Round3.R5CertSelNativeProved.H0
#print axioms Tile.Section4.Round3.R5CertSelNativeProved.H1
#print axioms Tile.Section4.Round3.R5CertSelNativeProved.H2
#print axioms Tile.Section4.Round3.R5CertSelNativeProved.H3
#print axioms Tile.Section4.Round3.R5CertSelNativeProved.H4
#print axioms Tile.Section4.Round3.R5CertSelNativeProved.certSel_installed
#check @Tile.Section4.Round3.R5CertSelNativeProved.certSel_installed