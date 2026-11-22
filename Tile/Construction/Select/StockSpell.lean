/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SpellHead
public import Tile.Construction.Select.ReachTable
public import Tile.Checker.FiniteSingletonTraceCertificate
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# Every even SELECT stock label spells into its side's BF namespace (H0)

`Tile.Construction.Select.Fibres.SpellNamespaced k` (H0; a `StaticSel` component of field 8,
`take_last`): every label `l` on a face of a tile of `Tile.Construction.Family.Select.evenData k`'s
stock spells, on side `k`, as `c43-r1-BF<k>…` (`Tile.Construction.Labels.SelExhaustion.DigitBF k`).

* **Validity** (`stock_valid`): every stock label has a template whose arity and key mode fit
  its values, and the values are in range, so `nativeSpell?` succeeds. One `decide +kernel`
  check per table (`stockCheck`) over the four shapes' slot kinds, the five extras, the key
  table (`< 2912 = keyNames.size`) and the option targets (`< 2904 = stationNames.size`).
* **Head** (`spell_bf_of_some`): the shared descriptor lookup gives a `qHeads`
  head or a store shape (`Tile.Construction.Passes.Cbp.DescriptorFacts`), so it begins `c43-r1-BF0`
  and a head without `{`, `B`, `F`;
  a successful spelling then begins `c43-r1-BF<k>` (`side_bf`).

`stock_digitBF` combines both for any table passing `stockCheck`; `digitBF_BF` … `_BF3e`
instantiate it. The Round3 adapter is `Tile.Construction.Select.StaticProved.h0`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-! ## 1. `nativeSpell?` succeeds when the template fits -/

/-- Twelve fixed names, one per used state number (`stationPositiveQOrder_size`), and `halt`. -/
theorem keyNames_size : keyNames.size = 2912 := by
  have h := stationPositiveQOrder_size
  simp [stationPositiveQOrder] at h
  simp [keyNames, h]

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

/-- A label whose template has its arity (at most `2`) and whose values index the template's
name table is spelled. -/
theorem nativeSpell_isSome (odd : Bool) (l : Label) (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t))
    (hlen : l.2.length = ar) (hle : ar ≤ 2)
    (hn : ∀ a ∈ l.2, a < (if km then keyNames else stationNames).size) :
    ∃ v, nativeSpell? odd l = some v := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at hn ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hlen hn ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    exact ⟨_, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    exact ⟨t.replace "{0}" N[a], by simp [Array.getElem?_eq_getElem ha]⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    exact ⟨(t.replace "{0}" N[a]).replace "{1}" N[b],
      by simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb]⟩
  · simp only [List.length_cons] at hlen
    omega

/-! ## 2. The stock check -/

/-- A symbolic face `(c, A)` fits its even template. -/
def faceOK (c : ℕ) (A : List Sel) : Bool :=
  match evenTemplates[c]? with
  | some (ar, km, _) =>
      decide (A.length = ar) && decide (ar ≤ 2) &&
        (if km then A.all (fun a => decide (a = Sel.key))
          else A.all (fun a => decide (a ≠ Sel.key)))
  | none => false

/-- The four shapes. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- **The stock check** of a table: slot faces fit, extras spell from templates, values are in
range. -/
def stockCheck (D : Data) : Bool :=
  (shapes.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
    match x.2.1.face q with
    | none => true
    | some f => faceOK f.1 f.2) &&
  (D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | none => true
    | some L => (evenTemplates[L.1]?).isSome && (nativeSpell? false L).isSome) &&
  D.keyTable.all (fun k => decide (k < 2912)) &&
  D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) &&
  decide (D.n ≤ 2904)

theorem faceOK_spec {c : ℕ} {A : List Sel} (h : faceOK c A = true) :
    ∃ ar km t, evenTemplates[c]? = some (ar, km, t) ∧ A.length = ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOK at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template.** -/
theorem stock_valid (D : Data) (hc : stockCheck D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', evenTemplates[l.1]? = some e') ∧ ∃ v, nativeSpell? false l = some v := by
  unfold stockCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOK_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome false _ ar km t (by simpa using ht)
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

/-! ## 3. A successful spelling begins `c43-r1-BF<k>` -/

/-- `spell_head` when `nativeSpell?` succeeds. -/
theorem spell_head_some (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat)
    (km : Bool) (ht : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) (v : String) (hv : nativeSpell? odd l = some v) :
    ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  rw [hv, Option.getD_some]
  have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
  have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
  have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
  have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
    rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨R, rfl⟩
    · exact replace_keep _ R "{0}" x (by decide) n0
    · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
      rw [h1]
      exact replace_keep _ R1 "{1}" y (by decide) n1
  obtain ⟨R1, rfl⟩ := hkeep
  exact side_bf d Q R1 hQ.2.1 hQ.2.2

/-- Every template begins `c43-r1-BF0` and a head without `{`, `B`, `F`. -/
theorem template_head (odd : Bool) (c : Nat) (e : Nat × Bool × String)
    (h : (if odd then oddTemplates else evenTemplates)[c]? = some e) :
    ∃ Q R, NoB Q ∧ e.2.2 = "c43-r1-BF0" ++ Q ++ R := by
  obtain ⟨ar, km, t⟩ := e
  rcases template_lookup_cases odd c ar km t h with
    ⟨qc, hq, R, rfl⟩ | ⟨sh, hsh, -, -, -, hts⟩
  · obtain ⟨h1, h2, h3⟩ := qHeads_noByte qc hq
    exact ⟨String.ofList qc, R, ⟨h1, h2, h3⟩, rfl⟩
  · obtain ⟨⟨P1, P2, P3, -⟩, -, -, -⟩ := storeShapes_fields odd sh hsh
    refine ⟨headS (String.ofList sh.2.1), "{0}" ++ (midS (String.ofList sh.2.1)
      (String.ofList sh.2.2.1) (String.ofList sh.2.2.2.1) ++
      ("{1}" ++ endS (String.ofList sh.2.2.2.2))), noB_headS ⟨P1, P2, P3⟩, ?_⟩
    exact shape_split _ _ _ _ t hts

/-- **A spelled label of a template class is in the side's BF namespace.** -/
theorem spell_bf_of_some (odd : Bool) (d : Fin 4) (l : Label) (e : Nat × Bool × String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e) (v : String)
    (hv : nativeSpell? odd l = some v) :
    ∃ rest, spell d (odd, l) = "c43-r1-BF" ++ toString d.val ++ rest := by
  obtain ⟨Q, R, hQ, hR⟩ := template_head odd l.1 e ht
  obtain ⟨ar, km, t⟩ := e
  simp only at hR
  subst hR
  obtain ⟨R', hR'⟩ := spell_head_some odd d l Q R ar km ht hQ v hv
  refine ⟨Q ++ R', ?_⟩
  rw [hR', show ("c43-r1-BF" : String) = "c43-r1-" ++ "BF" by decide]
  simp only [String.append_assoc]

/-! ## 4. H0 -/

/-- **H0 for a table passing the stock check.** -/
theorem stock_digitBF (D : Data) (hc : stockCheck D = true) (d : Fin 4) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    ∃ rest, spell d (false, l) = "c43-r1-BF" ++ toString d.val ++ rest := by
  obtain ⟨⟨e, he⟩, v, hv⟩ := stock_valid D hc l hl
  exact spell_bf_of_some false d l e (by simpa using he) v hv

theorem stockCheck_BF : stockCheck BF.data = true := by decide +kernel

/-- `stockCheck` reads the shapes, the extras, the key table, the state count and the option
targets: it holds on a data with the stock and key table of a checked data whose option targets
are states. -/
theorem stockCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (hk : D.keyTable = E.keyTable) (hn : D.n = E.n)
    (ho : D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true)
    (hE : stockCheck E = true) : stockCheck D = true := by
  unfold stockCheck at hE ⊢
  rw [hs, he, hk, hn, ho, Bool.and_true]
  simp only [Bool.and_eq_true] at hE ⊢
  exact ⟨hE.1.1, hE.2⟩

/-- The option-target part of `stockCheck`. -/
theorem stockCheck_opts {D : Data} (h : stockCheck D = true) :
    D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true := by
  unfold stockCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The six replacement rows of the side digit target states. -/
theorem sideRows_targets :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true := by
  decide

/-! The tables of sides `1`, `2`, `3` have the stock, key table and state count of `BF`, and their
six replacement rows target states. -/

theorem stockCheck_BF1e : stockCheck BF1e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    Tile.Construction.Select.ReachTable.keyTable_BF1e Tile.Construction.Select.ReachTable.n_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF2e : stockCheck BF2e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    Tile.Construction.Select.ReachTable.keyTable_BF2e Tile.Construction.Select.ReachTable.n_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF3e : stockCheck BF3e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    Tile.Construction.Select.ReachTable.keyTable_BF3e Tile.Construction.Select.ReachTable.n_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

end Tile.Construction.Select.StoreSpelling

#print axioms Tile.Construction.Select.StoreSpelling.stock_digitBF
#print axioms Tile.Construction.Select.StoreSpelling.stockCheck_BF
