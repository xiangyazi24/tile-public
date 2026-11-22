/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StockSpell
public import Tile.Construction.Passes.Cbp.Elbow
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# Odd and keyed SELECT spellings never spell an even launch or head label

Two `StaticSel` components of field 8 (`take_last`), `launchSep` and `headSep`, say that the even
launch label `(5, [t])` (`t ≠ 0, 2`) and the even head label `(37, [v])` are spelled by no odd
(elbowed) stock tile on the receiving face and by no keyed-return port
(`Tile.Construction.Select.Confine.NoOddKeyed`).

* **Odd stock validity** (`stock_validP`, `stockCheckP true`): as
  `Tile.Construction.Select.StockSpell` for the elbowed odd stock (`Data.elbow`), against
  `oddTemplates`.
* **Head lists** (`tmplHeadsOK`, `privHeadsOK`): every odd template begins `c43-r1-BF0` and a
  head of a given list; every odd private entry too, or `c43-r1-FUP0`, `c43-r1-n`, or is one of the
  listed exceptions. One `decide +kernel` check per list.
* **Separation** (`spell_cases`): a valid odd spelling begins `c43-r1-BF<d>` and a listed head,
  `c43-r1-F`, `c43-r1-n`, or is an exception's side spelling.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-! ## 1. Stock validity for either parity -/

/-- A symbolic face `(c, A)` fits its template of parity `odd`. -/
def faceOKP (odd : Bool) (c : ℕ) (A : List Sel) : Bool :=
  match (if odd then oddTemplates else evenTemplates)[c]? with
  | some (ar, km, _) =>
      decide (A.length = ar) && decide (ar ≤ 2) &&
        (if km then A.all (fun a => decide (a = Sel.key)) else A.all
                                                                (fun a => decide (a ≠ Sel.key)))
  | none => false

/-- **The stock check** of a table of parity `odd`: slot faces fit, extras spell from templates,
values are in range. -/
def stockCheckP (odd : Bool) (D : Data) : Bool :=
  (shapes.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
    match x.2.1.face q with
    | none => true
    | some f => faceOKP odd f.1 f.2) &&
  (D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | none => true
    | some L => ((if odd then oddTemplates else evenTemplates)[L.1]?).isSome &&
                    (nativeSpell? odd L).isSome) &&
  D.keyTable.all (fun k => decide (k < 2912)) &&
  D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) &&
  decide (D.n ≤ 2904)

theorem faceOKP_spec {odd : Bool} {c : ℕ} {A : List Sel} (h : faceOKP odd c A = true) :
    ∃ ar km t, (if odd then oddTemplates else evenTemplates)[c]? = some (ar, km, t) ∧ A.length =
        ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOKP at h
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

/-- **Every stock label is spelled from a template** (either parity). -/
theorem stock_validP (odd : Bool) (D : Data) (hc : stockCheckP odd D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', (if odd then oddTemplates else evenTemplates)[l.1]? = some e') ∧ ∃ v,
        nativeSpell? odd l = some v := by
  unfold stockCheckP at hc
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
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOKP_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome odd _ ar km t ht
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


theorem stockCheckP_BF0o : stockCheckP true BF0o.data.elbow = true := by decide +kernel

/-- **The stock check with other machine tables.**  The check reads the shapes and the extras
(kept by `Data.withTable`), the key table (here the base's), the option targets and the size; the
option targets of the new table are bounded by the size, and the base check bounds the size. -/
theorem stockCheckP_withTable (odd : Bool) (D : Data) (kt : List ℕ)
    (ot : List (List (Bool × ℕ))) (hD : stockCheckP odd D.elbow = true) (hk : kt = D.keyTable)
    (ho : ot.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
      l.all fun o => decide (o.2 < D.n)) = true) :
    stockCheckP odd (D.withTable kt ot).elbow = true := by
  subst hk
  unfold stockCheckP at hD ⊢
  simp only [Bool.and_eq_true] at hD ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := hD
  have hn : D.n ≤ 2904 := of_decide_eq_true h5
  refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩
  rw [List.all_eq_true] at ho ⊢
  intro os hos
  have h := ho os hos
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro o hoo
  have := h.2 o hoo
  omega

/-- The sides `1`, `2`, `3` are the `BF0o` stock with their own machine tables
(`BF{d}o.data_eq`, `keyTable_eq`, `data_opts`). -/
theorem stockCheckP_BF1o : stockCheckP true BF1o.data.elbow = true := by
  rw [BF1o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF1o.keyTable_eq BF1o.data_opts

theorem stockCheckP_BF2o : stockCheckP true BF2o.data.elbow = true := by
  rw [BF2o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF2o.keyTable_eq BF2o.data_opts

theorem stockCheckP_BF3o : stockCheckP true BF3o.data.elbow = true := by
  rw [BF3o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF3o.keyTable_eq BF3o.data_opts

/-! ## 2. Head lists -/

/-- `:north[north17[base,`. -/
def nbChars : List Char :=
  [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e',
    ',']

/-- `:reset-`. -/
def resetChars : List Char := [':', 'r', 'e', 's', 'e', 't', '-']

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from the even launch head
`:north[north17[base,lo[e,e:k`. -/
def heads5 : List (List Char) :=
  [[':', 'e'], [':', 'g'], nbChars ++ ['b'], nbChars ++ ['c'], nbChars ++ ['d'],
    nbChars ++ ['l', 'n'], nbChars ++ ['l', 'o', '[', 'o'], nbChars ++ ['n'], nbChars ++ ['o'],
    nbChars ++ ['q'], nbChars ++ ['r'], nbChars ++ ['s'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- The two odd private entries spelling an even-parity `H.sel`-free launch. -/
def exc5 : List String :=
  ["c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]",
    "c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]"]

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from the even head label's
`:reset-start[e,`. -/
def heads37 : List (List Char) :=
  [[':', 'e'], [':', 'g'], [':', 'n'], resetChars ++ ['a'], resetChars ++ ['l'],
    resetChars ++ ['s', 't', 'a', 'r', 't', '[', 'o'], resetChars ++ ['t'], resetChars ++ ['u'],
    resetChars ++ ['w']]

/-- `cs` begins with `c43-r1-BF0` and one of `heads`. -/
def headListOK (heads : List (List Char)) (cs : List Char) : Bool :=
  heads.any fun h => (bf0Chars ++ h).isPrefixOf cs

/-- Every template of parity `odd` begins with `c43-r1-BF0` and one of `heads`. -/
def tmplHeadsOK (odd : Bool) (heads : List (List Char)) : Bool :=
  (if odd then oddTemplates else evenTemplates).toList.all fun e =>
    match asciiDecode e.2.2.toByteArray.data.toList with
    | none => false
    | some cs => headListOK heads cs

/-- Every private entry of parity `odd` is an exception, or begins with `c43-r1-BF0` and one of
`heads`, or with `c43-r1-FUP0` or `c43-r1-n`. -/
def privHeadsOK (odd : Bool) (heads : List (List Char)) (exc : List String) : Bool :=
  (if odd then oddPrivate else evenPrivate).toList.all fun v =>
    decide (v ∈ exc) ||
    match asciiDecode v.toByteArray.data.toList with
    | none => false
    | some cs => headListOK heads cs || fupChars.isPrefixOf cs || lftChars.isPrefixOf cs

theorem tmplHeads5 : tmplHeadsOK true heads5 = true := by decide +kernel

theorem privHeads5 : privHeadsOK true heads5 exc5 = true := by decide +kernel

theorem tmplHeads37 : tmplHeadsOK true heads37 = true := by decide +kernel

theorem privHeads37 : privHeadsOK true heads37 [] = true := by decide +kernel

theorem heads5_noB : ∀ h ∈ heads5, NoB (String.ofList h) := by decide +kernel
theorem heads37_noB : ∀ h ∈ heads37, NoB (String.ofList h) := by decide +kernel

theorem headListOK_spec {s : String} {cs : List Char} {heads : List (List Char)}
    (ht : s.toList = cs) (h : headListOK heads cs = true) :
    ∃ hd ∈ heads, ∃ R, s = "c43-r1-BF0" ++ String.ofList hd ++ R := by
  obtain ⟨hd, hm, hp⟩ := List.any_eq_true.mp h
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp hp
  refine ⟨hd, hm, String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append, bf0Chars]

/-! ## 3. The cases of a valid spelling -/

/-- **A valid spelling** begins `c43-r1-BF<d>` and a listed head, or `c43-r1-F`, or `c43-r1-n`,
or is the side spelling of an exception. -/
theorem spell_cases (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h)) (d : Fin 4) (l : Label) (v : String)
    (hv : nativeSpell? odd l = some v) :
    (∃ h ∈ heads, ∃ R', spell d (odd, l) =
        "c43-r1-" ++ ("BF" ++ toString d.val) ++ String.ofList h ++ R') ∨
      (∃ R, spell d (odd, l) = "c43-r1-F" ++ R) ∨ (∃ R, spell d (odd, l) = "c43-r1-n" ++ R) ∨
      (v ∈ exc ∧ spell d (odd, l) = sideSpell d v) := by
  have hsp : spell d (odd, l) = sideSpell d v := by
    unfold spell
    rw [hv, Option.getD_some]
  rcases nativeSpell_some odd l v hv with ⟨ar, km, t, htm', -⟩ | ⟨j, hj⟩
  · left
    unfold tmplHeadsOK at htm
    have hmem : (ar, km, t) ∈ (if odd then oddTemplates else evenTemplates).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? htm')
    have h1 := List.all_eq_true.mp htm _ hmem
    dsimp only at h1
    split at h1
    · cases h1
    · rename_i cs hcs
      obtain ⟨hd, hm, R, hR⟩ := headListOK_spec (asciiDecode_toList t cs hcs) h1
      subst hR
      exact ⟨hd, hm, spell_head_some odd d l _ R ar km htm' (hn hd hm) v hv⟩
  · unfold privHeadsOK at hpr
    have hmem : v ∈ (if odd then oddPrivate else evenPrivate).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)
    have h1 := List.all_eq_true.mp hpr _ hmem
    rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true h2, hsp⟩))
    · split at h2
      · cases h2
      · rename_i cs hcs
        have ht := asciiDecode_toList v cs hcs
        rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
        · rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
          · left
            obtain ⟨hd, hm, R, rfl⟩ := headListOK_spec ht h4
            rw [hsp]
            exact ⟨hd, hm, side_bf d _ R (hn hd hm).2.1 (hn hd hm).2.2⟩
          · right; left
            obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h4
            rw [hsp, hR]
            exact side_fup d R
        · right; right; left
          obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h3
          rw [hsp, hR]
          exact side_keep d _ R (by decide +kernel) (by decide +kernel)

/-! ## 4. Separation from an even head -/

/-- **A valid odd spelling separated by its heads** from an even spelling with head `P` is an
exception. -/
theorem sep_or_exc (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h))
    (P : String) (hP : ∀ h ∈ heads, ¬ h <+: P.toList ∧ ¬ P.toList <+: h)
    (d : Fin 4) (l : Label) (v : String) (hv : nativeSpell? odd l = some v) (X : String)
    (h : spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ P ++ X) :
    v ∈ exc ∧ spell d (odd, l) = sideSpell d v := by
  have hhead : (("c43-r1-" : String) ++ ("BF" ++ toString d.val) ++ P ++ X).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ ('F' :: ((toString d.val).toList ++
        (P.toList ++ X.toList))) := by
    simp [String.toList_append]
  rcases spell_cases odd heads exc htm hpr hn d l v hv with
    ⟨hd, hm, R', hR'⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | hex
  · exfalso
    have hl := congrArg String.toList (hR'.symm.trans h)
    simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
    obtain ⟨h1, h2⟩ := hP hd hm
    exact prefix_contra (List.append_cancel_left (List.append_cancel_left
      (List.append_cancel_left hl))) h1 h2
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exact hex

end Tile.Construction.Select.StoreSpelling
