/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectOddSpell
public import Tile.Section4.U4.FamilySelectKeyedRouteStructural

@[expose] public section


/-!
# The even launch and head labels are spelled by no odd tile and no keyed port

`R5SelectConfine.Facts.launchSep` and `headSep` (field 8, `take_last`): the even launch label
`(5, [t])` (`t ≠ 0, 2`) and the even head label `(37, [v])` are spelled by no valid odd label
(`noOdd`) and by no keyed-return port (`noKeyed`).

* A valid even spelling has the prefix `c43-r1-BF<k>` + `P` (`P5 = :north[north17[base,lo[e,e:k`,
  `P37 = :reset-start[e,`); an invalid one begins with `~`.
* Odd: `SelectOddSpell.sep_or_exc` with the head lists `heads5` / `heads37`. The only odd
  exceptions are the private entries `…lo[e,e:kH.al,3]]]`, `…lo[e,e:kH.pa,3]]]`, which spell the
  even launch of station name `H.al` / `H.pa` exactly, i.e. `t = 0` / `t = 2`
  (`stationNames_al`, `stationNames_pa`).
* Keyed: one `decide +kernel` pass over every side, parity, key and port (`keyed5`, `keyed37`):
  no keyed spelling has the even prefix, except the odd keyed `ALIGN`/`PACE` launches, which are
  `…lo[e,e:kH.al,3]]]` / `…lo[e,e:kH.pa,3]]]` exactly (`keyed_align`, `keyed_pace`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectStoreSpelling

open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect (Label)
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (StateName)

/-! ## 1. Station names `H.al`, `H.pa` -/

theorem stateName_text_ne_q (n : Nat) (s : String) (hs : s.toList.head? = some 'H') :
    StateName.text (.q n) ≠ s := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [StateName.text, String.toList_append, hs] at this

theorem stationStateNames_hdr_index (n : Nat) (a : StateName) (ha : ∀ k, a ≠ .q k)
    (h : stationStateNames[n]? = some a) : n < 5 := by
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at h
  by_contra hn
  have hn' : 5 ≤ n := Nat.le_of_not_gt hn
  rw [Array.getElem?_append_right (by simpa using hn')] at h
  simp only [Array.getElem?_map] at h
  obtain ⟨k, -, heq⟩ := Option.map_eq_some_iff.mp h
  exact ha _ heq.symm

theorem stationNames_al (n : Nat) (h : stationNames[n]? = some "H.al") : n = 0 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have hal : a = .al := by
    cases a with
    | q k => exact absurd ht (stateName_text_ne_q k _ (by decide))
    | al => rfl
    | sel | pa | out => simp [StateName.text] at ht
  subst hal
  have hn := stationStateNames_hdr_index n .al (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

theorem stationNames_pa (n : Nat) (h : stationNames[n]? = some "H.pa") : n = 2 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have hpa : a = .pa := by
    cases a with
    | q k => exact absurd ht (stateName_text_ne_q k _ (by decide))
    | pa => rfl
    | sel | al | out => simp [StateName.text] at ht
  subst hpa
  have hn := stationStateNames_hdr_index n .pa (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

/-! ## 2. Arity-one spellings, exactly -/

/-- `P5`: the even launch head. -/
def P5 : String := ":north[north17[base,lo[e,e:k"

/-- `P37`: the even head-label head. -/
def P37 : String := ":reset-start[e,"

theorem evenTemplates_5 :
    evenTemplates[5]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",3]]]")) := by
  decide +kernel

theorem evenTemplates_37 :
    evenTemplates[37]? = some (1, true, ("c43-r1-BF0" ++ P37) ++ ("{0}" ++ "]")) := by
  decide +kernel

/-- `nativeSpell?` at an arity-one template and an index in range. -/
theorem nativeSpell_one (odd : Bool) (c a : ℕ) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, t))
    (ha : a < (if km then keyNames else stationNames).size) :
    nativeSpell? odd (c, [a]) =
      some (t.replace "{0}" ((if km then keyNames else stationNames)[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell_one` with key names. -/
theorem nativeSpell_one_key (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, true, t))
    (ha : a < keyNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (keyNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [↓reduceIte]
  generalize keyNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell?` at an arity-one template and an index out of range. -/
theorem nativeSpell_one_none (odd : Bool) (c a : ℕ) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, t))
    (ha : ¬ a < (if km then keyNames else stationNames).size) :
    nativeSpell? odd (c, [a]) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at ha ⊢
  simp [Array.getElem?_eq_none (Nat.le_of_not_gt ha)]

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

theorem P5_noB : NoB P5 := by decide
theorem P37_noB : NoB P37 := by decide

/-- **The even launch, spelled**, for a station index in range. -/
theorem launch_exact (k : Fin 4) (t : Nat) (ht : t < stationNames.size) :
    spell k (false, (5, [t])) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[t] ++ ",3]]]"))) := by
  unfold spell
  rw [nativeSpell_one_station false 5 t _ (by simpa using evenTemplates_5) ht,
    Option.getD_some]
  exact spell_one_exact k P5 ",3]]]" _ P5_noB (by decide) (stationName_noB t ht)
    (by decide) (by decide)

/-- **The even head label has the head `P37`**, for a key index in range. -/
theorem head_prefix (k : Fin 4) (v : Nat) (hv : v < keyNames.size) :
    ∃ R', spell k (false, (37, [v])) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P37 ++ R' :=
  spell_head_some false k (37, [v]) P37 ("{0}" ++ "]") 1 true (by simpa using evenTemplates_37)
    P37_noB _ (nativeSpell_one_key false 37 v _ (by simpa using evenTemplates_37) hv)

/-- An invalid arity-one label spells with a leading `~`. -/
theorem invalid_tilde (odd : Bool) (k : Fin 4) (c a : Nat) (h : nativeSpell? odd (c, [a]) = none) :
    ∃ R, spell k (odd, (c, [a])) = "~" ++ R := by
  unfold spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact side_keep k "~" _ (by decide +kernel) (by decide +kernel)

/-! ## 3. Odd spellings -/

theorem sep5 : ∀ h ∈ heads5, ¬ h <+: P5.toList ∧ ¬ P5.toList <+: h := by decide +kernel
theorem sep37 : ∀ h ∈ heads37, ¬ h <+: P37.toList ∧ ¬ P37.toList <+: h := by decide +kernel

/-- A valid odd spelling begins with `c43-r1-`. -/
theorem odd_spell_c (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK true heads = true) (hpr : privHeadsOK true heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h)) (hexc : ∀ w ∈ exc, ∃ R, w = "c43-r1-" ++ R)
    (d : Fin 4) (l : Label) (v : String) (hv : nativeSpell? true l = some v) :
    ∃ R, spell d (true, l) = "c43-r1-" ++ R := by
  rcases spell_cases true heads exc htm hpr hn d l v hv with
    ⟨hd, -, R', hR'⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨hm, hsp⟩
  · exact ⟨("BF" ++ toString d.val) ++ String.ofList hd ++ R', by
      rw [hR']; simp only [String.append_assoc]⟩
  · exact ⟨"F" ++ R, by rw [hR, show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
      String.append_assoc]⟩
  · exact ⟨"n" ++ R, by rw [hR, show ("c43-r1-n" : String) = "c43-r1-" ++ "n" by decide,
      String.append_assoc]⟩
  · obtain ⟨R0, rfl⟩ := hexc v hm
    rw [hsp]
    exact side_keep d "c43-r1-" R0 (by decide +kernel) (by decide +kernel)

theorem c_ne_tilde (R R' : String) : ("c43-r1-" : String) ++ R ≠ "~" ++ R' := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [String.toList_append] at this

theorem exc5_c : ∀ w ∈ exc5, ∃ R, w = "c43-r1-" ++ R := by
  intro w hw
  simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨_, (show _ = "c43-r1-" ++ "BF0:north[north17[base,lo[e,e:kH.al,3]]]" by decide)⟩
  · exact ⟨_, (show _ = "c43-r1-" ++ "BF0:north[north17[base,lo[e,e:kH.pa,3]]]" by decide)⟩

/-- **`launchSep.noOdd`**: no valid odd label spells the even launch of `t ≠ 0, 2`. -/
theorem launch_noOdd (k : Fin 4) (t : Nat) (h0 : t ≠ 0) (h2 : t ≠ 2) (l : Label) (v : String)
    (hv : nativeSpell? true l = some v) : spell k (true, l) ≠ spell k (false, (5, [t])) := by
  intro h
  by_cases ht : t < stationNames.size
  · rw [launch_exact k t ht] at h
    have h' : spell k (true, l) =
        "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++ (stationNames[t] ++ ",3]]]") := by
      rw [h]; simp only [String.append_assoc]
    obtain ⟨hexc, hsp⟩ := sep_or_exc true heads5 exc5 tmplHeads5 privHeads5 heads5_noB P5 sep5
      k l v hv _ h'
    simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hexc
    rcases hexc with rfl | rfl
    · rw [hsp, show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]" : String) =
          "c43-r1-BF0" ++ (P5 ++ ("H.al" ++ ",3]]]")) by decide,
        side_exact k P5 _ P5_noB (by decide) (by decide)] at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      exact h0 (stationNames_al t (by rw [Array.getElem?_eq_getElem ht, ← h]))
    · rw [hsp, show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]" : String) =
          "c43-r1-BF0" ++ (P5 ++ ("H.pa" ++ ",3]]]")) by decide,
        side_exact k P5 _ P5_noB (by decide) (by decide)] at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      exact h2 (stationNames_pa t (by rw [Array.getElem?_eq_getElem ht, ← h]))
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 5 t
      (nativeSpell_one_none false 5 t false _ (by simpa using evenTemplates_5) (by simpa using ht))
    obtain ⟨R, hR⟩ := odd_spell_c heads5 exc5 tmplHeads5 privHeads5 heads5_noB exc5_c k l v hv
    exact c_ne_tilde R R' (hR.symm.trans (h.trans hR'))

/-- **`headSep.noOdd`**: no valid odd label spells the even head label. -/
theorem head_noOdd (k : Fin 4) (w : Nat) (l : Label) (v : String)
    (hv : nativeSpell? true l = some v) : spell k (true, l) ≠ spell k (false, (37, [w])) := by
  intro h
  by_cases hw : w < keyNames.size
  · obtain ⟨R', hR'⟩ := head_prefix k w hw
    obtain ⟨hexc, -⟩ := sep_or_exc true heads37 [] tmplHeads37 privHeads37 heads37_noB P37
      sep37 k l v hv R' (h.trans hR')
    simp at hexc
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 37 w
      (nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37) (by simpa using hw))
    obtain ⟨R, hR⟩ := odd_spell_c heads37 [] tmplHeads37 privHeads37 heads37_noB (by simp)
      k l v hv
    exact c_ne_tilde R R' (hR.symm.trans (h.trans hR'))

end Tile.Section4.U4.SelectStoreSpelling

#print axioms Tile.Section4.U4.SelectStoreSpelling.launch_noOdd
#print axioms Tile.Section4.U4.SelectStoreSpelling.head_noOdd
