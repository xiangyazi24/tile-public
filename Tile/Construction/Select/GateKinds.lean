/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.LaunchHeadSep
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
# The even gate launch: who spells it, and which stock tile carries it

Label facts behind `Tile.Construction.Select.Confine.Facts.gateKinds` (field 8, `take_last`): a
side-`k` SELECT tile carrying the even gate port (the framed spelling of the even launch `(5, [3])`,
station `H.sel`) is the `LU` tile of a row from state `3`.

* `even_eq_launch3`: an even label spelled like `(5, [3])` is `(5, [3])`. The even templates
  separate from the head `P5 = :north[north17[base,lo[e,e:k` (`headsE5`), except `5, 91, 92, 93`
  (`…lo[e,e:k{0},3|0|1|2]]]`); for those the spelling is exact and the comma-separated last
  field and the station name decide (`stationNames_sel`).
* `launch3_tile`: an even stock tile with a face `(5, [3])` is the slot-`0` tile of a row from
  state `3`: class `5` occurs only on slot `0`'s `-z` face (source state) and on `+z` faces with
  the target state, no row targets state `3`, and no extra carries class `5` (`gateCheck`, one
  `decide +kernel` per even table).

Odd and keyed tiles never carry it: `launch_noOdd`, `launch_noKeyed` at `t = 3`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)
open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-! ## 1. Station name `H.sel` -/

theorem stationNames_sel (n : Nat) (h : stationNames[n]? = some "H.sel") : n = 3 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have hsel : a = .sel := by
    cases a with
    | q k => exact absurd ht (stateName_text_ne_q k _ (by decide))
    | sel => rfl
    | al | pa | out => simp [StateName.text] at ht
  subst hsel
  have hn := stationStateNames_hdr_index n .sel (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

theorem stationNames_three : stationNames[3]'(by rw [stationNames_size]; omega) = "H.sel" := by
  simp [stationNames, stationStateNames, StateName.text]

theorem stationName_comma (n : Nat) (h : n < stationNames.size) :
    ',' ∉ (stationNames[n]'h).toList := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_comma _

/-- The even gate launch, spelled. -/
theorem launch3_exact (k : Fin 4) :
    spell k (false, (5, [3])) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.sel" ++ ",3]]]"))) := by
  rw [launch_exact k 3 (by rw [stationNames_size]; omega), stationNames_three]

/-! ## 2. Arity-one inversion -/

/-- `nativeSpell_one_inv` with station names. -/
theorem nativeSpell_one_inv_station (odd : Bool) (l : Label) (t : String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (1, false, t))
    (hv : nativeSpell? odd l = some v) :
    ∃ (a : Nat) (ha : a < stationNames.size), l.2 = [a] ∧
      v = t.replace "{0}" (stationNames[a]'ha) := by
  unfold nativeSpell? at hv
  generalize (if odd then oddTemplates else evenTemplates) = T at ht hv
  generalize (if odd then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht] at hv
  simp only [Bool.false_eq_true, ↓reduceIte] at hv
  generalize stationNames = N at hv ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases hv
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact ⟨a, ha, rfl, (Option.some.inj hv).symm⟩
  · cases rest <;> cases hv

/-! ## 3. Even templates and the head `P5` -/

/-- The heads of the even spellings after `c43-r1-BF0`, separated from `P5`, but the
templates `5, 91, 92, 93`. -/
def headsE5 : List (List Char) :=
  [[':', 'e'], [':', 'g'], nbChars ++ ['b'], nbChars ++ ['c'], nbChars ++ ['d'],
    nbChars ++ ['e'], nbChars ++ ['l', 'n'], nbChars ++ ['l', 'o', '[', 'o'], nbChars ++ ['n'],
    nbChars ++ ['q'], nbChars ++ ['r'], nbChars ++ ['s'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- Every template of parity `odd` but the listed classes begins `c43-r1-BF0` and a head. -/
def tmplHeadsExcOK (odd : Bool) (heads : List (List Char)) (exc : List Nat) : Bool :=
  allIdx (fun c e => decide (c ∈ exc) ||
      match asciiDecode (e : Nat × Bool × String).2.2.toByteArray.data.toList with
      | none => false
      | some cs => headListOK heads cs) 0
    (if odd then oddTemplates else evenTemplates).toList

theorem tmplHeadsE5 : tmplHeadsExcOK false headsE5 [5, 91, 92, 93] = true := by decide +kernel

theorem privHeadsE5 : privHeadsOK false headsE5 [] = true := by decide +kernel

theorem headsE5_noB : ∀ h ∈ headsE5, NoB (String.ofList h) := by decide +kernel
theorem sepE5 : ∀ h ∈ headsE5, ¬ h <+: P5.toList ∧ ¬ P5.toList <+: h := by decide +kernel

theorem evenTemplates_91 :
    evenTemplates[91]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",0]]]")) := by
  decide +kernel
theorem evenTemplates_92 :
    evenTemplates[92]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",1]]]")) := by
  decide +kernel
theorem evenTemplates_93 :
    evenTemplates[93]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",2]]]")) := by
  decide +kernel

/-- An exact arity-one even launch-shaped spelling equal to the gate launch is the gate launch. -/
theorem launch_shape_eq (k : Fin 4) (l : Label) (v : String) (B : String) (D : Char)
    (hB : B = "," ++ String.singleton D ++ "]]]") (hD : D = '3' ∨ D = '0' ∨ D = '1' ∨ D = '2')
    (ht : evenTemplates[l.1]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ B)))
    (hv : nativeSpell? false l = some v)
    (h : spell k (false, l) = spell k (false, (5, [3]))) : D = '3' ∧ l.2 = [3] := by
  obtain ⟨a, ha, hl2, rfl⟩ := nativeSpell_one_inv_station false l _ v (by simpa using ht) hv
  have hs : spell k (false, l) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[a] ++ B))) := by
    unfold spell
    rw [hv, Option.getD_some]
    exact spell_one_exact k P5 B _ P5_noB (by subst hB; rcases hD with
                                                rfl | rfl | rfl | rfl <;> decide)
      (stationName_noB a ha) (by decide)
      (by subst hB; rw [String.utf8ByteSize_append, String.utf8ByteSize_append]
          have : 0 < ("," : String).utf8ByteSize := by decide
          omega)
  rw [hs, launch3_exact] at h
  simp only [String.append_right_inj] at h
  subst hB
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_singleton] at hl
  have hl' : (stationNames[a]).toList ++ ',' :: (D :: [']', ']', ']']) =
      "H.sel".toList ++ ',' :: ['3', ']', ']', ']'] := by
    simpa using hl
  obtain ⟨h1, h2⟩ := sep_inj ',' _ _ _ _ (stationName_comma a ha) (by decide) hl'
  have hD3 : D = '3' := (List.cons.inj h2).1
  refine ⟨hD3, ?_⟩
  rw [hl2, stationNames_sel a (by rw [Array.getElem?_eq_getElem ha, String.toList_injective h1])]

/-- **An even label spelled like the gate launch is the gate launch.** -/
theorem even_eq_launch3 (k : Fin 4) (l : Label) (v : String) (hv : nativeSpell? false l = some v)
    (h : spell k (false, l) = spell k (false, (5, [3]))) : l = (5, [3]) := by
  have hL := launch3_exact k
  rcases nativeSpell_some false l v hv with ⟨ar, km, t, htm, -⟩ | ⟨j, hj⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at htm
    by_cases hc : l.1 ∈ [5, 91, 92, 93]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨c, vs⟩ := l
      simp only at hc htm ⊢
      rcases hc with rfl | rfl | rfl | rfl
      · obtain ⟨-, h2⟩ := launch_shape_eq k (5, vs) v _ '3' rfl (Or.inl rfl) evenTemplates_5 hv h
        simp only at h2
        rw [h2]
      · obtain ⟨h1, -⟩ := launch_shape_eq k (91, vs) v _ '0' rfl (Or.inr (Or.inl rfl))
          evenTemplates_91 hv h
        exact absurd h1 (by decide)
      · obtain ⟨h1, -⟩ := launch_shape_eq k (92, vs) v _ '1' rfl (Or.inr (Or.inr (Or.inl rfl)))
          evenTemplates_92 hv h
        exact absurd h1 (by decide)
      · obtain ⟨h1, -⟩ := launch_shape_eq k (93, vs) v _ '2' rfl (Or.inr (Or.inr (Or.inr rfl)))
          evenTemplates_93 hv h
        exact absurd h1 (by decide)
    · exfalso
      have h1 := allIdx_get _ 0 _ l.1 _ tmplHeadsE5 (by rw [Array.getElem?_toList]; simpa using htm)
      rw [Nat.zero_add] at h1
      rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
      · exact hc (of_decide_eq_true h2)
      · dsimp only at h2
        split at h2
        · cases h2
        · rename_i cs hcs
          obtain ⟨hd, hm, R, hR⟩ := headListOK_spec (asciiDecode_toList t cs hcs) h2
          subst hR
          obtain ⟨R', hR'⟩ := spell_head_some false k l _ R ar km (by simpa using htm)
            (headsE5_noB hd hm) v hv
          have hl := congrArg String.toList (hR'.symm.trans (h.trans hL))
          simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
          obtain ⟨s1, s2⟩ := sepE5 hd hm
          exact prefix_contra (List.append_cancel_left (List.append_cancel_left
            (List.append_cancel_left hl))) s1 s2
  · exfalso
    have hsp : spell k (false, l) = sideSpell k v := by
      unfold spell
      rw [hv, Option.getD_some]
    have hB : ("c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.sel" ++ ",3]]]")))).toList =
        ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ ('F' :: ((toString k.val).toList ++
          (P5.toList ++ ("H.sel" ++ ",3]]]").toList))) := by
      simp [String.toList_append]
    have hmem : v ∈ evenPrivate.toList := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hj
      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)
    have h1 := List.all_eq_true.mp privHeadsE5 _ (by simpa using hmem)
    rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
    · simp at h2
    · split at h2
      · cases h2
      · rename_i cs hcs
        have ht := asciiDecode_toList v cs hcs
        rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
        · rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
          · obtain ⟨hd, hm, R, rfl⟩ := headListOK_spec ht h4
            obtain ⟨R', hR'⟩ := side_bf k _ R (headsE5_noB hd hm).2.1 (headsE5_noB hd hm).2.2
            have hl := congrArg String.toList ((hR'.symm.trans hsp.symm).trans (h.trans hL))
            simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
            obtain ⟨s1, s2⟩ := sepE5 hd hm
            exact prefix_contra (List.append_cancel_left (List.append_cancel_left
              (List.append_cancel_left hl))) s1 s2
          · obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h4
            obtain ⟨R', hR'⟩ := side_fup k R
            have hl := congrArg String.toList
              ((hR'.symm.trans ((congrArg (sideSpell k) hR).symm.trans hsp.symm)).trans
                  (h.trans hL))
            rw [hB, String.toList_append] at hl
            exact prefix_contra hl (by decide) (by decide)
        · obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h3
          obtain ⟨R', hR'⟩ := side_keep k "c43-r1-n" R (by decide +kernel) (by decide +kernel)
          have hl := congrArg String.toList
            ((hR'.symm.trans ((congrArg (sideSpell k) hR).symm.trans hsp.symm)).trans (h.trans hL))
          rw [hB, String.toList_append] at hl
          exact prefix_contra hl (by decide) (by decide)

/-! ## 4. Class `5` in the even stock -/

/-- Class `5` sits only on slot `0` with the source state or with the target state; no extra
carries class `5`; no row targets state `3`. -/
def gateCheck (D : Data) : Bool :=
  (shapes.all fun bb => allIdx (fun j x => (directions 3).all fun q =>
      match (x : Slot).2.1.face q with
      | some f => !decide (f.1 = 5) || (decide (j = 0) && decide (f.2 = [Sel.s])) ||
          decide (f.2 = [Sel.t])
      | none => true) 0 (D.slots bb.1 bb.2)) &&
  (D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | some L => !decide (L.1 = 5)
    | none => true) &&
  D.optTable.all (fun os => os.all fun o => !decide (o.2 = 3))

theorem gateCheck_BF : gateCheck BF.data = true := by decide +kernel

/-- `gateCheck` reads the shapes, the extras and the option targets: it holds on a data with
the shapes and extras of a checked data whose option targets avoid state `3`. -/
theorem gateCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (ho : D.optTable.all (fun os => os.all fun o => !decide (o.2 = 3)) = true)
    (hE : gateCheck E = true) : gateCheck D = true := by
  unfold gateCheck at hE ⊢
  rw [hs, he, ho, Bool.and_true]
  rw [Bool.and_eq_true] at hE
  exact hE.1

/-- The option-target part of `gateCheck`. -/
theorem gateCheck_opts {D : Data} (h : gateCheck D = true) :
    D.optTable.all (fun os => os.all fun o => !decide (o.2 = 3)) = true := by
  unfold gateCheck at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- The six replacement rows of the side digit do not target state `3`. -/
theorem sideRows_avoid3 :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => !decide (o.2 = 3)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => !decide (o.2 = 3)) = true := by
  decide

/-! The tables of sides `1`, `2`, `3` have the shapes and extras of `BF`, and their six
replacement rows do not target state `3`. -/

theorem gateCheck_BF1e : gateCheck BF1e.data = true :=
  gateCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (gateCheck_opts gateCheck_BF)
        sideRows_avoid3.1
      sideRows_avoid3.2)
    gateCheck_BF
theorem gateCheck_BF2e : gateCheck BF2e.data = true :=
  gateCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (gateCheck_opts gateCheck_BF)
        sideRows_avoid3.1
      sideRows_avoid3.2)
    gateCheck_BF
theorem gateCheck_BF3e : gateCheck BF3e.data = true :=
  gateCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (gateCheck_opts gateCheck_BF)
        sideRows_avoid3.1
      sideRows_avoid3.2)
    gateCheck_BF

/-- **An even stock tile with a face `(5, [3])` is the slot-`0` tile of a row from state `3`.** -/
theorem launch3_tile (D : Data) (hc : gateCheck D = true) (s : PTile) (hs : s ∈ D.stock)
    (e : Direction 3) (he : s e = some (5, [3])) :
    ∃ (bb bp : Bool) (y : Slot) (r : Row), (D.slots bb bp)[0]? = some y ∧ r ∈ D.rows ∧
      r.b = bb ∧ r.bp = bp ∧ r.s = 3 ∧ s = D.tile y.2.1 r := by
  unfold gateCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hslots, hextras⟩, htg⟩ := hc
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    unfold Data.tile at he
    obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
    have hbb : (r.b, r.bp) ∈ shapes := by cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := allIdx_get _ 0 _ j x (hslots _ hbb) hj
    rw [Nat.zero_add] at h1
    have h2 := List.all_eq_true.mp h1 e (mem_directions e)
    rw [hf] at h2
    obtain ⟨c, A⟩ := f
    simp only [Prod.mk.injEq] at hfe
    obtain ⟨rfl, hA⟩ := hfe
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_true_eq_false, false_or] at h2
    rcases h2 with ⟨rfl, rfl⟩ | rfl
    · simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hA
      exact ⟨r.b, r.bp, x, r, hj, hr, rfl, rfl, hA, rfl⟩
    · exfalso
      simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hA
      obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        have := htg os (List.mem_of_getElem? hget) o ho
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this (hto ▸ hA)
  · exfalso
    have h1 := hextras s hs e (mem_directions e)
    rw [he] at h1
    simp at h1

end Tile.Construction.Select.StoreSpelling

#print axioms Tile.Construction.Select.StoreSpelling.even_eq_launch3
#print axioms Tile.Construction.Select.StoreSpelling.launch3_tile
