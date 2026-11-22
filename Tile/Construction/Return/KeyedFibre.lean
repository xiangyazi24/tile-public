/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.SpellFaithful2
import Tile.Construction.Passes.Out.BtermLiftJ
import Tile.Construction.Select.KeyedSep
import Tile.Construction.Select.PathSep
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Orientation.OddReset
import Tile.Construction.Passes.Out.HaltCensus
import Tile.Construction.Tower.EAvoid
import Tile.Construction.Passes.Cbp.Static45

/-!
# Whole-U* receivers of a keyed-return port (draft, part 1: strings)
-/

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem
  keyName parityName phaseName)

/-- The first characters of every non-launch stem. -/
def stemHeads : List (List Char) :=
  ["edge[".toList, "reset-tail-fork[".toList, "reset-lower[".toList, "reset-west-in[".toList,
    "reset-arrive[".toList, "reset-upper[".toList]

theorem stem_head (parity : Bool) (a : Port) (ha : a ≠ .launch) :
    ∃ h ∈ stemHeads, h <+: (stem parity a).toList := by
  cases a with
  | launch => exact absurd rfl ha
  | tailEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | tailFork => exact ⟨"reset-tail-fork[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetLower ph => exact ⟨"reset-lower[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | lowerEdge ph i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetWestIn => exact ⟨"reset-west-in[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | westEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetArrive => exact ⟨"reset-arrive[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetUpper => exact ⟨"reset-upper[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | headEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩


/-- `c43-r1-BF<k>` as characters. -/
def bfk (k : Fin 4) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', Char.ofNat (48 + k.val)]

theorem bfk_eq (k : Fin 4) : "c43-r1-BF".toList ++ Nat.toDigits 10 k.val = bfk k := by
  fin_cases k <;> decide

/-- A non-launch keyed spelling is `c43-r1-BF<k>:` followed by its stem and key. -/
theorem nonlaunch_list (k : Fin 4) (parity : Bool) (key : Key) (a : Port) (ha : a ≠ .launch) :
    (spell k parity key a).toList =
      bfk k ++ (':' :: ((stem parity a).toList ++ ('#' :: (keyName key).toList))) := by
  rw [Tile.Construction.Passes.Delay.SpellFaithful2.spell_nonlaunch k parity key a
      ha, ← List.append_assoc, bfk_eq]

theorem head_of_stemHead {h s : List Char} (hh : h ∈ stemHeads) (hp : h <+: s) :
    s.head? = some 'e' ∨ s.head? = some 'r' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [stemHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The character after `c43-r1-BF<k>:` of a non-launch keyed spelling is `e` or `r`. -/
theorem nonlaunch_char11 (k : Fin 4) (parity : Bool) (key : Key) (a : Port) (ha : a ≠ .launch)
    (rest : List Char) :
    ((spell k parity key a).toList ++ rest)[11]? = some 'e' ∨
      ((spell k parity key a).toList ++ rest)[11]? = some 'r' := by
  rw [nonlaunch_list k parity key a ha]
  obtain ⟨h, hh, hp⟩ := stem_head parity a ha
  have hs := head_of_stemHead hh (hp.trans (List.prefix_append _ (('#' :: (keyName key).toList))))
  cases hst : (stem parity a).toList with
  | nil => rw [hst] at hs; simp at hs
  | cons c cs =>
    rw [hst] at hs
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hs
    fin_cases k <;> simp [bfk, hs]

/-- No keyed launch spells like a non-launch keyed port. -/
theorem launch_ne_nonlaunch (k : Fin 4) (p p' : Bool) (κ κ' : Key) (b : Port) (hb : b ≠ .launch) :
    launchSpell k p κ ≠ spell k p' κ' b := by
  intro h
  have h11 := nonlaunch_char11 k p' κ' b hb []
  have h7 : (spell k p' κ' b).toList[7]? = some 'B' := by
    rw [nonlaunch_list k p' κ' b hb]; fin_cases k <;> rfl
  rw [List.append_nil, ← h] at h11
  rw [← h] at h7
  revert h11 h7
  fin_cases k <;> cases p <;> cases κ <;> decide +kernel

/-- The key names end in four distinct characters. -/
theorem keyName_last (κ κ' : Key) (X Y : List Char)
    (h : X ++ ('#' :: (keyName κ).toList) = Y ++ ('#' :: (keyName κ').toList)) :
    κ = κ' ∧ X = Y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons] at hr
  have hk : κ = κ' := by
    have hh := congrArg List.head? hr
    cases κ <;> cases κ' <;> simp [keyName] at hh ⊢
  subst hk
  exact ⟨rfl, List.append_cancel_right h⟩

/-- Stems determine parity and port. -/
theorem stem_full_inj (p p' : Bool) (a b : Port) (ha : a ≠ .launch) (hb : b ≠ .launch)
    (h : (stem p a).toList = (stem p' b).toList) : p = p' ∧ a = b := by
  cases p <;> cases p'
  · exact ⟨rfl, Tile.Construction.Passes.Delay.SpellFaithful2.stem_inj false a b ha hb h⟩
  · exfalso
    rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases b with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | simp [stem, parityName, phaseName] at h
  · exfalso
    rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases b with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | simp [stem, parityName, phaseName] at h
  · exact ⟨rfl, Tile.Construction.Passes.Delay.SpellFaithful2.stem_inj true a b ha hb h⟩

/-- **Keyed spelling is injective on non-launch ports**, jointly in parity, key and port. -/
theorem keyed_inj (k : Fin 4) (p p' : Bool) (κ κ' : Key) (a b : Port) (hb : b ≠ .launch)
    (h : spell k p κ a = spell k p' κ' b) : a = b ∧ p = p' ∧ κ = κ' := by
  have ha : a ≠ .launch := by
    rintro rfl
    exact launch_ne_nonlaunch k p p' κ κ' b hb h
  have hl := congrArg String.toList h
  rw [nonlaunch_list k p κ a ha, nonlaunch_list k p' κ' b hb] at hl
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hl
  obtain ⟨hk, hs⟩ := keyName_last κ κ' _ _ hl
  obtain ⟨hp, hab⟩ := stem_full_inj p p' a b ha hb hs
  exact ⟨hab, hp, hk⟩

/-! ## 2. Station-part labels never spell a keyed port, except the key heads' `+z` -/

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames
  stationNames evenPrivate oddPrivate)
open Tile.Construction.Select.Select

/-- An invalid label spells with a leading `~`. -/
theorem invalid_tilde_any (odd : Bool) (k : Fin 4) (l : Label) (h : nativeSpell? odd l = none) :
    ∃ R, Tile.Construction.Family.SelectSpelling.spell k (odd, l) = "~" ++ R := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact Tile.Construction.Select.StoreSpelling.side_keep k "~" _ (by decide +kernel)
      (by decide +kernel)

/-- A keyed spelling never begins with `~`. -/
theorem keyed_ne_tilde (k : Fin 4) (p : Bool) (κ : Key) (a : Port) (R : String) :
    spell k p κ a ≠ "~" ++ R := by
  intro h
  exact Tile.Construction.Select.StoreSpelling.tilde_not_c _ R h
      (Tile.Construction.Select.StoreSpelling.keyed37 k p κ a).2

/-- An arity-one template at a non-singleton value list spells nothing. -/
theorem nativeSpell_one_len (odd : Bool) (c : ℕ) (vals : List ℕ) (km : Bool) (T : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, T))
    (hv : ∀ a, vals ≠ [a]) : nativeSpell? odd (c, vals) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = Tm at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩
  · rfl
  · exact absurd rfl (hv a)
  · rfl
  · rfl

/-- The classes of an even station: below `4`, `5`, `37`, or internal. -/
theorem even_class_cases : ∀ c, c < 288 →
    c < 4 ∨ c = 5 ∨ c = 37 ∨ c ∈ Tile.Construction.Select.StoreSpelling.intClasses := by
  intro c hc
  simp only [Tile.Construction.Select.StoreSpelling.intClasses, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
  omega

/-- **An even station label spelling a keyed port.** -/
theorem even_label_keyed (k : Fin 4) (l : Label) (hc : l.1 < 288) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) :
    l.1 < 4 := by
  obtain ⟨c, vals⟩ := l
  rcases even_class_cases c hc with h4 | rfl | rfl | hint
  · exact h4
  · exfalso
    by_cases hs : ∃ t, vals = [t]
    · obtain ⟨t, rfl⟩ := hs
      by_cases h0 : t = 0
      · subst h0
        rw [(Tile.Construction.Return.KeyedReturnLinks.spell_launch k false).1] at h
        exact launch_ne_nonlaunch k true p .align κ a ha h
      by_cases h2 : t = 2
      · subst h2
        rw [(Tile.Construction.Return.KeyedReturnLinks.spell_launch k false).2] at h
        exact launch_ne_nonlaunch k true p .pace κ a ha h
      exact Tile.Construction.Select.StoreSpelling.launch_noKeyed k t h0 h2 p κ a h.symm
    · push_neg at hs
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (5, vals)
        (nativeSpell_one_len false 5 vals false _ (by
            simpa using Tile.Construction.Select.StoreSpelling.evenTemplates_5) hs)
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
  · exfalso
    by_cases hs : ∃ w, vals = [w]
    · obtain ⟨w, rfl⟩ := hs
      exact Tile.Construction.Select.StoreSpelling.head_noKeyed k w p κ a h.symm
    · push_neg at hs
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (37, vals)
        (nativeSpell_one_len false 37 vals true _ (by
            simpa using Tile.Construction.Select.StoreSpelling.evenTemplates_37) hs)
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
  · exfalso
    cases hv : nativeSpell? false (c, vals) with
    | none =>
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (c, vals) hv
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
    | some v =>
      exact Tile.Construction.Select.StoreSpelling.path_noKeyed k (c, vals) hint v hv p κ a h.symm

/-- A literal face check on the extras: key heads carry the reset class `R` with one key value on
`-y` and a class `< 4` with no value on `+z`; every other face is blank. -/
def extraFace (R : ℕ) (q : Direction 3) : Option Label → Bool
  | none => true
  | some (c, vals) =>
    (decide (q = Tile.Construction.Family.SelectKeyedRoute.ym) && decide (c = R) &&
      (match vals with | [w] => decide (w < 4) | _ => false)) ||
    (decide (q = Tile.Construction.Family.SelectKeyedRoute.zp) && decide (c < 4) && vals.isEmpty)

theorem even_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.evenData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 37 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem odd_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 42 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem even_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.evenData k).extras, ∀ q, extraFace 37 q (v q) =
        true := by
  intro v hv q
  have h := List.all_eq_true.mp (even_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

theorem odd_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.oddData k).extras, ∀ q, extraFace 42 q (v q) = true := by
  intro v hv q
  have h := List.all_eq_true.mp (odd_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

theorem even_complete (k : Fin 4) : (Tile.Construction.Family.Select.evenData k).Complete := by
  fin_cases k
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF1e.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF2e.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF3e.data_complete

theorem even_nClasses (k : Fin 4) : (Tile.Construction.Family.Select.evenData k).nClasses =
    288 := by
  fin_cases k <;> rfl

theorem even_sites_nil (k : Fin 4) (c : ℕ) (hc : c < 4) :
    (Tile.Construction.Family.Select.evenData k).sitesOf c = [] := by
  fin_cases k <;> interval_cases c <;> decide +kernel

theorem key_of_lt4 (c : ℕ) (hc : c < 4) : ∃ κ : Key,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId κ = c := by
  interval_cases c
  exacts [⟨.align, rfl⟩, ⟨.fup, rfl⟩, ⟨.pace, rfl⟩, ⟨.bterm, rfl⟩]

/-- A key-head class `< 4` with no value spells the keyed `tailEdge 0`. -/
theorem head_class_keyed (k : Fin 4) (b : Bool) (c : ℕ) (hc : c < 4) (p : Bool) (κ : Key)
    (a : Port) (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k
        (b, (c, [])) = spell k p κ a) :
    a = .tailEdge 0 := by
  obtain ⟨κ', rfl⟩ := key_of_lt4 c hc
  rw [Tile.Construction.Return.KeyedReturnLinks.spell_head] at h
  exact (keyed_inj k b p κ' κ _ a ha h).1.symm

theorem oddTemplates_42 :
    oddTemplates[42]? = some (1, true, "c43-r1-BF0" ++ ":reset-start[o," ++ "{0}]") := by
  decide +kernel

/-- The odd key-head reset label begins `c43-r1-BF<k>:reset-start[o,`. -/
theorem odd42_list (k : Fin 4) (w : ℕ) (hw : w < 4) :
    ∃ R, (Tile.Construction.Family.SelectSpelling.spell k (true, (42, [w]))).toList =
      bfk k ++ (':' :: ("reset-start[".toList ++ R)) := by
  have hk : w < keyNames.size := by
    have : 4 ≤ keyNames.size := by
      rw [Tile.Construction.Family.SelectSpelling.keyNames, List.size_toArray, List.length_append,
          List.length_append]
      exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (by omega : 4 ≤ 12))
    omega
  obtain ⟨R', hR'⟩ := Tile.Construction.Select.StoreSpelling.spell_head_some true k (42, [w])
      ":reset-start[o,"
    "{0}]" 1 true (by simpa using oddTemplates_42) (by decide) _
    (Tile.Construction.Select.StoreSpelling.nativeSpell_one_key true 42 w _
        (by simpa using oddTemplates_42) hk)
  refine ⟨"o,".toList ++ R'.toList, ?_⟩
  rw [hR', show "c43-r1-" ++ ("BF" ++ toString k.val) ++ ":reset-start[o," ++ R' =
    ("c43-r1-" ++ ("BF" ++ toString k.val)) ++ (":reset-start[o," ++ R') by
      simp only [String.append_assoc]]
  have hd : ("c43-r1-" ++ ("BF" ++ toString k.val)).toList = bfk k := by
    fin_cases k <;> decide
  rw [String.toList_append, hd]
  congr 1
  simp [String.toList_append]

/-- No stem is compatible with `reset-start[`. -/
theorem stemHeads_sep : ∀ h ∈ stemHeads,
    ¬ h <+: "reset-start[".toList ∧ ¬ "reset-start[".toList <+: h := by
  decide +kernel

theorem odd42_ne_keyed (k : Fin 4) (w : ℕ) (hw : w < 4) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) : Tile.Construction.Family.SelectSpelling.spell k (true, (42, [w])) ≠
        spell k p κ a := by
  intro h
  obtain ⟨R, hR⟩ := odd42_list k w hw
  rw [h, nonlaunch_list k p κ a ha] at hR
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hR
  set S := (stem p a).toList ++ ('#' :: (keyName κ).toList) with hSdef
  have p1 : "reset-start[".toList <+: S := ⟨R, hR.symm⟩
  obtain ⟨hd, hh, hp⟩ := stem_head p a ha
  have p2 : hd <+: S := hp.trans (List.prefix_append _ _)
  have hlen : "reset-start[".toList.length = 12 := by decide
  rcases le_total hd.length 12 with hl | hl
  · exact (stemHeads_sep hd hh).1 (List.prefix_of_prefix_length_le p2 p1 (by omega))
  · exact (stemHeads_sep hd hh).2 (List.prefix_of_prefix_length_le p1 p2 (by omega))

end Station

/-! ## 3. The whole-U* fibre of a framed keyed non-launch label -/

section Fibre

open Tile.Construction.Select.Select
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Construction.Orientation.OddReset (oddOriginalStation_no_keyed_nonlaunch)

theorem cbp_family_eq (s : Fin 4) :
    Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s) =
        Tile.Construction.Family.Select.physicalFamily s := rfl

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The frame rotation of the side-`side` CBP family. -/
abbrev σ (side : Fin 4) : Equiv.Perm (Direction 3) :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)

/-- The installed keyed-return tile of role `r`. -/
def keyedTile (side : Fin 4) (parity : Bool) (key : Key) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile side ⟨parity, key, r⟩)

/-- The framed keyed label. -/
abbrev keyedLabel (side : Fin 4) (parity : Bool) (key : Key) (π : Port) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (spell side parity key π)

/-- The fibre conclusion: a keyed tile carrying the port on the unrotated face, or the
station key-head `+z` face (port `tailEdge 0`). -/
def Concl (side : Fin 4) (parity : Bool) (key : Key) (π : Port) (t : PhysicalTile 3 String)
    (q : Direction 3) : Prop :=
  (∃ r : Role, Tile.Construction.Family.SelectKeyedRoute.sourceFaces r q = some π ∧
      t = keyedTile side parity key r) ∨
    (π = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp)

theorem keyedLabel_list (side : Fin 4) (parity : Bool) (key : Key) (π : Port)
    (hπ : π ≠ .launch) : ∃ R, (keyedLabel side parity key π).toList = bfk side ++ R :=
  ⟨_, by rw [keyedLabel, Tile.Construction.Frames.Frozen.label, String.toList_append,
    nonlaunch_list side parity key π hπ, List.append_assoc]⟩

theorem bfStem_bfk (k : Fin 4) : "c43-r1-BF".toList <+: bfk k := by
  fin_cases k <;> decide

theorem keyedLabel_BFNs (side : Fin 4) (parity : Bool) (key : Key) (π : Port)
    (hπ : π ≠ .launch) : Tile.Construction.Labels.BFNamespaceCensus.BFNs
        (keyedLabel side parity key π) := by
  obtain ⟨R, hR⟩ := keyedLabel_list side parity key π hπ
  unfold Tile.Construction.Labels.BFNamespaceCensus.BFNs
  rw [hR]
  exact (bfStem_bfk side).trans (List.prefix_append _ _)

theorem keyedLabel_SelBFNs (side : Fin 4) (parity : Bool) (key : Key) (π : Port)
    (hπ : π ≠ .launch) : Tile.Construction.Labels.SelExhaustion.BFNs
        (keyedLabel side parity key π) := by
  obtain ⟨R, hR⟩ := keyedLabel_list side parity key π hπ
  unfold Tile.Construction.Labels.SelExhaustion.BFNs Tile.Construction.Labels.SelExhaustion.bfStem
  rw [hR]
  exact (bfStem_bfk side).trans (List.prefix_append _ _)

theorem digit_bfk (k : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.bfStem ++ toString k.val).toList = bfk k := by
  fin_cases k <;> decide

theorem bfk_inj (k k' : Fin 4) (X Y : List Char) (h : bfk k ++ X = bfk k' ++ Y) : k = k' := by
  have hl : (bfk k).length = (bfk k').length := by simp [bfk]
  have := List.append_inj_left h hl
  revert this
  fin_cases k <;> fin_cases k' <;> decide

theorem keyedLabel_side (s side : Fin 4) (parity : Bool) (key : Key) (π : Port)
    (hπ : π ≠ .launch)
    (h : Tile.Construction.Labels.SelExhaustion.DigitBF s (keyedLabel side parity key π) ∨
      Tile.Construction.Labels.SelExhaustion.BStem (keyedLabel side parity key π)) : s = side := by
  rcases h with ⟨rest, hrest⟩ | hb
  · obtain ⟨R, hR⟩ := keyedLabel_list side parity key π hπ
    have hl := congrArg String.toList hrest
    rw [hR, String.toList_append, digit_bfk] at hl
    exact bfk_inj s side _ _ hl.symm
  · exact absurd (keyedLabel_SelBFNs side parity key π hπ) hb.not_BFNs

/-- Even station rows never spell a keyed non-launch port. -/
theorem even_row_no_keyed (k : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.evenData k).slots r.b r.bp) (q : Direction 3)
        (l : Label)
    (hl : (Tile.Construction.Family.Select.evenData k).tile x.2.1 r q = some l) (p : Bool) (κ : Key)
        (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) : False := by
  rw [Data.tile_apply] at hl
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hcl : x.2.1.classAt q = some f.1 := by simp [Kind.classAt, hf]
  obtain ⟨hlt, hsite⟩ := (even_complete k).slots r.b r.bp x hx q f.1 hcl
  rw [even_nClasses] at hlt
  have h4 := even_label_keyed k (f.1, f.2.map (evalSel
      (Tile.Construction.Family.Select.evenData k).keyOf r))
    hlt p κ a ha h
  rw [even_sites_nil k f.1 h4] at hsite
  exact absurd hsite (List.not_mem_nil)

/-- Extras of either parity: only the `+z` face of a key head, port `tailEdge 0`. -/
theorem extra_keyed (k : Fin 4) (b : Bool) (R : ℕ) (q : Direction 3) (l : Label)
    (hok : extraFace R q (some l) = true)
    (hR : ∀ w, w < 4 → ∀ p κ a, a ≠ .launch →
      Tile.Construction.Family.SelectSpelling.spell k (b, (R, [w])) ≠ spell k p κ a)
    (p : Bool) (κ : Key) (a : Port) (ha : a ≠ .launch)
    (h : Tile.Construction.Family.SelectSpelling.spell k (b, l) = spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  obtain ⟨c, vals⟩ := l
  simp only [extraFace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hq, rfl⟩, hv⟩ | ⟨⟨hq, hc⟩, hv⟩
  · exfalso
    rcases vals with _ | ⟨w, _ | ⟨_, _⟩⟩
    · simp at hv
    · simp only [decide_eq_true_eq] at hv
      exact hR w hv p κ a ha h
    · simp at hv
  · have hv' : vals = [] := List.isEmpty_iff.mp hv
    subst hv'
    exact ⟨head_class_keyed k b c hc p κ a ha h, hq⟩

theorem even_extra_keyed (k : Fin 4) (v : PTile) (hv : v ∈
    (Tile.Construction.Family.Select.evenData k).extras)
    (q : Direction 3) (l : Label) (hl : v q = some l) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  have hok := even_extras_ok k v hv q
  rw [hl] at hok
  exact extra_keyed k false 37 q l hok
    (fun w _ p κ a _ h => Tile.Construction.Select.StoreSpelling.head_noKeyed k w p κ a h.symm) p κ
        a ha h

theorem odd_extra_keyed (k : Fin 4) (v : PTile) (hv : v ∈
    (Tile.Construction.Family.Select.oddData k).extras)
    (q : Direction 3) (l : Label) (hl : v q = some l) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (true, l) =
        spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  have hok := odd_extras_ok k v hv q
  rw [hl] at hok
  exact extra_keyed k true 42 q l hok
    (fun w hw p κ a ha h => odd42_ne_keyed k w hw p κ a ha h) p κ a ha h

/-- **The station part** (both parities): a framed station tile with a keyed non-launch face
is a key head, on its `+z` face, with port `tailEdge 0`. -/
theorem station_keyed (side : Fin 4)
    (u : PhysicalTile 3 (Bool × Label)) (hu : u ∈ (Tile.Construction.Passes.Cbp.Elbow.cbp
        side).stock)
    (e : Direction 3) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (he : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) u) e =
        some (keyedLabel side p κ π)) :
    π = .tailEdge 0 ∧ (σ side).symm e = Tile.Construction.Family.SelectKeyedRoute.zp := by
  rw [Tile.Construction.Family.Select.cbp_data, Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily,
      Finset.mem_union] at hu
  simp only [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply] at he
  obtain ⟨L, hL, hLe⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hL
  have hsp := Tile.Construction.Frames.Frozen.label_injective _ hLe
  rcases hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [GlueLift.liftTile_apply] at hl'
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hl'
    rcases (Data.mem_stock _ v).mp hv with ⟨r, -, x, hx, rfl⟩ | hext
    · exact (even_row_no_keyed side r x hx _ l hl p κ π hπ hsp).elim
    · exact even_extra_keyed side v hext _ l hl p κ π hπ hsp
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [GlueLift.liftTile_apply] at hl'
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hl'
    rw [Tile.Construction.Passes.Cbp.Elbow.stock_elbow] at hv
    simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨r, hr, x, hx, rfl⟩ | hext
    · exfalso
      apply oddOriginalStation_no_keyed_nonlaunch side r hr x hx e p κ π hπ
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      simp only [Tile.Construction.Native.SelectClassifier.renderSelect,
          Tile.Construction.Frames.Frozen.tile_apply,
        GlueLift.liftTile_apply, hl, Option.map_some]
      rw [hsp]
    · exact odd_extra_keyed side v hext _ l hl p κ π hπ hsp

/-- **The U0 fibre** of a framed keyed non-launch label. -/
theorem u0_fibre (side : Fin 4) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
        (e : Direction 3)
    (he : t e = some (keyedLabel side p κ π)) :
    Concl side p κ π t ((σ side).symm e) := by
  obtain ⟨k, i, rfl⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp ht
  by_cases hk : ∃ s, k = .cbp s
  · obtain ⟨s, rfl⟩ := hk
    have hs := keyedLabel_side s side p κ π hπ
      (Tile.Construction.Labels.SelExhaustion.cbp_face_class
          Tile.Construction.Passes.Cbp.Static45.cbp s i e _ he)
    subst hs
    have hmem : (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s)).gen i ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s)).stock :=
            Tile.Construction.Family.Family.gen_mem_stock _ i
    generalize (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s)).gen i = t at hmem he
    rw [cbp_family_eq, Tile.Construction.Family.Select.physicalFamily,
        Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image] at hmem
    obtain ⟨u, hu, rfl⟩ := hmem
    rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union,
        Finset.mem_union] at hu
    rcases hu with hu | hu
    · rw [Tile.Construction.Family.Select.stationStringFamily,
        Tile.Construction.Family.Family.stock_lift, Finset.mem_image] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      exact Or.inr (station_keyed s u' hu' e p κ π hπ he)
    · obtain ⟨⟨ip, ik, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
      left
      simp only [Tile.Construction.Frames.Frozen.tile_apply] at he
      obtain ⟨L, hL, hLe⟩ := Option.map_eq_some_iff.mp he
      change (Tile.Construction.Family.SelectKeyedRoute.sourceFaces r ((σ s).symm e)).map
        (spell s ip ik) = some L at hL
      obtain ⟨π', hπ', rfl⟩ := Option.map_eq_some_iff.mp hL
      obtain ⟨rfl, rfl, rfl⟩ := keyed_inj s ip p ik κ π' π hπ
          (Tile.Construction.Frames.Frozen.label_injective _ hLe)
      exact ⟨r, hπ', rfl⟩
  · exfalso
    push_neg at hk
    have hf := Tile.Construction.Labels.BFNamespaceCensus.bf_census
        Tile.Construction.Passes.Cbp.Static45.q6eBF Tile.Construction.Passes.Cbp.Static45.retBF k
      (fun s h => hk s h) i e _ he (keyedLabel_BFNs side p κ π hπ)
    have h11 := Tile.Construction.Passes.Out.HaltCensus.foreign_char hf
    have h' := nonlaunch_char11 side p κ π hπ (Tile.Construction.Frames.Frozen.suffix
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)).toList
    rw [← String.toList_append] at h'
    change (keyedLabel side p κ π).toList[11]? = _ ∨ (keyedLabel side p κ π).toList[11]? = _ at h'
    rw [h11] at h'
    rcases h' with h' | h' <;> exact absurd (Option.some.inj h') (by decide)

/-- **The whole-U\* fibre** of a framed keyed non-launch label. -/
theorem star_fibre (side : Fin 4) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (t : PhysicalTile 3 String)
        (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3) (he : t e = some (keyedLabel side p κ π)) :
    Concl side p κ π t ((σ side).symm e) := by
  have hseam : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
      (some (keyedLabel side p κ π)) := by
    rw [← Tile.Construction.Tower.EAvoid.bfns_star_fibre_eq_seam e _
        (keyedLabel_BFNs side p κ π hπ)]
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, he⟩
  obtain ⟨hs, -⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hs with
      ⟨h0, -⟩ | ⟨j, q, -, rfl⟩
  · exact u0_fibre side p κ π hπ t h0 e he
  · exfalso
    apply Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j q e _ he
    obtain ⟨R, hR⟩ := keyedLabel_list side p κ π hπ
    rw [hR]
    exact (show Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+:
        bfk side by fin_cases side <;> decide).trans
      (List.prefix_append _ _)

end Fibre

#print axioms u0_fibre
#print axioms star_fibre
#print axioms station_keyed
#print axioms even_label_keyed
#print axioms even_extras_ok
#print axioms odd_extras_ok
#print axioms odd42_ne_keyed
#print axioms head_class_keyed

#print axioms stem_head
#print axioms nonlaunch_char11
#print axioms launch_ne_nonlaunch
#print axioms keyed_inj

end Tile.Construction.Return.KeyedFibre
