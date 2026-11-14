/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

# The actual TRAVEL route receiver inverses — unconditional

ROUTE-FOLLOWUP items (numbered as in the brief):

1. `portSpell_inj_full` proved structurally: no new enumeration or census, no
   decision procedure over keys.  Three generic list facts (`hash_split`,
   `parity_of_prefix`, `key_of_base`), one definitional spelling clause per
   source `Port` constructor, one `#`-freeness fact per argument part, and the
   checked fixed-context `R5SpellFaithful2.portSpell_injective` for the port
   index.  It is *applied*: `travel_role_inverse` is unconditional.
2. `resetStart_inj` cancels the literal prefix, reads the single parity
   character (two parity cases), cancels the common `,`/`]` tail and uses the
   existing `keyName_injective`; no `k × k'` product.
3. Orientation fixes: `hT` carries face `i`, so the declared input face is
   reached by `rw [← hind] at hT` (roles also `role_in`), never by rewriting the
   goal.
4. The role target's reset-tail branch derives `i = ym` from `tail0_oriented` +
   `recvDir_functional` before applying `tail0_ym`.
5. Whole stock, independent frames, all four launch outputs and the original
   input labels are untouched; no endpoint carries a recovery/ownership/
   orientation hypothesis.

Only import beyond the pinned modules: the accepted helper
`Tile.Section4.Round3.R5StarTrvStationInverse`.
-/
import Tile.Section4.Round3.R5StarTrvStationInverse

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvRouteInverse

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym)
open Tile.Section4.U4
open Tile.Section4.U4.TravelTrvR5Control (State written)
open Tile.Section4.U4.TravelTrvR5Spelling
open Tile.Section4.U4.TravelTrvR5Key (Key keyName keyName_injective)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Role Port Phase)
open Tile.Section4.Round3.R5TravelJ (GLab entsT tag dirG spellG recvTile recv_in allShapesT
  ShapeFacts portSpell spellRL portRL)
open Tile.Section4.Round3.R5Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)
open Tile.Section4.Round3.R5StarTrvStationOrient (strTile strTile_eq face_canon rot)
open Tile.Section4.Round3.R5StarTrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases
  station_oriented role_oriented tail0_oriented roleTile tail0Tile tail0_ym inR role_in
  recvR_of_inPort trv_oriented inPort)
open Tile.Section4.Round3.R5StarTrvLabelDir (RecvDir recvDir_functional station_endsBr port_notBr
  port_rst not_endsBr_notBr)
open Tile.Section4.Round3.R5StarTrvStationInverse (input_from_query inPort_ne_launch
  spellG_tag_ne_resetStart)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

/-! ## 1. `resetStart` determines parity and key, structurally -/

/-- Closed punctuation facts (checked ingredients of the accepted probe). -/
theorem lit_comma : (",").toList = [','] := rfl
theorem lit_bracket : ("]").toList = [']'] := rfl
theorem lit_hash : ("#").toList = ['#'] := rfl
theorem lit_resetHead :
    "c43-r1-reset-start[".toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't',
        '['] := rfl

/-- Definitional literal spelling (the checked `probeA'` identity). -/
theorem resetStart_of_parts (p : Parity) (k : Key) :
    TravelTrvR5Route.resetStart p k =
      "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ keyName k ++ "]" := rfl

/-- The abstract adapter, transplanted verbatim from the CHECK39944-checked probe
(`probeAbs`): exact association, arbitrary `P K`, closed punctuation adapters only. -/
theorem resetStart_abs (P K : String) :
    ("c43-r1-reset-start[" ++ P ++ "," ++ K ++ "]").toList =
      "c43-r1-reset-start[".toList ++ (P.toList ++ (',' :: (K.toList ++ [']']))) := by
  simp only [String.toList_append, lit_comma, lit_bracket, List.singleton_append,
    List.nil_append, List.cons_append, List.append_assoc]

theorem resetStart_toList (p : Parity) (k : Key) :
    (TravelTrvR5Route.resetStart p k).toList =
      "c43-r1-reset-start[".toList ++
        ((paritySpell p).toList ++ (',' :: ((keyName k).toList ++ [']']))) := by
  rw [resetStart_of_parts]
  exact resetStart_abs (paritySpell p) (keyName k)

theorem paritySpell_toList_even :
    (paritySpell DelayStructuralControl.Parity.even).toList = ['e'] := rfl

theorem paritySpell_toList_odd :
    (paritySpell DelayStructuralControl.Parity.odd).toList = ['o'] := rfl

theorem resetStart_inj {p p' : Parity} {k k' : Key}
    (h : TravelTrvR5Route.resetStart p k = TravelTrvR5Route.resetStart p' k') :
    p = p' ∧ k = k' := by
  have h' := congrArg String.toList h
  rw [resetStart_toList, resetStart_toList] at h'
  have h1 : (paritySpell p).toList ++ (',' :: ((keyName k).toList ++ [']'])) =
      (paritySpell p').toList ++ (',' :: ((keyName k').toList ++ [']'])) := by
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h'
  cases p <;> cases p' <;>
    first
      | (refine ⟨rfl, keyName_injective (String.toList_injective ?_)⟩
         simpa only [paritySpell_toList_even, paritySpell_toList_odd, List.singleton_append,
           List.cons.injEq, true_and, List.append_assoc, List.append_cancel_right_eq] using h1)
      | (exfalso
         rw [paritySpell_toList_even, paritySpell_toList_odd] at h1
         have hc := congrArg (List.head? (α := Char)) h1
         simp only [List.singleton_append, List.head?_cons] at hc
         exact absurd hc (by decide))

/-! ## 2. Structural spelling recovery for keyed ports -/

/-- `#` is not a decimal digit, so it is not in a numeral. -/
theorem hash_not_mem_toString (i : Nat) : '#' ∉ (toString i).toList := by
  have h : (toString i).toList = Nat.toDigits 10 i := by simp
  rw [h]
  exact fun hmem => absurd (R5SpellFaithful.digits_isDigit i '#' hmem) (by decide)

theorem hash_free_parity (p : Parity) : '#' ∉ (paritySpell p).toList := by
  cases p <;> decide

theorem hash_free_first : '#' ∉ "first".toList := by decide
theorem hash_free_middle : '#' ∉ "middle".toList := by decide

/-- **The `#`-suffix of a `#`-free prefix is determined by the string.** -/
theorem hash_split : ∀ (c c' s s' : List Char), '#' ∉ c → '#' ∉ c' →
    c ++ '#' :: s = c' ++ '#' :: s' → s = s'
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: ys, s, s', _, hc', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hmem : '#' ∈ y :: ys := by
        rw [← h.1]
        exact List.mem_cons_self
      exact absurd hmem hc'
  | x :: xs, [], s, s', hc, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hmem : '#' ∈ x :: xs := by
        rw [← h.1]
        exact List.mem_cons_self
      exact absurd hmem hc
  | x :: xs, y :: ys, s, s', hc, hc', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      exact hash_split xs ys s s'
        (fun hmem => hc (List.mem_cons_of_mem x hmem))
        (fun hmem => hc' (List.mem_cons_of_mem y hmem)) h.2

/-- Parity is the character after a common literal head (two parity cases). -/
theorem parity_of_prefix {L m m' : List Char} {p p' : Parity}
    (h : L ++ (paritySpell p).toList ++ m = L ++ (paritySpell p').toList ++ m') : p = p' := by
  have h' : (paritySpell p).toList ++ m = (paritySpell p').toList ++ m' := by
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  cases p <;> cases p' <;>
    first
      | rfl
      | (exfalso
         rw [paritySpell_toList_even, paritySpell_toList_odd] at h'
         have hc := congrArg (List.head? (α := Char)) h'
         simp only [List.singleton_append, List.head?_cons] at hc
         exact absurd hc (by decide))

/-- The key is the `#`-suffix, since the prefix before `#` is `#`-free. -/
theorem key_of_base {b b' : List Char} (hb : '#' ∉ b) (hb' : '#' ∉ b') {k k' : Key}
    (h : b ++ '#' :: (keyName k).toList = b' ++ '#' :: (keyName k').toList) : k = k' :=
  keyName_injective (String.toList_injective (hash_split b b' _ _ hb hb' h))

/-- A `']'` after a `#`-free part stays `#`-free. -/
theorem hash_free_bracket {M : List Char} (hM : '#' ∉ M) : '#' ∉ (M ++ [']']) := by
  intro hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hM h
  · exact absurd h (by simp)

/-- One more character. -/
theorem hash_free_cons (c : Char) {M : List Char} (hc : c ≠ '#') (hM : '#' ∉ M) :
    '#' ∉ (c :: M) := by
  intro hmem
  rcases List.mem_cons.mp hmem with h | h
  · exact hc h.symm
  · exact hM h

/-- **Parity and key from a common constructor head.**
Cancel the common head, read the parity, then cancel the parity as well; the
remaining `#`-free prefix is the argument part, so `#` yields the key. -/
theorem parity_key_of_heads {H M M' : List Char} {p p' : Parity} {k k' : Key}
    (h : H ++ (paritySpell p).toList ++ (M ++ ']' :: '#' :: (keyName k).toList) =
         H ++ (paritySpell p').toList ++ (M' ++ ']' :: '#' :: (keyName k').toList))
    (hM : '#' ∉ M) (hM' : '#' ∉ M') : p = p' ∧ k = k' := by
  obtain ⟨hp, hk⟩ : p = p' ∧ k = k' := by
    have hpar := parity_of_prefix (L := H) (m := M ++ ']' :: '#' :: (keyName k).toList)
      (m' := M' ++ ']' :: '#' :: (keyName k').toList) h
    have hcancel : M ++ ']' :: '#' :: (keyName k).toList =
        M' ++ ']' :: '#' :: (keyName k').toList := by
      rw [hpar] at h
      simpa only [List.append_assoc, List.append_cancel_left_eq] using h
    have hcanon : (M ++ [']']) ++ '#' :: (keyName k).toList =
        (M' ++ [']']) ++ '#' :: (keyName k').toList := by
      simpa only [List.append_assoc, List.singleton_append, lit_bracket] using hcancel
    exact ⟨hpar, key_of_base (hash_free_bracket hM) (hash_free_bracket hM') hcanon⟩
  exact ⟨hp, hk⟩


/-! ### The nine non-launch spellings (definitional source clauses)

Each is the source `TravelTrvR5Route` spelling in the split form
`head ++ parity ++ (argument-part ++ "]" ++ "#" ++ keyName k)`. -/

theorem base_tailEdge (p : Parity) (k : Key) (i : Fin 12) :
    (portSpell p k (.tailEdge i)).toList =
      "c43-r1-edge[tail,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.tailEdge,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

theorem base_tailFork (p : Parity) (k : Key) :
    (portSpell p k (.tailFork)).toList =
      "c43-r1-reset-tail-fork[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.tailFork,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_resetLower (p : Parity) (k : Key) (ph : Phase) :
    (portSpell p k (.resetLower ph)).toList =
      "c43-r1-reset-lower[".toList ++ (paritySpell p).toList ++
        ((',' :: (match ph with | .first => "first" | .middle => "middle").toList) ++
          ']' :: '#' :: (keyName k).toList) := by
  cases ph <;>
    simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.lowerStart,
      TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate2,
      String.toList_append, List.append_assoc]

theorem base_lowerEdge (p : Parity) (k : Key) (ph : Phase) (i : Fin 46) :
    (portSpell p k (.lowerEdge ph i)).toList =
      "c43-r1-edge[lower,".toList ++ (paritySpell p).toList ++
        ((',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
            ',' :: (toString i.val).toList)) ++ ']' :: '#' :: (keyName k).toList) := by
  cases ph <;>
    simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.lowerEdge,
      TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate4,
      String.toList_append, List.append_assoc]

theorem base_resetWestIn (p : Parity) (k : Key) :
    (portSpell p k (.resetWestIn)).toList =
      "c43-r1-reset-west-in[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.westIn,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_westEdge (p : Parity) (k : Key) (i : Fin 29) :
    (portSpell p k (.westEdge i)).toList =
      "c43-r1-edge[west,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.westEdge,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

theorem base_resetArrive (p : Parity) (k : Key) :
    (portSpell p k (.resetArrive)).toList =
      "c43-r1-reset-arrive[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.westArrive,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_resetUpper (p : Parity) (k : Key) :
    (portSpell p k (.resetUpper)).toList =
      "c43-r1-reset-upper[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.upperStart,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_headEdge (p : Parity) (k : Key) (i : Fin 50) :
    (portSpell p k (.headEdge i)).toList =
      "c43-r1-edge[head,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, TravelTrvR5Route.headEdge,
    TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed, R5SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

/-! ### Cross-context recovery, the nine non-launch constructors

One named helper per source constructor: cancel the common head, read the parity,
cancel it too, then read the key off the `#`-free prefix, and finish the port
index with the checked fixed-context injectivity. -/

theorem recovery_tailEdge {p p' : Parity} {k k' : Key} (i : Fin 12) (i' : Fin 12)
    (h : portSpell p k (.tailEdge i) = portSpell p' k' (.tailEdge i')) :
    p = p' ∧ k = k' ∧ Port.tailEdge i = Port.tailEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[tail,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[tail,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_tailEdge p k i, base_tailEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact R5SpellFaithful2.portSpell_injective p' k' h

theorem recovery_tailFork {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.tailFork) = portSpell p' k' (.tailFork)) :
    p = p' ∧ k = k' ∧ Port.tailFork = Port.tailFork := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-tail-fork[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-tail-fork[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_tailFork p k, base_tailFork p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_resetLower {p p' : Parity} {k k' : Key} (ph ph' : Phase)
    (h : portSpell p k (.resetLower ph) = portSpell p' k' (.resetLower ph')) :
    p = p' ∧ k = k' ∧ Port.resetLower ph = Port.resetLower ph' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-lower[".toList ++ (paritySpell p).toList ++
          ((',' :: (match ph with | .first => "first" | .middle => "middle").toList) ++
            ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-lower[".toList ++ (paritySpell p').toList ++
          ((',' :: (match ph' with | .first => "first" | .middle => "middle").toList) ++
            ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetLower p k ph, base_resetLower p' k' ph'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (match ph with | .first => "first" | .middle => "middle").toList) := by
    cases ph
    · exact hash_free_cons _ (by decide) hash_free_first
    · exact hash_free_cons _ (by decide) hash_free_middle
  have hM' : '#' ∉ (',' :: (match ph' with | .first => "first" | .middle => "middle").toList) := by
    cases ph'
    · exact hash_free_cons _ (by decide) hash_free_first
    · exact hash_free_cons _ (by decide) hash_free_middle
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact R5SpellFaithful2.portSpell_injective p' k' h

theorem recovery_lowerEdge {p p' : Parity} {k k' : Key} (ph ph' : Phase)
    (i : Fin 46) (i' : Fin 46)
    (h : portSpell p k (.lowerEdge ph i) = portSpell p' k' (.lowerEdge ph' i')) :
    p = p' ∧ k = k' ∧ Port.lowerEdge ph i = Port.lowerEdge ph' i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[lower,".toList ++ (paritySpell p).toList ++
          ((',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
              ',' :: (toString i.val).toList)) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[lower,".toList ++ (paritySpell p').toList ++
          ((',' :: ((match ph' with | .first => "first" | .middle => "middle").toList ++
              ',' :: (toString i'.val).toList)) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_lowerEdge p k ph i, base_lowerEdge p' k' ph' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
      ',' :: (toString i.val).toList)) := by
    refine hash_free_cons _ (by decide) ?_
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · cases ph
      · exact hash_free_first h
      · exact hash_free_middle h
    · exact hash_free_cons _ (by decide) (hash_not_mem_toString i.val) h
  have hM' : '#' ∉ (',' :: ((match ph' with | .first => "first" | .middle => "middle").toList ++
      ',' :: (toString i'.val).toList)) := by
    refine hash_free_cons _ (by decide) ?_
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · cases ph'
      · exact hash_free_first h
      · exact hash_free_middle h
    · exact hash_free_cons _ (by decide) (hash_not_mem_toString i'.val) h
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact R5SpellFaithful2.portSpell_injective p' k' h

theorem recovery_resetWestIn {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetWestIn) = portSpell p' k' (.resetWestIn)) :
    p = p' ∧ k = k' ∧ Port.resetWestIn = Port.resetWestIn := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-west-in[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-west-in[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetWestIn p k, base_resetWestIn p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_westEdge {p p' : Parity} {k k' : Key} (i : Fin 29) (i' : Fin 29)
    (h : portSpell p k (.westEdge i) = portSpell p' k' (.westEdge i')) :
    p = p' ∧ k = k' ∧ Port.westEdge i = Port.westEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[west,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[west,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_westEdge p k i, base_westEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact R5SpellFaithful2.portSpell_injective p' k' h

theorem recovery_resetArrive {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetArrive) = portSpell p' k' (.resetArrive)) :
    p = p' ∧ k = k' ∧ Port.resetArrive = Port.resetArrive := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-arrive[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-arrive[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetArrive p k, base_resetArrive p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_resetUpper {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetUpper) = portSpell p' k' (.resetUpper)) :
    p = p' ∧ k = k' ∧ Port.resetUpper = Port.resetUpper := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-upper[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-upper[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetUpper p k, base_resetUpper p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_headEdge {p p' : Parity} {k k' : Key} (i : Fin 50) (i' : Fin 50)
    (h : portSpell p k (.headEdge i) = portSpell p' k' (.headEdge i')) :
    p = p' ∧ k = k' ∧ Port.headEdge i = Port.headEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[head,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[head,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_headEdge p k i, base_headEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact R5SpellFaithful2.portSpell_injective p' k' h

/-- **The non-launch port spelling determines parity, key and port.**  The
constructor is first recovered across contexts by the checked `codeP_eq'`
(different heads are incomparable; launches are excluded), then each
constructor's helper gives parity and key, and `portSpell_injective` finishes. -/
theorem portSpell_inj_full {p p' : Parity} {k k' : Key} {a b : Port}
    (ha : a ≠ Port.launch) (hb : b ≠ Port.launch)
    (h : portSpell p k a = portSpell p' k' b) : p = p' ∧ k = k' ∧ a = b := by
  have hc : R5SpellFaithful2.codeP a = R5SpellFaithful2.codeP b :=
    R5StarTrvLabelDir.codeP_eq' (congrArg String.toList h)
  -- constructor-directed: `a` selects the branch, `b` is compared inside it, mismatched
  -- `codeP` heads are rejected first, and only the matching recovery is ever applied
  rcases a with i | _ | ph | ⟨ph, i⟩ | _ | i | _ | _ | i | _
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_tailEdge i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_tailFork h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetLower ph ph' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_lowerEdge ph ph' i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetWestIn h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_westEdge i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetArrive h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetUpper h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
      | exact recovery_headEdge i i' h
  · exact absurd rfl ha

/-! ## 3. The role input port is recovered from the port -/

theorem inPort_injective : Function.Injective inPort := by
  intro r r' h
  have h1 := congrArg R5OutBtermLiftJ.recvR h
  rw [recvR_of_inPort, recvR_of_inPort] at h1
  exact R5OutBtermLiftJ.RT.role.inj h1

/-! ## 4. The two targets -/

theorem travel_role_inverse (p : Parity) (k : Key) (r : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f g : Fin 4)
    (face : FrozenFrames.tile g t (rot f (inR r)) =
      some (FrozenFrames.label f (portSpell p k (inPort r)))) :
    FrozenFrames.tile g t = FrozenFrames.tile f (roleTile p k r) := by
  have hRecv : RecvDir (portSpell p k (inPort r)) (inR r) :=
    Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  obtain ⟨i, hOrt, -⟩ := trv_oriented t ht
  obtain ⟨hgf, -, htface⟩ := input_from_query R5StarFOrientCore.trv_functional
    R5StarFOrientCore.trv_safe (R5StarFOrientCore.of_trv hOrt)
    (portSpell p k (inPort r)) (inR r) hRecv f g face
  rw [hgf]
  have hRecvI : RecvDir (portSpell p k (inPort r)) i := hOrt.1 _ htface
  rcases mem_trv_cases t ht with ⟨p', s', b', en', hen', hteq⟩
    | ⟨p', k', r', hteq⟩ | ⟨p', k', hteq⟩
  · -- station: station labels end in `]`, a non-launch port label does not
    have hF' := allShapesT p' b' (written s' b')
    have hin' : inOK p' b' en' = true := (hF'.ent en' hen').1
    have hlab' : en'.t en'.ind = some (inLab en') := inFace_some hin'
    have hT : strTile p' s' b' en' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hind : en'.ind = i := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (station_oriented p' s' b' en' hen').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind] at hT
    have hSpell' : strTile p' s' b' en' en'.ind =
        some (spellG (tag p' s' b' (inLab en'))) := by
      rw [strTile_eq]
      simp only [relabel, hlab', Option.map_some]
    have hcanon' : R5SpellFaithful2.CanonT (tag p' s' b' (inLab en')) = true :=
      face_canon p' s' b' en' hen' en'.ind (tag p' s' b' (inLab en'))
        (by simp only [relabel, hlab', Option.map_some])
    have heq : spellG (tag p' s' b' (inLab en')) = portSpell p k (inPort r) := by
      rw [hSpell'] at hT
      exact Option.some.inj hT
    exact (not_endsBr_notBr (heq ▸ station_endsBr _ hcanon')
      (port_notBr p k (inPort r) (inPort_ne_launch r))).elim
  · -- keyed role: parity, key and port are recovered, hence the whole tile
    have hT : roleTile p' k' r' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hind : inR r' = i := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (role_oriented p' k' r').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind, role_in p' k' r'] at hT
    have hport : portSpell p' k' (inPort r') = portSpell p k (inPort r) :=
      Option.some.inj hT
    obtain ⟨hp, hk, hπ⟩ := portSpell_inj_full (inPort_ne_launch r')
      (inPort_ne_launch r) hport
    have hr : r' = r := inPort_injective hπ
    rw [hteq, hp, hk, hr]
  · -- reset tail: input face `ym` proved from the orientation, never assumed
    have hT : tail0Tile p' k' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hiy : i = ym := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (tail0_oriented p' k').2 i _ hT hne
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    have hres : TravelTrvR5Route.resetStart p' k' = portSpell p k (inPort r) := by
      rw [hiy, tail0_ym p' k'] at hT
      exact Option.some.inj hT
    exact (port_rst p k (inPort r) p' k' hres.symm).elim

theorem travel_reset_inverse (p : Parity) (k : Key) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f g : Fin 4)
    (face : FrozenFrames.tile g t (rot f ym) =
      some (FrozenFrames.label f (TravelTrvR5Route.resetStart p k))) :
    FrozenFrames.tile g t = FrozenFrames.tile f (tail0Tile p k) := by
  have hRecv : RecvDir (TravelTrvR5Route.resetStart p k) ym :=
    Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  obtain ⟨i, hOrt, -⟩ := trv_oriented t ht
  obtain ⟨hgf, -, htface⟩ := input_from_query R5StarFOrientCore.trv_functional
    R5StarFOrientCore.trv_safe (R5StarFOrientCore.of_trv hOrt)
    (TravelTrvR5Route.resetStart p k) ym hRecv f g face
  rw [hgf]
  have hRecvI : RecvDir (TravelTrvR5Route.resetStart p k) i := hOrt.1 _ htface
  have hiy : i = ym := recvDir_functional hRecvI hRecv
  rcases mem_trv_cases t ht with ⟨p', s', b', en', hen', hteq⟩
    | ⟨p', k', r', hteq⟩ | ⟨p', k', hteq⟩
  · -- station
    have hF' := allShapesT p' b' (written s' b')
    have hin' : inOK p' b' en' = true := (hF'.ent en' hen').1
    have hlab' : en'.t en'.ind = some (inLab en') := inFace_some hin'
    have hT : strTile p' s' b' en' i = some (TravelTrvR5Route.resetStart p k) := by
      rw [← hteq]; exact htface
    have hind : en'.ind = i := by
      by_contra hne
      have hopp : RecvDir (TravelTrvR5Route.resetStart p k) i.opposite :=
        (station_oriented p' s' b' en' hen').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind] at hT
    have hSpell' : strTile p' s' b' en' en'.ind =
        some (spellG (tag p' s' b' (inLab en'))) := by
      rw [strTile_eq]
      simp only [relabel, hlab', Option.map_some]
    have hcanon' : R5SpellFaithful2.CanonT (tag p' s' b' (inLab en')) = true :=
      face_canon p' s' b' en' hen' en'.ind (tag p' s' b' (inLab en'))
        (by simp only [relabel, hlab', Option.map_some])
    have heq : spellG (tag p' s' b' (inLab en')) = TravelTrvR5Route.resetStart p k := by
      rw [hSpell'] at hT
      exact Option.some.inj hT
    exact (spellG_tag_ne_resetStart p' s' b' en' hen' p k heq).elim
  · -- keyed role
    have hT : roleTile p' k' r' i = some (TravelTrvR5Route.resetStart p k) := by
      rw [← hteq]; exact htface
    have hind : inR r' = i := by
      by_contra hne
      have hopp : RecvDir (TravelTrvR5Route.resetStart p k) i.opposite :=
        (role_oriented p' k' r').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind, role_in p' k' r'] at hT
    have hport : portSpell p' k' (inPort r') = TravelTrvR5Route.resetStart p k :=
      Option.some.inj hT
    exact (port_rst p' k' (inPort r') p k hport).elim
  · -- reset tail
    have hT : tail0Tile p' k' i = some (TravelTrvR5Route.resetStart p k) := by
      rw [← hteq]; exact htface
    have hres : TravelTrvR5Route.resetStart p' k' = TravelTrvR5Route.resetStart p k := by
      rw [hiy, tail0_ym p' k'] at hT
      exact Option.some.inj hT
    obtain ⟨hp, hk⟩ := resetStart_inj hres
    rw [hteq, hp, hk]

/-! ## 5. Consumer forms: one fixed frame -/

theorem travel_reset_inverse_same_frame (p : Parity) (k : Key) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f : Fin 4)
    (face : FrozenFrames.tile f t (rot f ym) =
      some (FrozenFrames.label f (TravelTrvR5Route.resetStart p k))) :
    t = tail0Tile p k :=
  FrozenFrames.tile_injective f (travel_reset_inverse p k t ht f f face)

theorem travel_role_inverse_same_frame (p : Parity) (k : Key) (r : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f : Fin 4)
    (face : FrozenFrames.tile f t (rot f (inR r)) =
      some (FrozenFrames.label f (portSpell p k (inPort r)))) :
    t = roleTile p k r :=
  FrozenFrames.tile_injective f (travel_role_inverse p k r t ht f f face)

end Tile.Section4.Round3.R5StarTrvRouteInverse

#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.resetStart_inj
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.hash_split
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.portSpell_inj_full
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.inPort_injective
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.travel_role_inverse
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.travel_reset_inverse

-- Native intake diagnostics, delivered source above remains exact.
#check @Tile.Section4.Round3.R5StarTrvRouteInverse.travel_role_inverse
#check @Tile.Section4.Round3.R5StarTrvRouteInverse.travel_reset_inverse
#check @Tile.Section4.Round3.R5StarTrvRouteInverse.travel_role_inverse_same_frame
#check @Tile.Section4.Round3.R5StarTrvRouteInverse.travel_reset_inverse_same_frame
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.travel_role_inverse_same_frame
#print axioms Tile.Section4.Round3.R5StarTrvRouteInverse.travel_reset_inverse_same_frame
