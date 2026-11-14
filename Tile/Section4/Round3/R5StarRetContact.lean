/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarRaceContact

/-!
# RET and RET_SIDE: a linear contact checker over the RET rows, and its soundness

The repaired RET rows (`w11 ++ realC ++ realD`, row `199` removed) are numeric rows of
`PassDriverReturnGenerated.tileRows`; their faces exist only there.  This module states the
whole-U* contact of every such row, at every outer frame `j` and side `s`, conditional on one
Boolean `retCheck`, and proves that implication once (`ret_contact`).
`R5StarRetContactRun` evaluates `retCheck` in the kernel.

## The data and the check

`predList` assigns each repaired row its input face (`0 … 5` for `xm, xp, ym, yp, zm, zp`,
`6` for a row with no assignment).  It was computed by propagating from row `150` (input `xp`,
fed by RACE55 `ain0`); it is witness data, and the check below is what makes it a certificate.

`retCheck` reads every row once.  For each row `i` with input `p` and each other nonblank face
`d` with label `c` it checks a local property (`faceOK`):

* `stripped c` is in the RET namespace `c43-r1-ret[` (so `owner_cases_frame` applies);
* `c` is not the AIN edge `B_0` (`41`) nor a RET_START edge code (no RACE55 receiver on a
  non-input port);
* if `c` is the A entry (`276`), `d.opposite = xp` (the input of RACE55 `ain0`);
* if `c` is the D gate (`286`), `d.opposite = yp` (the input of the side gate);
* every row in the receiver bucket of `(d.opposite, c)` (`directionRows`, the RET stock's own
  kernel-checked receiver index) lies in the table and, if it has an input assignment, its
  input is `d.opposite`.

It also checks that every repaired row other than `199` has an input assignment.

## Soundness

A positive bond of `fN j s (row i)` on face `θ d` with `d ≠ p` meets a U* tile `B` carrying
the same label on the opposite face.  The label is in the RET namespace, so `B` is in U0
(`R5StarRaceLabels.star_fibre_subset_U0`) and `owner_cases_frame` makes `B` a repaired RET row
`k` of the same frame and side, a RACE55 role, or the side gate.  Row `k` carries `c` on
`d.opposite`, so it is in the bucket and its input is `d.opposite`; a RACE55 role must receive
through a port of the same base label, which the check restricts to `ain0` on `xp`; the gate
case is the `286` clause.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarRetContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.PassDriverReturnGenerated (Label inventoryTileAt)
open Tile.Section4.Round3.R5RetNativeJ (rotD fN)
open Tile.Section4.Round3.RetLabels
open Tile.Section4.Round3.RetRows
open Tile.Section4.Round3.Owners
open Tile.Section4.U4.Race55Source (BaseLabel Role nativeTile)
open Tile.Section4.Round3.R5StarRaceLabels
open Tile.Section4.Round3.R5StarRaceSpell
open Tile.Section4.Round3.R5StarRaceRetFibre
open DelayDepositRepairStock DelayDepositRepairInternal DelayDepositCatalogForeign

attribute [local irreducible] R5Inventory.r5Inventory P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-! ## 1. Data and checker -/

/-- The input face assigned to each RET row (`6`: none). -/
def predList : List ℕ :=
  [6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6,
  3, 3, 3, 4, 4, 3, 6, 6, 6, 6, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
  2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 6, 6, 6, 6, 1, 1, 1, 1, 1, 1, 5, 1,
  2, 1, 2, 2, 1, 1, 5, 1, 1, 6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 6, 3, 3, 1, 5, 0, 0, 0, 3, 0, 0, 4, 1, 0, 0, 5, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 6, 0, 5, 4, 6, 6, 6, 6, 6]

def dirOf : ℕ → Option (Direction 3)
  | 0 => some PassDriverReturnGenerated.xm
  | 1 => some PassDriverReturnGenerated.xp
  | 2 => some PassDriverReturnGenerated.ym
  | 3 => some PassDriverReturnGenerated.yp
  | 4 => some PassDriverReturnGenerated.zm
  | 5 => some PassDriverReturnGenerated.zp
  | _ => none

/-- The assigned input face of row `k`. -/
def predOf (k : ℕ) : Option (Direction 3) := dirOf (predList.getD k 6)

/-- The six directions in row order. -/
def directions : List (Direction 3) :=
  [PassDriverReturnGenerated.xm, PassDriverReturnGenerated.xp, PassDriverReturnGenerated.ym,
    PassDriverReturnGenerated.yp, PassDriverReturnGenerated.zm, PassDriverReturnGenerated.zp]

theorem mem_directions : ∀ d : Direction 3, d ∈ directions := by decide

/-- The label codes of the RET_START edges. -/
def startCodes : List ℕ := (List.finRange 91).map fun k => (code (.startEdge k)).val

/-- The local property of a non-input face `d` carrying label `c`. -/
def faceOK (d : Direction 3) (c : Label) : Bool :=
  decide (RetNs (stripped c)) && decide (c.val ≠ 41) && decide (c.val ∉ startCodes) &&
    decide (c.val = 276 → d.opposite = PassDriverReturnGenerated.xp) &&
    decide (c.val = 286 → d.opposite = PassDriverReturnGenerated.yp) &&
    (indexBucket (PassDriverReturnGenerated.directionRows d.opposite) (c.val + 1)).toList.all
      fun k => decide (k < 305) &&
        match predOf k with
        | some q => decide (q = d.opposite)
        | none => true

/-- The local property of row `i` with input face `p`. -/
def rowOK (i : ℕ) (p : Direction 3) : Bool :=
  directions.all fun d => decide (d = p) ||
    match inventoryTileAt i d with
    | none => true
    | some c => faceOK d c

/-- **The RET contact checker**: one pass over the rows. -/
def retCheck : Bool :=
  ((w11 ++ realC ++ realD).all fun i => i.val == 199 || (predOf i.val).isSome) &&
    (List.range 305).all fun i =>
      match predOf i with
      | some p => rowOK i p
      | none => true

/-! ## 2. Small facts -/

theorem predList_length : predList.length = 305 := by decide +kernel

theorem predOf_lt {i : ℕ} {p : Direction 3} (h : predOf i = some p) : i < 305 := by
  by_contra hi
  rw [predOf, List.getD_eq_default _ _ (by rw [predList_length]; omega)] at h
  cases h

theorem rotD_opposite (j s : Fin 4) (d : Direction 3) :
    rotD j s d.opposite = (rotD j s d).opposite := by
  rw [rotD_eq_theta, rotD_eq_theta, theta_opposite]

theorem rotD_surjective (j s : Fin 4) (e : Direction 3) : ∃ d, rotD j s d = e :=
  ⟨_, by rw [rotD_eq_theta]; exact theta_surjective j s e⟩

theorem outHead_of_retNs {y : String} (h : RetNs y) : OutHead y := by
  obtain ⟨t, ht⟩ := h
  have e : y.toList = 'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'r' :: 'e' :: 't' ::
      '[' :: t := by
    rw [← ht]
    rfl
  unfold OutHead
  rw [e]
  simp

theorem retNs_take {y : String} (h : RetNs y) :
    y.toList.take 11 = ("c43-r1-ret[" : String).toList := by
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  rfl

/-- A RACE55 base label spelled in the RET namespace is a RET_START edge, the A entry or the
AIN edge. -/
theorem retNs_baseSpell (b : BaseLabel) (h : RetNs (Race55Source.baseSpell b)) :
    (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 := by
  have h11 := retNs_take h
  rw [take11] at h11
  cases b with
  | startEdge k => exact Or.inl ⟨k, rfl⟩
  | aEntry => exact Or.inr (Or.inl rfl)
  | ainEdge0 => exact Or.inr (Or.inr rfl)
  | _ => exact absurd h11 (by simp only [cls11] <;> decide)

theorem sOut91_ne_xp : Race55Source.sOut ⟨91, by omega⟩ ≠ PassDriverReturnGenerated.xp := by
  decide

theorem gate_dir (j s : Fin 4) :
    rotD j s PassDriverReturnGenerated.yp = FrozenBgateSideFrames.inputDir s j := by
  revert j s
  decide

/-! ## 3. Soundness -/

set_option linter.constructorNameAsVariable false in
/-- **Soundness of `retCheck`**: every positive bond of a RET row with an input assignment, at
any frame and side, is its input face, or its successor on the successor's input face: a RET
row with its own input assignment, RACE55 `ain0`, or the side gate. -/
theorem ret_contact (hc : retCheck = true) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (j s : Fin 4) (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (fN j s (inventoryTileAt i)) tile e) :
    (e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i) (rotD j s p) = some label ∧
      tile (rotD j s p).opposite = some label) ∨
    (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧ e.opposite = rotD j s q) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Race55Source.xp) ∨
    (tile = FrozenBgateSideFrames.key s j ∧ e.opposite = FrozenBgateSideFrames.inputDir s j) := by
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ := rotD_surjective j s e
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  -- the checker at row `i`, face `d`
  have hX' := hX
  rw [R5RetNativeJ.fN_face] at hX'
  obtain ⟨c, hcd, hlab⟩ := Option.map_eq_some_iff.mp hX'
  rw [sideName_repairName] at hlab
  simp only [retCheck, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hpre, hrows⟩ := hc
  have hrow := hrows i (List.mem_range.mpr (predOf_lt hp))
  rw [hp] at hrow
  have hface := (List.all_eq_true.mp hrow) d (mem_directions d)
  simp only [hdp, decide_false, Bool.false_or, hcd] at hface
  simp only [faceOK, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
    List.all_eq_true] at hface
  obtain ⟨⟨⟨⟨⟨hRet, h41⟩, hstart⟩, h276⟩, h286⟩, hbucket⟩ := hface
  -- the receiver carries the label on the opposite face, in U0
  have hT' : tile (rotD j s d).opposite =
      some ((stripped c ++ tag s) ++ FrozenFrames.suffix j) := by
    rw [hT, ← hlab]
    rfl
  have hOut : OutHead ((stripped c ++ tag s) ++ FrozenFrames.suffix j) :=
    ((outHead_of_retNs hRet).append _).append _
  have hU0 : tile ∈ r5Inventory.stock :=
    (Inventory.mem_fibre.mp (star_fibre_subset_U0 _ _ hOut
      (Inventory.mem_fibre.mpr ⟨ht, hT'⟩))).1
  rw [← rotD_opposite] at hT'
  rcases owner_cases_frame tile hU0 _ (stripped c) s j (stripped_no_hash c) (Or.inl hRet) hT' with
    ⟨k, hk, hk199, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, rfl⟩
  · -- a repaired RET row
    right; left
    have hT2 := hT'
    rw [R5RetNativeJ.fN_face] at hT2
    obtain ⟨c', hc', hl'⟩ := Option.map_eq_some_iff.mp hT2
    rw [sideName_repairName] at hl'
    unfold FrozenFrames.label at hl'
    obtain ⟨hs, -, -⟩ := tag_parse_frame (stripped_no_hash c') (stripped_no_hash c) s j s j hl'
    have hcc := stripped_injective hs
    subst hcc
    have hq := hpre k hk
    simp only [beq_iff_eq, Bool.or_eq_true, Option.isSome_iff_exists] at hq
    rcases hq with hq | ⟨q, hq⟩
    · exact absurd hq hk199
    have hm := (mem_portFiber _ _ _).mpr ⟨row_mem k, hc'⟩
    change inventoryTileAt k.val ∈ ((indexBucket (PassDriverReturnGenerated.directionRows
      d.opposite) (c'.val + 1)).toList.map inventoryTileAt).toFinset at hm
    obtain ⟨k', hk', hkk⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hb := hbucket k' hk'
    obtain ⟨hlt, hb⟩ := hb
    have hkk' := inventoryTileAt_inj hlt k.isLt hkk
    subst hkk'
    rw [hq] at hb
    have hqd : q = d.opposite := by simpa using hb
    refine ⟨k.val, q, hq, rfl, ?_⟩
    rw [← rotD_opposite, hqd]
  · -- a RACE55 role
    right; right; left
    rw [rotD_opposite, rotD_eq_theta, ← theta_opposite, raceTile_theta] at hT'
    obtain ⟨b, hb, hbl⟩ := Option.map_eq_some_iff.mp hT'
    rw [target_eq] at hbl
    obtain ⟨hsp, -, -⟩ := tag_parse_frame (baseSpell_no_hash b) (stripped_no_hash c) s j s j hbl
    have hbR : RetNs (Race55Source.baseSpell b) := hsp ▸ hRet
    have hkind : RetKind b := by
      rcases retNs_baseSpell b hbR with ⟨k, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hcode : code b = c := by
      apply stripped_injective
      rw [stripped_code hkind, hsp]
    rcases retNs_baseSpell b hbR with ⟨k, rfl⟩ | rfl | rfl
    · exfalso
      apply hstart
      rw [← hcode]
      exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    · have hxp : d.opposite = PassDriverReturnGenerated.xp := h276 (by rw [← hcode]; rfl)
      have hp' := (Race55Source.nativeTile_some_iff _ _ _).mp hb
      generalize hbl' : BaseLabel.aEntry = b' at hp'
      generalize hf : d.opposite = f at hp'
      cases hp' with
      | ainIn =>
        refine ⟨rfl, ?_⟩
        rw [rotD_eq_theta, ← theta_opposite, hf]
      | startOut k =>
        exfalso
        unfold Race55Source.sOutLabel at hbl'
        split at hbl'
        · rename_i h91
          have hk : k = ⟨91, by omega⟩ := Fin.ext h91
          rw [hk, hxp] at hf
          exact sOut91_ne_xp hf.symm
        · cases hbl'
      | _ =>
        exfalso
        (try unfold Race55Source.aInLabel at hbl') <;> (try unfold Race55Source.aOutLabel at hbl') <;>
          (try unfold Race55Source.sInLabel at hbl') <;> (try split at hbl') <;> cases hbl'
    · exact absurd (by rw [← hcode]; rfl) h41
  · -- the side gate
    right; right; right
    have hcg : c = cdCode .dGate := stripped_injective (hg.trans stripped_gate.symm)
    have hyp : d.opposite = PassDriverReturnGenerated.yp := h286 (by rw [hcg]; rfl)
    refine ⟨rfl, ?_⟩
    rw [← rotD_opposite, hyp, gate_dir]

end Tile.Section4.Round3.R5StarRetContact

#print axioms Tile.Section4.Round3.R5StarRetContact.ret_contact
