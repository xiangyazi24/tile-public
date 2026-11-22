/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Race.Contact

/-!
# RET and RET_SIDE: a linear contact checker over the RET rows, and its soundness

The repaired RET rows (`w11 ++ realC ++ realD`, row `199` removed) are numeric rows of
`Tile.Construction.Return.Generated.tileRows`; their faces exist only there.  This module states the
whole-U* contact of every such row, at every outer frame `j` and side `s`, conditional on one
Boolean `retCheck`, and proves that implication once (`ret_contact`).
`Tile.Construction.Return.RetContactRun` evaluates `retCheck` in the kernel.

## The data and the check

`predList` assigns each repaired row its input face (`0 … 5` for `xm, xp, ym, yp, zm, zp`,
`6` for a row with no assignment): the propagation from row `150` (input `xp`, fed by RACE55
`ain0`) over the receiver buckets `directionRows`, each row entered on the face that carries a
label sent towards it.  An assigned face is always nonblank (`predList_face`); the check below
validates the assignment.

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
(`Tile.Construction.Race.Labels.star_fibre_subset_U0`) and `owner_cases_frame` makes `B` a repaired
RET row `k` of the same frame and side, a RACE55 role, or the side gate.  Row `k` carries `c` on
`d.opposite`, so it is in the bucket and its input is `d.opposite`; a RACE55 role must receive
through a port of the same base label, which the check restricts to `ain0` on `xp`; the gate
case is the `286` clause.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Return.Generated (Label inventoryTileAt)
open Tile.Construction.Return.RetNativeJ (rotD fN)
open Tile.Construction.Return.RetLabels
open Tile.Construction.Return.RetRows
open Tile.Construction.Family.Owners
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)
open Tile.Construction.Race.Labels
open Tile.Construction.Race.Spell
open Tile.Construction.Race.RetFibre
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-! ## 1. Data and checker -/

def dirOf : ℕ → Option (Direction 3)
  | 0 => some Tile.Construction.Return.Generated.xm
  | 1 => some Tile.Construction.Return.Generated.xp
  | 2 => some Tile.Construction.Return.Generated.ym
  | 3 => some Tile.Construction.Return.Generated.yp
  | 4 => some Tile.Construction.Return.Generated.zm
  | 5 => some Tile.Construction.Return.Generated.zp
  | _ => none

/-- The face index of the opposite face. -/
def oppIdx (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else d - 1

/-- Row `k` may take input face `e`: the face exists and is nonblank. -/
def faceOn (k e : ℕ) : Bool :=
  match dirOf e with
  | some d => (inventoryTileAt k d).isSome
  | none => false

/-- The propagation state: the input face of each row (`6`: none so far) and the queue. -/
abbrev PState := (ℕ → ℕ) × List ℕ

/-- Give the unassigned row `k` (other than the removed row `199`) the input face `e`, if that face
is nonblank, and queue it. -/
def assign (p : PState) (k e : ℕ) : PState :=
  if p.1 k = 6 && k != 199 && faceOn k e then (fun j => if j = k then e else p.1 j, p.2 ++ [k])
  else p

/-- Row `i` sends on every nonblank face `d` other than its input: every row of the receiver
bucket of `(d.opposite, c)` for its label `c` receives there. -/
def visit (p : PState) (i : ℕ) : PState :=
  (List.range 6).foldl (fun p d =>
    if d = p.1 i then p else
    match dirOf d with
    | none => p
    | some dd =>
      match inventoryTileAt i dd with
      | none => p
      | some c =>
        (indexBucket (Tile.Construction.Return.Generated.directionRows dd.opposite)
            (c.val + 1)).toList.foldl
          (fun p k => if k = i then p else assign p k (oppIdx d)) p) p

/-- The propagation, one queued row per step. -/
def propagate : ℕ → PState → (ℕ → ℕ)
  | 0, p => p.1
  | _ + 1, (f, []) => f
  | n + 1, (f, i :: q) => propagate n (visit (f, q) i)

/-- The start: row `150` has input `xp` (fed by RACE55 `ain0`). -/
def start : PState := (fun j => if j = 150 then 1 else 6, [150])

/-- The input face of each RET row (`0 … 5` for `xm, xp, ym, yp, zm, zp`, `6`: none): the
propagation from row `150`. -/
def predList : List ℕ := (List.range 305).map (propagate 400 start)

/-! ### Every assigned input face is nonblank -/

/-- Every assigned face is a nonblank face of its row. -/
def Inv (f : ℕ → ℕ) : Prop := ∀ k, f k ≠ 6 → faceOn k (f k) = true

theorem assign_inv (p : PState) (k e : ℕ) (h : Inv p.1) : Inv (assign p k e).1 := by
  unfold assign
  split
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    intro j hj
    by_cases hjk : j = k
    · subst hjk; simpa using hg.2
    · simp only [hjk, ↓reduceIte] at hj ⊢
      exact h j hj
  · exact h

theorem foldl_assign_inv (i d : ℕ) : ∀ (l : List ℕ) (p : PState), Inv p.1 →
    Inv (l.foldl (fun p k => if k = i then p else assign p k d) p).1
  | [], _, h => h
  | k :: l, p, h => by
    rw [List.foldl_cons]
    apply foldl_assign_inv i d l
    split
    · exact h
    · exact assign_inv p k d h

theorem visit_inv (p : PState) (i : ℕ) (h : Inv p.1) : Inv (visit p i).1 := by
  unfold visit
  generalize List.range 6 = ds
  induction ds generalizing p with
  | nil => exact h
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · exact foldl_assign_inv i _ _ p h

theorem propagate_inv : ∀ (n : ℕ) (p : PState), Inv p.1 → Inv (propagate n p)
  | 0, p, h => h
  | n + 1, (f, []), h => h
  | n + 1, (f, i :: q), h => propagate_inv n _ (visit_inv (f, q) i h)

/-- Assigning another row never changes an already assigned input. -/
theorem assign_preserves (p : PState) (k e j : ℕ) (hj : p.1 j ≠ 6) :
    (assign p k e).1 j = p.1 j := by
  by_cases hkj : k = j
  · subst k
    simp [assign, hj]
  · unfold assign
    split
    · simp [Ne.symm hkj]
    · rfl

/-- A receiver-bucket traversal preserves every previously assigned value. -/
theorem foldl_assign_preserves (i d j v : ℕ) (hv : v ≠ 6) :
    ∀ (l : List ℕ) (p : PState), p.1 j = v →
      (l.foldl (fun p k => if k = i then p else assign p k d) p).1 j = v
  | [], _, h => h
  | k :: l, p, h => by
    rw [List.foldl_cons]
    apply foldl_assign_preserves i d j v hv l
    split
    · exact h
    · have hj : p.1 j ≠ 6 := by
        rw [h]
        exact hv
      exact (assign_preserves p k d j hj).trans h

/-- Visiting a row does not overwrite a previously assigned input. -/
theorem visit_preserves (p : PState) (i j v : ℕ) (h : p.1 j = v) (hv : v ≠ 6) :
    (visit p i).1 j = v := by
  unfold visit
  generalize List.range 6 = ds
  induction ds generalizing p with
  | nil => exact h
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · exact foldl_assign_preserves i _ j v hv _ p h

/-- The mapped range returns the propagation value at each valid index. -/
theorem predList_getD_of_lt (k : ℕ) (hk : k < 305) :
    predList.getD k 6 = propagate 400 start k := by
  simp [predList, List.getD_eq_getElem?_getD, hk]

/-- Every propagation step preserves each already assigned value. -/
theorem propagate_preserves (j v : ℕ) (hv : v ≠ 6) :
    ∀ (n : ℕ) (p : PState), p.1 j = v → propagate n p j = v
  | 0, p, h => h
  | n + 1, (f, []), h => h
  | n + 1, (f, i :: q), h =>
      propagate_preserves j v hv n _ (visit_preserves (f, q) i j v h hv)

theorem start_inv : Inv start.1 := by
  intro j hj
  by_cases h : j = 150
  · subst h; decide +kernel
  · simp [start, h] at hj

theorem predList_face (k : ℕ) (h : predList.getD k 6 ≠ 6) : faceOn k (predList.getD k 6) =
    true := by
  have hk : k < 305 := by
    by_contra hk
    exact h (List.getD_eq_default _ _ (by
      simp only [predList, List.length_map, List.length_range]
      omega))
  have he : predList.getD k 6 = propagate 400 start k := by
    simp [predList, List.getD_eq_getElem?_getD, hk]
  rw [he] at h ⊢
  exact propagate_inv 400 start start_inv k h

/-- The assigned input face of row `k`. -/
def predOf (k : ℕ) : Option (Direction 3) := dirOf (predList.getD k 6)

/-- The six directions in row order. -/
def directions : List (Direction 3) :=
  [Tile.Construction.Return.Generated.xm, Tile.Construction.Return.Generated.xp,
      Tile.Construction.Return.Generated.ym,
    Tile.Construction.Return.Generated.yp, Tile.Construction.Return.Generated.zm,
        Tile.Construction.Return.Generated.zp]

theorem mem_directions : ∀ d : Direction 3, d ∈ directions := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [directions, Tile.Construction.Return.Generated.xm, Tile.Construction.Return.Generated.xp,
      Tile.Construction.Return.Generated.ym, Tile.Construction.Return.Generated.yp,
          Tile.Construction.Return.Generated.zm,
      Tile.Construction.Return.Generated.zp]

/-- The label codes of the RET_START edges. -/
def startCodes : List ℕ := (List.finRange 91).map fun k => (code (.startEdge k)).val

/-- The local property of a non-input face `d` carrying label `c`. -/
def faceOK (d : Direction 3) (c : Label) : Bool :=
  decide (RetNs (stripped c)) && decide (c.val ≠ 41) && decide (c.val ∉ startCodes) &&
    decide (c.val = 276 → d.opposite = Tile.Construction.Return.Generated.xp) &&
    decide (c.val = 286 → d.opposite = Tile.Construction.Return.Generated.yp) &&
    (indexBucket (Tile.Construction.Return.Generated.directionRows d.opposite)
        (c.val + 1)).toList.all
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

theorem predList_length : predList.length = 305 := by simp [predList]

theorem predOf_lt {i : ℕ} {p : Direction 3} (h : predOf i = some p) : i < 305 := by
  by_contra hi
  rw [predOf, List.getD_eq_default _ _ (by rw [predList_length]; omega)] at h
  cases h

/-- **An assigned input face is nonblank** (by the propagation's own guard, no row walk). -/
theorem predOf_face {i : ℕ} {p : Direction 3} (h : predOf i = some p) :
    (inventoryTileAt i p).isSome = true := by
  have hne : predList.getD i 6 ≠ 6 := by
    intro h6
    rw [predOf, h6] at h
    cases h
  have hf := predList_face i hne
  unfold predOf at h
  unfold faceOn at hf
  rw [h] at hf
  exact hf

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
theorem retNs_baseSpell (b : BaseLabel) (h : RetNs
    (Tile.Construction.Race.Race55Source.baseSpell b)) :
    (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 := by
  have h11 := retNs_take h
  rw [take11] at h11
  cases b with
  | startEdge k => exact Or.inl ⟨k, rfl⟩
  | aEntry => exact Or.inr (Or.inl rfl)
  | ainEdge0 => exact Or.inr (Or.inr rfl)
  | _ => exact absurd h11 (by simp only [cls11] <;> decide)

theorem sOut91_ne_xp : Tile.Construction.Race.Race55Source.sOut ⟨91, by omega⟩ ≠
    Tile.Construction.Return.Generated.xp := by
  decide

theorem gate_dir (j s : Fin 4) :
    rotD j s Tile.Construction.Return.Generated.yp =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j := by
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
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fN j s (inventoryTileAt i)) tile e) :
    (e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i) (rotD j s p) = some label ∧
      tile (rotD j s p).opposite = some label) ∨
    (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧ e.opposite = rotD j s q) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Tile.Construction.Race.Race55Source.xp) ∨
    (tile = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j) := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ := rotD_surjective j s e
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  -- the checker at row `i`, face `d`
  have hX' := hX
  rw [Tile.Construction.Return.RetNativeJ.fN_face] at hX'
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
      some ((stripped c ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [hT, ← hlab]
    rfl
  have hOut : OutHead ((stripped c ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j) :=
    ((outHead_of_retNs hRet).append _).append _
  have hU0 : tile ∈ r5Inventory.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp (star_fibre_subset_U0 _ _ hOut
      (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hT'⟩))).1
  rw [← rotD_opposite] at hT'
  rcases owner_cases_frame tile hU0 _ (stripped c) s j (stripped_no_hash c) (Or.inl hRet) hT' with
    ⟨k, hk, hk199, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, rfl⟩
  · -- a repaired RET row
    right; left
    have hT2 := hT'
    rw [Tile.Construction.Return.RetNativeJ.fN_face] at hT2
    obtain ⟨c', hc', hl'⟩ := Option.map_eq_some_iff.mp hT2
    rw [sideName_repairName] at hl'
    unfold Tile.Construction.Frames.Frozen.label at hl'
    obtain ⟨hs, -, -⟩ := tag_parse_frame (stripped_no_hash c') (stripped_no_hash c) s j s j hl'
    have hcc := stripped_injective hs
    subst hcc
    have hq := hpre k hk
    simp only [beq_iff_eq, Bool.or_eq_true, Option.isSome_iff_exists] at hq
    rcases hq with hq | ⟨q, hq⟩
    · exact absurd hq hk199
    have hm := (mem_portFiber _ _ _).mpr ⟨row_mem k, hc'⟩
    change inventoryTileAt k.val ∈ ((indexBucket (Tile.Construction.Return.Generated.directionRows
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
    have hbR : RetNs (Tile.Construction.Race.Race55Source.baseSpell b) := hsp ▸ hRet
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
    · have hxp : d.opposite = Tile.Construction.Return.Generated.xp := h276 (by rw [← hcode]; rfl)
      have hp' := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
      generalize hbl' : BaseLabel.aEntry = b' at hp'
      generalize hf : d.opposite = f at hp'
      cases hp' with
      | ainIn =>
        refine ⟨rfl, ?_⟩
        rw [rotD_eq_theta, ← theta_opposite, hf]
      | startOut k =>
        exfalso
        unfold Tile.Construction.Race.Race55Source.sOutLabel at hbl'
        split at hbl'
        · rename_i h91
          have hk : k = ⟨91, by omega⟩ := Fin.ext h91
          rw [hk, hxp] at hf
          exact sOut91_ne_xp hf.symm
        · cases hbl'
      | _ =>
        exfalso
        (try unfold Tile.Construction.Race.Race55Source.aInLabel at hbl') <;> (try unfold Tile.Construction.Race.Race55Source.aOutLabel at hbl') <;>
          (try unfold Tile.Construction.Race.Race55Source.sInLabel
                  at hbl') <;> (try split at hbl') <;> cases hbl'
    · exact absurd (by rw [← hcode]; rfl) h41
  · -- the side gate
    right; right; right
    have hcg : c = cdCode .dGate := stripped_injective (hg.trans stripped_gate.symm)
    have hyp : d.opposite = Tile.Construction.Return.Generated.yp := h286 (by rw [hcg]; rfl)
    refine ⟨rfl, ?_⟩
    rw [← rotD_opposite, hyp, gate_dir]

end Tile.Construction.Return.RetContact

#print axioms Tile.Construction.Return.RetContact.ret_contact
