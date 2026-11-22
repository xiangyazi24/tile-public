/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.RetLabels
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# the source analysis (2/7): the RET row table and the native spelling `fS`, face by face

`Tile.Construction.Return.RetResidue.fS 2 s` spells a RET stock tile as the RACE55 `start k` tile if
it is the `k`-th RET_START row, as the RACE55 `ain0` tile if it is row `199`, and as
`Tile.Construction.Return.RetNativeJ.fN 2 s` otherwise.  This file closes the three ways that case
split is used by the G2 table facts, from bounded checks on the 305-row source table
`Tile.Construction.Return.Generated.tileRows` (never on an installed stock):

* **row injectivity** (`inventoryTileAt_inj`): the six face codes of the 305 rows
  are pairwise distinct (`rowKeys_nodup`, one kernel evaluation);
* **the start and AIN rows are the RACE55 roles** (`start_faces`, `ain0_faces`,
  `claim_faces`): each such row's six faces are the typed RACE55 faces under the
  code map `code`, and the stripped spelling of a coded label is the RACE55 base
  spelling (`spellL_code`), so `fS 2 s` on those rows is the installed framed
  RACE55 tile (`fS_start`, `fS_ain0`, `fS_claim`);
* **the face law** (`fS_face`): on every row, `fS 2 s t (rotD 2 s e) = (t e).map (spellL s)`,
  which with `spellL_injective` is exactly `Tile.Construction.Native.GateFibre4.RetSpellRel s`
  (`retSpellRel`);
* **row classes** (`row_class`, `others_faces`, `ret_faces`, `w11_no_cd`,
  `cd_row_role`): every row is a start row, the AIN row, a repaired walk/C/D row,
  the claim row `72`, or one of 17 seed-link rows whose faces carry only the centre
  and seed-link labels; no RET template row carries the centre, the gate or the seed
  link; the only repaired walk row carrying a C′/D′ port is the KONN row `299`.

Also here: repaired rows are installed (`fN_mem_r5`) and no frame-2 spelled tile is
one of the six removed fork keys (`not_delete6_of_frame2`).
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated
  (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)
open Tile.Construction.Return.WinnerReturnForced (startHead)
open Tile.Construction.Return.RetNativeJ (retRows rotD fN)
open Tile.Construction.Return.RetResidue (fS)
open Tile.Construction.Return.RetLabels
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)
open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-! ## 1. Row injectivity -/

/-- The six face codes of a RET tile, as one number. -/
def rowKey (t : Tile.Construction.Return.Generated.PhysicalTile) : ℕ :=
  faceCode (t xm) + 291 * (faceCode (t xp) + 291 * (faceCode (t ym) +
    291 * (faceCode (t yp) + 291 * (faceCode (t zm) + 291 * faceCode (t zp)))))

/-- **The 305 rows are pairwise distinct six-face keys** (one kernel evaluation). -/
theorem rowKeys_nodup :
    ((List.finRange 305).map (fun i : Fin 305 => rowKey (inventoryTileAt i.val))).Nodup := by
  decide +kernel

theorem inventoryTileAt_inj {i j : ℕ} (hi : i < 305) (hj : j < 305)
    (h : inventoryTileAt i = inventoryTileAt j) : i = j := by
  have key : (⟨i, hi⟩ : Fin 305) = ⟨j, hj⟩ :=
    injective_of_nodup_map (fun i : Fin 305 => rowKey (inventoryTileAt i.val)) rowKeys_nodup
      (show rowKey (inventoryTileAt i) = rowKey (inventoryTileAt j) by rw [h])
  exact congrArg Fin.val key

theorem repairName_injective :
    Function.Injective Tile.Construction.Return.SourceDecomposition.repairName := by
  intro a b h
  rw [repairName_eq, repairName_eq] at h
  exact stripped_injective ((String.append_left_inj _).mp h)

/-! ## 2. The RET_START, AIN and claim rows are RACE55 roles -/

/-- The stock row of the `k`-th RET_START entry. -/
def startRow (k : Fin 92) : ℕ := (startT.getD k.val startHead).row

theorem startT_length : startT.length = 92 :=
    Tile.Construction.Return.WinnerReturnForced.length_startT

theorem startRow_eq (k : Fin 92) :
    startRow k = (startT[k.val]'(by rw [startT_length]; exact k.isLt)).row := by
  unfold startRow
  rw [List.getD_eq_getElem]

/-- The label index of `ret[('start',),k]`: the dictionary is sorted lexicographically, so the
start edges are not consecutive in `k`. -/
def startIdx : List ℕ := [185, 196, 207, 218, 229, 240, 251, 262, 273, 275, 186, 187, 188, 189, 190,
    191, 192, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211,
    212, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 230, 231, 232,
    233, 234, 235, 236, 237, 238, 239, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 252, 253,
    254, 255, 256, 257, 258, 259, 260, 261, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 274]

/-- The label index of `ret[('C',),i]`. -/
def cIdx : List ℕ := [139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 140, 141]

/-- The label index of `ret[('Dcont',),i]`. -/
def dcontIdx : List ℕ := [151, 162, 173, 178, 179, 180, 181, 182, 183, 184, 152, 153, 154, 155, 156,
    157, 158, 159, 160, 161, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177]

/-- The RET label code of the RACE55 base labels occurring on the RET_START, AIN and claim
rows (the four remaining constructors never occur there and get a dummy value). -/
def code : BaseLabel → Label
  | .climb => ⟨0, by decide⟩
  | .startEdge k => ⟨startIdx.getD k.val 0 % 290, Nat.mod_lt _ (by decide)⟩
  | .aEntry => ⟨276, by decide⟩
  | .ainEdge0 => ⟨41, by decide⟩
  | .centre => ⟨1, by decide⟩
  | .guideFork _ => ⟨289, by decide⟩
  | .resetTerminal _ => ⟨289, by decide⟩
  | .launchNorth _ => ⟨289, by decide⟩
  | .apexEdge _ _ => ⟨289, by decide⟩

/-- **Every RET_START row is the coded typed RACE55 `start k` tile.** -/
theorem start_faces : ∀ (k : Fin 92) (e : Direction 3),
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code := by
  decide +kernel

/-- **The AIN row `199` is the coded typed RACE55 `ain0` tile.** -/
theorem ain0_faces : ∀ e : Direction 3,
    inventoryTileAt 199 e = (nativeTile .ain0 e).map code := by
  decide +kernel

/-- **The claim row `72` is the coded typed RACE55 `claim` tile.** -/
theorem claim_faces : ∀ e : Direction 3,
    inventoryTileAt 72 e = (nativeTile .claim e).map code := by
  decide +kernel

/-- The RACE55 base labels of the RET side: climb, start edges, A entry, AIN edge, centre. -/
def RetKind (b : BaseLabel) : Prop :=
  b = .climb ∨ (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 ∨ b = .centre

theorem stripped_code_startEdge : ∀ k : Fin 91,
    stripped (code (.startEdge k)) = Tile.Construction.Race.Race55Source.baseSpell
        (.startEdge k) := by
  decide +kernel

theorem stripped_code_climb : stripped (code .climb) =
    Tile.Construction.Race.Race55Source.baseSpell .climb := by
  decide +kernel

theorem stripped_code_aEntry : stripped (code .aEntry) =
    Tile.Construction.Race.Race55Source.baseSpell .aEntry := by
  decide +kernel

theorem stripped_code_ainEdge0 :
    stripped (code .ainEdge0) = Tile.Construction.Race.Race55Source.baseSpell .ainEdge0 := by
  decide +kernel

theorem stripped_code_centre : stripped (code .centre) =
    Tile.Construction.Race.Race55Source.baseSpell .centre := by
  decide +kernel

theorem stripped_code {b : BaseLabel} (hb : RetKind b) :
    stripped (code b) = Tile.Construction.Race.Race55Source.baseSpell b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact stripped_code_climb
  · exact stripped_code_startEdge k
  · exact stripped_code_aEntry
  · exact stripped_code_ainEdge0
  · exact stripped_code_centre

/-- **The native spelling of a coded RET-side label is the framed RACE55 spelling.** -/
theorem spellL_code (s : Fin 4) {b : BaseLabel} (hb : RetKind b) :
    spellL s (code b) = Tile.Construction.Frames.Frozen.label 2
        (Tile.Construction.Race.Race55Source.spell (s, b)) := by
  rw [spellL_eq, stripped_code hb]
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix tag
  rw [suffix_two]

theorem retKind_start (k : Fin 92) (e : Direction 3) (b : BaseLabel)
    (h : nativeTile (.start k) e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | startIn k =>
    unfold Tile.Construction.Race.Race55Source.sInLabel
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  | startOut k =>
    unfold Tile.Construction.Race.Race55Source.sOutLabel
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem retKind_ain0 (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .ain0 e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | ainIn => exact Or.inr (Or.inr (Or.inl rfl))
  | ainOut => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem retKind_claim (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .claim e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | claimIn => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | claimOut => exact Or.inl rfl

/-- The face `rotD 2 s e` of the framed RACE55 tile of role `r` on side `s`. -/
theorem framed_face (s : Fin 4) (r : Role) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, r)) (rotD 2 s e) =
      (nativeTile r e).map (fun b => Tile.Construction.Frames.Frozen.label 2
          (Tile.Construction.Race.Race55Source.spell (s, b))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  unfold Tile.Construction.Return.RetNativeJ.rotD
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  dsimp only
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot, Option.map_map]
  rfl

/-! ## 3. `fS` on the three kinds of rows -/

theorem findIdx_eq_of {α : Type} (l : List α) (p : α → Bool) (k : ℕ) (hk : k < l.length)
    (hpk : p (l[k]'hk) = true)
    (hbefore : ∀ j (hj : j < k), p (l[j]'(Nat.lt_trans hj hk)) = false) :
    l.findIdx? p = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨hk, hpk, fun j hj => by simp [hbefore j hj]⟩

theorem startRows_nodup : (startT.map Entry.row).Nodup := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  exact Tile.Construction.Return.WinnerReturnForced.startRows_nodup

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by
  intro e he
  have hr : e.row ∈ Tile.Construction.Return.WinnerReturnForced.startRows := by
    rw [← Tile.Construction.Return.WinnerReturnForced.startT_rows]
    exact List.mem_map_of_mem he
  have h : ∀ r ∈ Tile.Construction.Return.WinnerReturnForced.startRows, r < 305 := by decide +kernel
  exact h _ hr

theorem startRow_lt (k : Fin 92) : startRow k < 305 := by
  rw [startRow_eq]
  exact start_row_lt _ (List.getElem_mem _)

theorem ain0_not_start : (199 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (199 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

theorem claim_not_start : (72 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (72 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

/-- **`fS 2 s` on the `k`-th RET_START row is the framed RACE55 `start k` tile.** -/
theorem fS_start (s : Fin 4) (k : Fin 92) :
    fS 2 s (inventoryTileAt (startRow k)) =
      Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, .start k)) := by
  have hk : k.val < startT.length := by rw [startT_length]; exact k.isLt
  unfold fS
  rw [findIdx_eq_of startT _ k.val hk (by apply decide_eq_true; rw [startRow_eq]) ?before]
  · dsimp only
    rw [dif_pos k.isLt]
  case before =>
    intro j hj
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt _ (List.getElem_mem _)) (startRow_lt k) heq
    rw [startRow_eq] at hrow
    have hj' : j < (startT.map Entry.row).length := by simp; omega
    have hk' : k.val < (startT.map Entry.row).length := by simp; exact hk
    have hnd := (List.getElem_inj (xs := startT.map Entry.row) (h₀ := hj') (h₁ := hk')
      startRows_nodup).mp (by simp only [List.getElem_map]; exact hrow)
    omega

/-- **`fS 2 s` on a row that is neither a RET_START row nor the AIN row is `fN 2 s`.** -/
theorem fS_nonstart (s : Fin 4) {i : ℕ} (hi : i < 305) (hns : i ∉ startT.map Entry.row)
    (h199 : i ≠ 199) :
    fS 2 s (inventoryTileAt i) = fN 2 s (inventoryTileAt i) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_neg]
    intro heq
    exact h199 (inventoryTileAt_inj hi (by decide) heq)
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) hi heq
    exact hns (hrow ▸ List.mem_map_of_mem he)

/-- **`fS 2 s` on the AIN row is the framed RACE55 `ain0` tile.** -/
theorem fS_ain0 (s : Fin 4) :
    fS 2 s (inventoryTileAt 199) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .ain0)) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_pos (show inventoryTileAt 199 = inventoryTileAt
        Tile.Construction.Return.RoleData.ain0.val from rfl)]
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) (by decide) heq
    exact ain0_not_start (hrow ▸ List.mem_map_of_mem he)

/-- **The face law of the native spelling**, on every stock row. -/
theorem fS_face (s : Fin 4) {i : ℕ} (hi : i < 305) (e : Direction 3) :
    fS 2 s (inventoryTileAt i) (rotD 2 s e) = (inventoryTileAt i e).map (spellL s) := by
  by_cases hst : i ∈ startT.map Entry.row
  · obtain ⟨en, hen, hrow⟩ := List.mem_map.mp hst
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hen
    have hk' : k < 92 := by rw [startT_length] at hk; exact hk
    have hsr : startRow ⟨k, hk'⟩ = i := by
      rw [startRow_eq]
      simp only [hek]
      exact hrow
    rw [← hsr, fS_start, framed_face, start_faces, Option.map_map]
    cases h : nativeTile (.start ⟨k, hk'⟩) e with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Function.comp_apply]
      rw [spellL_code s (retKind_start _ e b h)]
  · by_cases h199 : i = 199
    · subst h199
      rw [fS_ain0, framed_face, ain0_faces, Option.map_map]
      cases h : nativeTile .ain0 e with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        rw [spellL_code s (retKind_ain0 e b h)]
    · rw [fS_nonstart s hi hst h199]
      exact Tile.Construction.Return.RetLabels.fN_face s _ e

/-- **`fS 2 s` on the claim row `72` is the framed RACE55 claim tile.** -/
theorem fS_claim (s : Fin 4) :
    fS 2 s (inventoryTileAt 72) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .claim)) := by
  rw [fS_nonstart s (by decide) claim_not_start (by decide)]
  funext d
  obtain ⟨e, rfl⟩ := Tile.Construction.Return.CdInstalledRepair.rotD_surjective 2 s d
  rw [Tile.Construction.Return.RetLabels.fN_face, framed_face, claim_faces, Option.map_map]
  cases h : nativeTile .claim e with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Function.comp_apply]
    rw [spellL_code s (retKind_claim e b h)]

/-! ## 4. The RET spelling relation (table fact 1) -/

theorem rotD_opposite (s : Fin 4) (e : Direction 3) :
    (rotD 2 s e).opposite = rotD 2 s e.opposite := by
  simp only [Tile.Construction.Return.RetNativeJ.rotD, ← QuarterTurn.rotateDirection_opposite]

theorem mem_tail_of_right {A B : List Entry} {e : Entry} (hA : A ≠ []) (he : e ∈ B) :
    e ∈ (A ++ B).tail := by
  cases A with
  | nil => exact absurd (Eq.refl _) hA
  | cons a t =>
    simp only [List.cons_append, List.tail_cons]
    exact List.mem_append_right t he

theorem mem_tail_of_left {A B : List Entry} {e : Entry} (he : e ∈ A.tail) :
    e ∈ (A ++ B).tail := by
  cases A with
  | nil => simp at he
  | cons a t =>
    simp only [List.cons_append, List.tail_cons] at he ⊢
    exact List.mem_append_left B he

theorem append_ne_nil {A B : List Entry} (hA : A ≠ []) : A ++ B ≠ [] := by
  cases A with
  | nil => exact absurd (Eq.refl _) hA
  | cons a t => exact List.cons_ne_nil _ _

theorem ne_nil_of_eq_cons {A : List Entry} {a : Entry} (h : A = a :: A.tail) : A ≠ [] := by
  rw [h]
  exact List.cons_ne_nil _ _

/-- **Every template row is a stock row**: each template entry after the claim's neighbour is
the unique receiver of its predecessor along one of the checked route pieces
(`Tile.Construction.Return.Generated.rawRouteCheck_rows`). -/
theorem ret_lt : ∀ r ∈ retRows, r < 305 := by
  have hSc := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start false)
  have hSs := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start true)
  have hA := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_aPeriod false)
  have hMc := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_mid false)
  have hMs := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_mid true)
  have hB := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_bPeriod false)
  have hE := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      Tile.Construction.Return.WinnerReturnForced.chk_end
  obtain ⟨hac, has, hbc, hbs, -, -⟩ := Tile.Construction.Return.WinnerReturnForced.chk_heads
  have nS : startT ≠ [] := ne_nil_of_eq_cons Tile.Construction.Return.WinnerReturnForced.startT_cons
  have nSA : startT ++ Tile.Construction.Return.Generated.ainFork ≠ [] := append_ne_nil nS
  have nAs : Tile.Construction.Return.Generated.astopT ≠ [] := ne_nil_of_eq_cons has
  have nM : Tile.Construction.Return.Generated.astopT ++
      Tile.Construction.Return.Generated.binFork ≠ [] :=
    append_ne_nil nAs
  have ain : ∀ e ∈ Tile.Construction.Return.Generated.ainFork, e.row < 305 := fun e he =>
    hSc e (mem_tail_of_left (mem_tail_of_right nS he))
  have bin : ∀ e ∈ Tile.Construction.Return.Generated.binFork, e.row < 305 := fun e he =>
    hMc e (mem_tail_of_left (mem_tail_of_right nAs he))
  intro r hr
  unfold Tile.Construction.Return.RetNativeJ.retRows at hr
  obtain ⟨e, he, hre⟩ := List.mem_map.mp hr
  rw [← hre]
  simp only [List.mem_append] at he
  rcases he with (((((he | he) | he) | he) | he) | he) | he
  · exact start_row_lt e he
  · exact ain e he
  · unfold Tile.Construction.Return.WinnerReturnForced.aPeriod at he
    rcases List.mem_append.mp he with he | he
    · rw [hac] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he, Tile.Construction.Return.WinnerReturnForced.atE_row, ← Tile.Construction.Return.WinnerReturnForced.aExit_false]
        exact hSc _ (mem_tail_of_right nSA (List.mem_singleton_self _))
      · exact hA e (mem_tail_of_left (mem_tail_of_left he))
    · exact ain e he
  · rw [has] at he
    rcases List.mem_cons.mp he with he | he
    · rw [he, ← Tile.Construction.Return.WinnerReturnForced.aExit_true]
      exact hSs _ (mem_tail_of_right nSA (List.mem_singleton_self _))
    · exact hMc e (mem_tail_of_left (mem_tail_of_left he))
  · exact bin e he
  · unfold Tile.Construction.Return.WinnerReturnForced.bPeriod at he
    rcases List.mem_append.mp he with he | he
    · rw [hbc] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he, Tile.Construction.Return.WinnerReturnForced.atE_row, ← Tile.Construction.Return.WinnerReturnForced.bExit_false]
        exact hMc _ (mem_tail_of_right nM (List.mem_singleton_self _))
      · exact hB e (mem_tail_of_left (mem_tail_of_left he))
    · exact bin e he
  · rw [hbs] at he
    rcases List.mem_cons.mp he with he | he
    · rw [he, ← Tile.Construction.Return.WinnerReturnForced.bExit_true]
      exact hMs _ (mem_tail_of_right nM (List.mem_singleton_self _))
    · exact hE e (mem_tail_of_left he)

/-! ## 5. Row classes -/

abbrev w11 : List (Fin 305) := Tile.Construction.Return.RoleData.walk11Continuation
abbrev realC : List (Fin 305) := Tile.Construction.Return.RoleData.realC
abbrev realD : List (Fin 305) := Tile.Construction.Return.RoleData.realD

/-- The seed-link rows (and the one centre-carrying row `302`). -/
def others : List (Fin 305) :=
  [0, 62, 69, 70, 71, 144, 145, 146, 147, 165, 166, 167, 300, 301, 302, 303, 304]

/-- **Every row is a RET_START row, the AIN row, a repaired walk/C/D row, the claim row or a
seed-link row.** -/
theorem row_class : ∀ i : Fin 305,
    i.val ∈ startT.map Entry.row ∨ i.val = 199 ∨ i ∈ w11 ∨ i ∈ realC ∨ i ∈ realD ∨
      i.val = 72 ∨ i ∈ others := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i : Fin 305,
      i.val ∈ Tile.Construction.Return.WinnerReturnForced.startRows ∨ i.val = 199 ∨ i ∈ w11 ∨ i ∈
          realC ∨ i ∈ realD ∨
        i.val = 72 ∨ i ∈ others := by
    decide +kernel
  exact h

/-- The seed-link rows carry only the centre and seed-link labels. -/
theorem others_faces : ∀ i ∈ others, ∀ e : Direction 3,
    inventoryTileAt i.val e = none ∨ inventoryTileAt i.val e = some 1 ∨
      inventoryTileAt i.val e = some 289 := by
  decide +kernel

/-- **No RET template row carries the centre, the gate or the seed link.** -/
theorem ret_faces : ∀ r ∈ retRows, ∀ e : Direction 3,
    inventoryTileAt r e ≠ some 1 ∧ inventoryTileAt r e ≠ some 286 ∧
      inventoryTileAt r e ≠ some 289 := by
  decide +kernel

theorem repair_not_start : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉
      Tile.Construction.Return.WinnerReturnForced.startRows := by
    decide +kernel
  exact h

/-- The RET label code of a C′/D′ port. -/
def cdCode : Tile.Construction.Labels.CDprime.Port → Label
  | .konn => ⟨288, by decide⟩
  | .cEdge i => ⟨cIdx.getD i.val 0 % 290, Nat.mod_lt _ (by decide)⟩
  | .dEntry => ⟨285, by decide⟩
  | .dCont => ⟨284, by decide⟩
  | .dStop => ⟨287, by decide⟩
  | .contEdge i => ⟨dcontIdx.getD i.val 0 % 290, Nat.mod_lt _ (by decide)⟩
  | .dGate => ⟨286, by decide⟩

theorem stripped_cdCode : ∀ p : Tile.Construction.Labels.CDprime.Port,
    stripped (cdCode p) = "c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++
        "]" := by
  decide +kernel

/-- **The only repaired walk row carrying a C′/D′ port is the KONN row `299`.** -/
theorem w11_no_cd : ∀ i ∈ w11, i.val ≠ 299 →
    ∀ (e : Direction 3) (p : Tile.Construction.Labels.CDprime.Port), inventoryTileAt i.val e ≠
        some (cdCode p) := by
  decide +kernel

/-- Every real C/D row is the row of a C′/D′ role. -/
theorem cd_row_role : ∀ i ∈ realC ++ realD,
    ∃ r : Tile.Construction.Labels.CDprime.Role, Tile.Construction.Return.CdInstalledRepair.roleRow
        r = i := by
  decide +kernel

/-! ## 6. Installation of the repaired rows; the six removed keys -/

theorem repair_mem (i : Fin 305) (hi : i ∈ w11 ++ realC ++ realD) (h199 : i.val ≠ 199) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt i.val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  rw [Tile.Construction.Return.SourceDecomposition.repair_mem_iff]
  have hmem : ∀ L : List (Fin 305), i ∈ L →
      GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt i.val) ∈
        (Tile.Construction.Family.Family.ofList (L.filterMap
            Tile.Construction.Return.SourceDecomposition.repairTile?)).stock := by
    intro L hL
    rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap]
    exact ⟨i, hL, Tile.Construction.Return.CdInstalledRepair.repairTile?_some i⟩
  simp only [List.mem_append] at hi
  rcases hi with (hw | hc) | hd
  · refine Or.inl ⟨hmem _ hw, ?_⟩
    unfold Tile.Construction.Return.SourceDecomposition.retAin0?
    rw [Tile.Construction.Return.CdInstalledRepair.repairTile?_some]
    intro h
    have hr := GlueLift.liftTile_injective _ repairName_injective (Option.some.inj h)
    exact h199 (inventoryTileAt_inj i.isLt (by decide) hr)
  · exact Or.inr (Or.inl (hmem _ hc))
  · exact Or.inr (Or.inr (hmem _ hd))

/-- The six source fork faces carry no `'@'`. -/
theorem fork_no_at (p : Bool) (d : Direction 3) (y : String)
    (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d = some y) :
    '@' ∉ y.toList := by
  have key : ∀ (p : Bool) (d : Direction 3),
      ∀ z ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
          (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
        '@' ∉ z.toList := by
    decide +kernel
  exact key p d y (by rw [h]; simp)

/-- **A tile with a frame-2 label (`… ++ "@F2"`) on some face is not a removed fork key.** -/
theorem not_delete6_of_frame2 (t : PhysicalTile 3 String) (d : Direction 3) (x : String)
    (h : t d =
        some (x ++ "@F2")) : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        t := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff]
  rintro ⟨j, p, hj, rfl⟩
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp h
  have hy' : '@' ∉ y.toList := fork_no_at p _ y hy
  unfold Tile.Construction.Frames.Frozen.label at hxy
  have hl := congrArg String.toList hxy
  rw [String.toList_append, String.toList_append] at hl
  have hsuf : Tile.Construction.Frames.Frozen.suffix j = "" ∨
      Tile.Construction.Frames.Frozen.suffix j = "@F1" ∨
      Tile.Construction.Frames.Frozen.suffix j = "@F3" := by
    fin_cases j
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact absurd rfl hj
    · exact Or.inr (Or.inr (by decide))
  rcases hsuf with h0 | h1 | h3
  · rw [h0] at hl
    apply hy'
    rw [show y.toList = y.toList ++ ("" : String).toList from by simp, hl]
    simp
  · rw [h1] at hl
    have := List.append_inj_right' hl (by decide)
    exact absurd this (by decide)
  · rw [h3] at hl
    have := List.append_inj_right' hl (by decide)
    exact absurd this (by decide)

end Tile.Construction.Return.RetRows

#print axioms Tile.Construction.Return.RetRows.inventoryTileAt_inj
#print axioms Tile.Construction.Return.RetRows.fS_start
#print axioms Tile.Construction.Return.RetRows.fS_face
#print axioms Tile.Construction.Return.RetRows.fS_claim
#print axioms Tile.Construction.Return.RetRows.not_delete6_of_frame2
