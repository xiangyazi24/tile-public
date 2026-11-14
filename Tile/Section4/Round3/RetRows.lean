/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetLabels
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# the source analysis (2/7): the RET row table and the native spelling `fS`, face by face

`R5RetResidue.fS 2 s` spells a RET stock tile as the RACE55 `start k` tile if it is
the `k`-th RET_START row, as the RACE55 `ain0` tile if it is row `199`, and as
`R5RetNativeJ.fN 2 s` otherwise.  This file closes the three ways that case split
is used by the G2 table facts, from bounded checks on the 305-row source table
`PassDriverReturnGenerated.tileRows` (never on an installed stock):

* **row injectivity** (`inventoryTileAt_inj`): the six face codes of the 305 rows
  are pairwise distinct (`rowKeys_nodup`, one kernel evaluation);
* **the start and AIN rows are the RACE55 roles** (`start_faces`, `ain0_faces`,
  `claim_faces`): each such row's six faces are the typed RACE55 faces under the
  code map `code`, and the stripped spelling of a coded label is the RACE55 base
  spelling (`spellL_code`), so `fS 2 s` on those rows is the installed framed
  RACE55 tile (`fS_start`, `fS_ain0`, `fS_claim`);
* **the face law** (`fS_face`): on every row, `fS 2 s t (rotD 2 s e) = (t e).map (spellL s)`,
  which with `spellL_injective` is exactly `R5GateFibre4.RetSpellRel s` (`retSpellRel`);
* **row classes** (`row_class`, `others_faces`, `ret_faces`, `w11_no_cd`,
  `cd_row_role`): every row is a start row, the AIN row, a repaired walk/C/D row,
  the claim row `72`, or one of 17 seed-link rows whose faces carry only the centre
  and seed-link labels; no RET template row carries the centre, the gate or the seed
  link; the only repaired walk row carrying a C′/D′ port is the KONN row `299`.

Also here: repaired rows are installed (`fN_mem_r5`) and no frame-2 spelled tile is
one of the six removed fork keys (`not_delete6_of_frame2`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverReturnGenerated
  (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)
open Tile.Section4.Round3.PassDriverReturn (startHead)
open Tile.Section4.Round3.R5RetNativeJ (retRows rotD fN)
open Tile.Section4.Round3.R5RetResidue (fS)
open Tile.Section4.Round3.RetLabels
open Tile.Section4.U4.Race55Source (BaseLabel Role nativeTile stringFamily)
open Tile.Section4.Round3.QT (rhoPow)

attribute [local irreducible] Inventory.stock

/-! ## 1. Row injectivity -/

/-- The six face codes of a RET tile, as one number. -/
def rowKey (t : PassDriverReturnGenerated.PhysicalTile) : ℕ :=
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

theorem repairName_injective : Function.Injective ReturnStructural.repairName := by
  intro a b h
  rw [repairName_eq, repairName_eq] at h
  exact stripped_injective ((String.append_left_inj _).mp h)

/-! ## 2. The RET_START, AIN and claim rows are RACE55 roles -/

/-- The stock row of the `k`-th RET_START entry. -/
def startRow (k : Fin 92) : ℕ := (startT.getD k.val startHead).row

theorem startT_length : startT.length = 92 := by decide

theorem startRow_eq (k : Fin 92) :
    startRow k = (startT[k.val]'(by rw [startT_length]; exact k.isLt)).row := by
  unfold startRow
  rw [List.getD_eq_getElem]

/-- The label index of `ret[('start',),k]`: the dictionary is sorted lexicographically, so the
start edges are not consecutive in `k`. -/
def startIdx : List ℕ := [185, 196, 207, 218, 229, 240, 251, 262, 273, 275, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 274]

/-- The label index of `ret[('C',),i]`. -/
def cIdx : List ℕ := [139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 140, 141]

/-- The label index of `ret[('Dcont',),i]`. -/
def dcontIdx : List ℕ := [151, 162, 173, 178, 179, 180, 181, 182, 183, 184, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177]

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
    stripped (code (.startEdge k)) = Race55Source.baseSpell (.startEdge k) := by
  decide +kernel

theorem stripped_code_climb : stripped (code .climb) = Race55Source.baseSpell .climb := by
  decide +kernel

theorem stripped_code_aEntry : stripped (code .aEntry) = Race55Source.baseSpell .aEntry := by
  decide +kernel

theorem stripped_code_ainEdge0 :
    stripped (code .ainEdge0) = Race55Source.baseSpell .ainEdge0 := by
  decide +kernel

theorem stripped_code_centre : stripped (code .centre) = Race55Source.baseSpell .centre := by
  decide +kernel

theorem stripped_code {b : BaseLabel} (hb : RetKind b) :
    stripped (code b) = Race55Source.baseSpell b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact stripped_code_climb
  · exact stripped_code_startEdge k
  · exact stripped_code_aEntry
  · exact stripped_code_ainEdge0
  · exact stripped_code_centre

/-- **The native spelling of a coded RET-side label is the framed RACE55 spelling.** -/
theorem spellL_code (s : Fin 4) {b : BaseLabel} (hb : RetKind b) :
    spellL s (code b) = FrozenFrames.label 2 (Race55Source.spell (s, b)) := by
  rw [spellL_eq, stripped_code hb]
  unfold FrozenFrames.label Race55Source.spell SourceSpell.side SourceSpell.suffix tag
  rw [suffix_two]

theorem retKind_start (k : Fin 92) (e : Direction 3) (b : BaseLabel)
    (h : nativeTile (.start k) e = some b) : RetKind b := by
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | startIn k =>
    unfold Race55Source.sInLabel
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  | startOut k =>
    unfold Race55Source.sOutLabel
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem retKind_ain0 (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .ain0 e = some b) : RetKind b := by
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | ainIn => exact Or.inr (Or.inr (Or.inl rfl))
  | ainOut => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem retKind_claim (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .claim e = some b) : RetKind b := by
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | claimIn => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | claimOut => exact Or.inl rfl

/-- The face `rotD 2 s e` of the framed RACE55 tile of role `r` on side `s`. -/
theorem framed_face (s : Fin 4) (r : Role) (e : Direction 3) :
    FrozenFrames.tile 2 (stringFamily.gen (s, r)) (rotD 2 s e) =
      (nativeTile r e).map (fun b => FrozenFrames.label 2 (Race55Source.spell (s, b))) := by
  rw [FrozenFrames.tile_apply]
  unfold R5RetNativeJ.rotD
  rw [R5GateFibre2.perm_symm_rot, R5FamNativeCentre.stringFamily_face]
  dsimp only
  rw [R5GateFibre2.perm_symm_rot, Option.map_map]
  rfl

/-! ## 3. `fS` on the three kinds of rows -/

theorem findIdx_eq_of {α : Type} (l : List α) (p : α → Bool) (k : ℕ) (hk : k < l.length)
    (hpk : p (l[k]'hk) = true)
    (hbefore : ∀ j (hj : j < k), p (l[j]'(Nat.lt_trans hj hk)) = false) :
    l.findIdx? p = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨hk, hpk, fun j hj => by simp [hbefore j hj]⟩

theorem startRows_nodup : (startT.map Entry.row).Nodup := by decide +kernel

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by decide +kernel

theorem startRow_lt (k : Fin 92) : startRow k < 305 := by
  rw [startRow_eq]
  exact start_row_lt _ (List.getElem_mem _)

theorem ain0_not_start : (199 : ℕ) ∉ startT.map Entry.row := by decide +kernel

theorem claim_not_start : (72 : ℕ) ∉ startT.map Entry.row := by decide +kernel

/-- **`fS 2 s` on the `k`-th RET_START row is the framed RACE55 `start k` tile.** -/
theorem fS_start (s : Fin 4) (k : Fin 92) :
    fS 2 s (inventoryTileAt (startRow k)) =
      FrozenFrames.tile 2 (stringFamily.gen (s, .start k)) := by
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
    fS 2 s (inventoryTileAt 199) = FrozenFrames.tile 2 (stringFamily.gen (s, .ain0)) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_pos (show inventoryTileAt 199 = inventoryTileAt ReturnRoleData.ain0.val from rfl)]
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
      exact RetLabels.fN_face s _ e

/-- **`fS 2 s` on the claim row `72` is the framed RACE55 claim tile.** -/
theorem fS_claim (s : Fin 4) :
    fS 2 s (inventoryTileAt 72) = FrozenFrames.tile 2 (stringFamily.gen (s, .claim)) := by
  rw [fS_nonstart s (by decide) claim_not_start (by decide)]
  funext d
  obtain ⟨e, rfl⟩ := R5CdInstalledRepair.rotD_surjective 2 s d
  rw [RetLabels.fN_face, framed_face, claim_faces, Option.map_map]
  cases h : nativeTile .claim e with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Function.comp_apply]
    rw [spellL_code s (retKind_claim e b h)]

/-! ## 4. The RET spelling relation (table fact 1) -/

theorem rotD_opposite (s : Fin 4) (e : Direction 3) :
    (rotD 2 s e).opposite = rotD 2 s e.opposite := by
  simp only [R5RetNativeJ.rotD, ← QuarterTurn.rotateDirection_opposite]

theorem ret_lt : ∀ r ∈ retRows, r < 305 := by decide +kernel

/-- **`RetSpellRel s`**: the spelled RET faces bond exactly as the source faces do. -/
theorem retSpellRel (s : Fin 4) : R5GateFibre4.RetSpellRel s := by
  intro u hu e t ht
  obtain ⟨r, hr, rfl⟩ := hu
  have ht' : t ∈ PassDriverReturnGenerated.tileSet := ht
  obtain ⟨i, hi, rfl⟩ := (PassDriverReturnGenerated.tileSet_inventory_iff t).mp ht'
  rw [rotD_opposite, fS_face s hi, fS_face s (ret_lt r hr), Option.isSome_map,
    (Option.map_injective (spellL_injective s)).eq_iff]

/-! ## 5. Row classes -/

abbrev w11 : List (Fin 305) := ReturnRoleData.walk11Continuation
abbrev realC : List (Fin 305) := ReturnRoleData.realC
abbrev realD : List (Fin 305) := ReturnRoleData.realD

/-- The seed-link rows (and the one centre-carrying row `302`). -/
def others : List (Fin 305) :=
  [0, 62, 69, 70, 71, 144, 145, 146, 147, 165, 166, 167, 300, 301, 302, 303, 304]

/-- **Every row is a RET_START row, the AIN row, a repaired walk/C/D row, the claim row or a
seed-link row.** -/
theorem row_class : ∀ i : Fin 305,
    i.val ∈ startT.map Entry.row ∨ i.val = 199 ∨ i ∈ w11 ∨ i ∈ realC ∨ i ∈ realD ∨
      i.val = 72 ∨ i ∈ others := by
  decide +kernel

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
  decide +kernel

/-- The RET label code of a C′/D′ port. -/
def cdCode : CDprimeStructural.Port → Label
  | .konn => ⟨288, by decide⟩
  | .cEdge i => ⟨cIdx.getD i.val 0 % 290, Nat.mod_lt _ (by decide)⟩
  | .dEntry => ⟨285, by decide⟩
  | .dCont => ⟨284, by decide⟩
  | .dStop => ⟨287, by decide⟩
  | .contEdge i => ⟨dcontIdx.getD i.val 0 % 290, Nat.mod_lt _ (by decide)⟩
  | .dGate => ⟨286, by decide⟩

theorem stripped_cdCode : ∀ p : CDprimeStructural.Port,
    stripped (cdCode p) = "c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]" := by
  decide +kernel

/-- **The only repaired walk row carrying a C′/D′ port is the KONN row `299`.** -/
theorem w11_no_cd : ∀ i ∈ w11, i.val ≠ 299 →
    ∀ (e : Direction 3) (p : CDprimeStructural.Port), inventoryTileAt i.val e ≠ some (cdCode p) := by
  decide +kernel

/-- Every real C/D row is the row of a C′/D′ role. -/
theorem cd_row_role : ∀ i ∈ realC ++ realD,
    ∃ r : CDprimeStructural.Role, R5CdInstalledRepair.roleRow r = i := by
  decide +kernel

/-! ## 6. Installation of the repaired rows; the six removed keys -/

theorem repair_mem (i : Fin 305) (hi : i ∈ w11 ++ realC ++ realD) (h199 : i.val ≠ 199) :
    GlueLift.liftTile ReturnStructural.repairName (inventoryTileAt i.val) ∈
      ReturnStructural.repair194.stock := by
  rw [ReturnStructural.repair_mem_iff]
  have hmem : ∀ L : List (Fin 305), i ∈ L →
      GlueLift.liftTile ReturnStructural.repairName (inventoryTileAt i.val) ∈
        (Family.ofList (L.filterMap ReturnStructural.repairTile?)).stock := by
    intro L hL
    rw [Family.stock_ofList, List.mem_toFinset, List.mem_filterMap]
    exact ⟨i, hL, R5CdInstalledRepair.repairTile?_some i⟩
  simp only [List.mem_append] at hi
  rcases hi with (hw | hc) | hd
  · refine Or.inl ⟨hmem _ hw, ?_⟩
    unfold ReturnStructural.retAin0?
    rw [R5CdInstalledRepair.repairTile?_some]
    intro h
    have hr := GlueLift.liftTile_injective _ repairName_injective (Option.some.inj h)
    exact h199 (inventoryTileAt_inj i.isLt (by decide) hr)
  · exact Or.inr (Or.inl (hmem _ hc))
  · exact Or.inr (Or.inr (hmem _ hd))

/-- Every framed RACE55 tile of frame `2` is installed. -/
theorem framed_mem_race55 (s : Fin 4) (r : Role) :
    FrozenFrames.tile 2 (stringFamily.gen (s, r)) ∈
      (R5Inventory.r5Inventory.family (.race55 2)).stock := by
  change _ ∈ (if (2 : Fin 4).val = 0 then stringFamily
    else FrozenFrames.family 2 stringFamily).stock
  rw [if_neg (by decide)]
  exact FrozenFrames.mem_stock_image (Family.gen_mem_stock stringFamily (s, r))

theorem framed_mem_r5 (s : Fin 4) (r : Role) :
    FrozenFrames.tile 2 (stringFamily.gen (s, r)) ∈ R5Inventory.r5Inventory.stock :=
  Inventory.mem_stock.mpr ⟨_, framed_mem_race55 s r⟩

/-- The six source fork faces carry no `'@'`. -/
theorem fork_no_at (p : Bool) (d : Direction 3) (y : String)
    (h : Q6InventoryRepair.sideZeroFork (P5ForkReplacementDesign.sourceFork p) d = some y) :
    '@' ∉ y.toList := by
  have key : ∀ (p : Bool) (d : Direction 3),
      ∀ z ∈ (Q6InventoryRepair.sideZeroFork (P5ForkReplacementDesign.sourceFork p) d).toList,
        '@' ∉ z.toList := by
    decide +kernel
  exact key p d y (by rw [h]; simp)

/-- **A tile with a frame-2 label (`… ++ "@F2"`) on some face is not a removed fork key.** -/
theorem not_delete6_of_frame2 (t : PhysicalTile 3 String) (d : Direction 3) (x : String)
    (h : t d = some (x ++ "@F2")) : ¬ P5ForkReplacementDesign.Delete6 t := by
  rw [P5SeamRepair.delete6_iff]
  rintro ⟨j, p, hj, rfl⟩
  rw [P5ForkReplacementDesign.oldFork, FrozenFrames.tile_apply] at h
  obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp h
  have hy' : '@' ∉ y.toList := fork_no_at p _ y hy
  unfold FrozenFrames.label at hxy
  have hl := congrArg String.toList hxy
  rw [String.toList_append, String.toList_append] at hl
  have hsuf : FrozenFrames.suffix j = "" ∨ FrozenFrames.suffix j = "@F1" ∨
      FrozenFrames.suffix j = "@F3" := by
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

end Tile.Section4.Round3.RetRows

#print axioms Tile.Section4.Round3.RetRows.inventoryTileAt_inj
#print axioms Tile.Section4.Round3.RetRows.fS_start
#print axioms Tile.Section4.Round3.RetRows.fS_face
#print axioms Tile.Section4.Round3.RetRows.fS_claim
#print axioms Tile.Section4.Round3.RetRows.retSpellRel
#print axioms Tile.Section4.Round3.RetRows.not_delete6_of_frame2
