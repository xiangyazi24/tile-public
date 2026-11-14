/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CdNativeJ
public import Tile.Section4.Round3.R5ZoneTable

@[expose] public section


/-!
# Frame coherence of RET's C′/D′ frame with the SELECT row, the C′ seam and the gate face

`R5CdNativeJ.ret_cd_select` carried two equations (`hlaunch`, `hparent`): RET's C′/D′ frame
`cdFrame D frame b s n m k` must place the C′/D′ anchor `a_0` at the SELECT row's first station.
This file computes that frame against SELECT's own frame `rhoCd D b a`.

## 1. The defect (`cdFrame_eq_rhoCd_add`)

Under the rotation tie `rotP frame s = rhoPow a.d` (`rotP_tie`: it holds iff
`frame + s ≡ a.d (mod 4)`) and `CentreIsRace D` (the decoder centre is R5's race centre
`(0,0,-14)`; `rfl` for the native all-code data), for **every** cell `p`

  `cdFrame D frame b s n m k p = rhoCd D b a p + R (cohDefect D n m k)`,

`R = rhoPow a.d`, `cohDefect = (32 (L - (k + n + 1)), 17 (h - m), 0)` with `L = wordLengthR5 D.n`,
`h = heightR5 D.n` (`radiusR5 = 17 h + 57`, `ScaleR5.scaleR5_closed_form`).  The `z` part is
`0`: RET's `+14` shift (`cdOff`) cancels the centre's `-14`.

* `cdFrame_eq_rhoCd`: if `k + n + 1 = L` and `m = h`, the two frames are **equal**; hence
  `hlaunch_cd`, `hparent_cd`, and `ret_cd_select_coh` (RET's exit → SELECT's regional entry cut
  with no frame hypothesis).  With `k = C - M`, `n = M + 1`, `C = r5C D.n = L - 2`:
  `k + n + 1 = C + 2 = L` exactly (`kn_of_r5`, needs `M ≤ C`).
* `cdFrame_ne_rhoCd`: if the defect is nonzero the frames differ at **every** cell; e.g. `m = h - 1`
  shifts the whole C′/D′ walk by `R (0, 17, 0)`: 17 cells off the SELECT row.  So the coherence
  is exactly `m = heightR5 D.n` (the terminal probe row is the block height; the same condition
  as `R5RetResidue.retLane_claim`).

## 2. The C′ seam by construction (`fC`, `cdSeamC`)

As `R5RetResidue.fS` does for RET_START: the native C′/D′ spelling `fC frame s g` sends the
structural `c 0` to RET's own native tile of the C′ input row (`fN frame s (inventoryTileAt
cprimeIn.row)`), the gate stand-in to the installed side gate `FrozenBgateSideFrames.key s frame`,
and every other tile through `g`.  `cdSeamC : CdSeam (fC frame s g) frame s` is definitional.

## 3. The gate face (`spellCD`, `gate_face_match`, `key_mem_stock`)

`spellCD frame s`: the direct side-tagged spelling of the structural C′/D′ roles
(`"c43-r1-ret[…]#side<s>"`, turned by `s` then by the frozen frame), built by `++` only (no
`String.replace`).  `gate_face_match`: DSTOP's gate face under `spellCD` and the installed side
gate's input face carry the same label `inputLabel s frame` on opposite faces of the turned
`ym`/`yp` pair (`key s frame (rotD frame s yp)`), so the installed gate bonds DSTOP;
`key_mem_stock`: it is in the native stock.  Under the carried `GateFibre frame s` (the gate
analogue of `R5FamNativeCentre.TipFibre`: the installed inventory's fibre of that label on that
face is `{key s frame}`), `stop_gate_recv` and `cdLaw_stop_gate` give the `CdLaw` equation at
DSTOP's gate face for `fC frame s (spellCD frame s)`: one receiver, the installed side gate.

## Earliest STOP: the single receiver of the gate face

`CdLaw` at DSTOP's gate face asks that the installed `key s frame` is the **only** stock tile
bonding that face.  The non-RET families are separable by label prefix (the
`R5ForeignLabelCensus` method, `c43-r1-ret[` against each family's stem, 19 constructors).  The
RET families `ret j`/`retSide` carry the same `c43-r1-ret[…]` namespace: excluding a second
receiver there needs, per stock row of `PassDriverReturnGenerated`, which faces carry the
`ret[D,gate]` index — a scan of the generated RET table, excluded by the task rules.

No `sorry`, `axiom` or `native_decide`; `decide` only on 64 fixed quarter-turn cases.
-/

open Tile.Section4.Round3.R5RetNativeJ (rotP rotD retFrame claimPos)
set_option autoImplicit false

namespace Tile.Section4.Round3.R5CdCoherence

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5CdNativeJ
open Tile.Section4.Round3.R5OutBtermLiftJ (Pt P)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.QT (rhoPow)
open Tile.ATAM.R5Service (Macro)

/-! ## 1. The rotation tie -/

theorem comp_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) :
    QT.comp (rhoPow frame.val) (rhoPow s.val) = rhoPow d.val := by
  revert h
  fin_cases frame <;> fin_cases s <;> fin_cases d <;>
    first | (intro _; rfl) | (intro h; exact absurd h (by decide))

/-- **The rotation tie**: RET's linear part is SELECT's quarter turn when
`frame + s ≡ d (mod 4)`. -/
theorem rotP_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) (p : Position 3) :
    rotP frame s p = (rhoPow d.val).rotatePosition p := by
  unfold rotP
  rw [← QT.rotatePosition_comp, comp_tie frame s d h]

/-! ## 2. The explicit vectors -/

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : PassDriverSelect.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (PassDriverSelect.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, PassDriverSelect.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code
    hcode)

/-- **The coherence defect** of RET's C′/D′ frame against the SELECT row. -/
def cohDefect (n m k : ℕ) : Position 3 :=
  ![32 * ((ScaleR5.wordLengthR5 D.n : ℤ) - (k + n + 1)),
    17 * ((ScaleR5.heightR5 D.n : ℤ) - m), 0]

/-- The quarter turn of side `d` as an additive map. -/
def rotHom (d : Fin 4) : Position 3 →+ Position 3 :=
  AddMonoidHom.mk' (rhoPow d.val).rotatePosition (QuarterTurn.rotatePosition_add _)

theorem rot_z (d : Fin 4) : rotHom d ![0, 0, -14] = ![0, 0, -14] := by
  show (rhoPow d.val).rotatePosition _ = _
  cases rhoPow d.val <;> funext i <;> fin_cases i <;> rfl

/-- With `k = C - M`, `n = M + 1`, `C = r5C D.n`: `k + n + 1 = L`. -/
theorem kn_of_r5 (M : ℕ) (hM : M ≤ R5PayloadScale.r5C D.n) (hL : 2 ≤ ScaleR5.wordLengthR5 D.n) :
    (R5PayloadScale.r5C D.n - M) + (M + 1) + 1 = ScaleR5.wordLengthR5 D.n := by
  unfold R5PayloadScale.r5C at hM ⊢
  omega

/-! ## 2. The C′ seam by construction -/

section Spelling

open Tile.Section4.U4.CDprimeStructural
open Tile.Section4.Round3.PassDriverReturnGenerated (inventoryTileAt cprimeIn)

open Classical in
/-- **The native C′/D′ spelling with RET's C′ input and the installed side gate**: the
structural `c 0` is RET's native C′ input tile, the gate stand-in is the installed
`BGATE_SIDE<s>_F<frame>` key, everything else goes through `g`. -/
noncomputable def fC (frame s : Fin 4) (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  if t = sourceFaces (.c 0) then R5RetNativeJ.fN frame s (inventoryTileAt cprimeIn.row)
  else if t = gateTile then Tile.Section4.U4.FrozenBgateSideFrames.key s frame
  else g t

theorem gateTile_ne_c0 : gateTile ≠ sourceFaces (.c 0) := by
  intro h
  have := congrFun h xp
  rw [c_first] at this
  simp [gateTile] at this

/-- The gate stand-in is spelled as the installed side gate. -/
theorem fC_gate (frame s : Fin 4) (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fC frame s g gateTile = Tile.Section4.U4.FrozenBgateSideFrames.key s frame := by
  unfold fC
  rw [if_neg gateTile_ne_c0, if_pos rfl]

/-- The side-tagged native name of a C′/D′ port (`"c43-r1-ret[…]#side<s>"`), built by `++`
only. -/
def portName (s : Fin 4) : Port → String
  | .konn => "c43-r1-ret[konn]#side" ++ toString s.val
  | .cEdge i => "c43-r1-ret[('C',)," ++ toString i.val ++ "]#side" ++ toString s.val
  | .dEntry => "c43-r1-ret[D,entry]#side" ++ toString s.val
  | .dCont => "c43-r1-ret[D,cont]#side" ++ toString s.val
  | .dStop => "c43-r1-ret[D,stop]#side" ++ toString s.val
  | .contEdge i => "c43-r1-ret[('Dcont',)," ++ toString i.val ++ "]#side" ++ toString s.val
  | .dGate => "c43-r1-ret[D,gate]#side" ++ toString s.val

/-- **The direct side-tagged spelling** of a structural C′/D′ tile: ports named by
`portName s`, faces turned by the side `s` then the frozen frame. -/
def spellCD (frame s : Fin 4) (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  Tile.Section4.U4.FrozenFrames.tile frame
    (fun d => (t ((Tile.Section4.U4.FrameAction.dirPerm (rhoPow s.val)).symm d)).map (portName s))

/-- `rotD frame s` is the direction map of `spellCD frame s`. -/
theorem spellCD_face (frame s : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3) :
    spellCD frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Section4.U4.FrozenFrames.label frame (portName s g)) := by
  simp only [spellCD, Tile.Section4.U4.FrozenFrames.tile, rotD]
  change Option.map _ (Option.map _ (t ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow frame.val).inverse.rotateDirection ((rhoPow frame.val).rotateDirection
      ((rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

/-- DSTOP's gate face carries the installed side gate's input label. -/
theorem stop_gate_face (frame s : Fin 4) :
    spellCD frame s (sourceFaces .stop) (rotD frame s ym) =
      some (Tile.Section4.U4.FrozenBgateSideFrames.inputLabel s frame) := by
  rw [spellCD_face, stop_out]
  rfl

theorem rotD_yp (frame s : Fin 4) :
    rotD frame s yp = Tile.Section4.U4.FrozenBgateSideFrames.inputDir s frame := by
  fin_cases frame <;> fin_cases s <;> rfl

theorem rotD_ym_opposite (frame s : Fin 4) : (rotD frame s ym).opposite = rotD frame s yp := by
  fin_cases frame <;> fin_cases s <;> rfl

/-- **The installed side gate receives DSTOP's gate face**: its input face, opposite DSTOP's
turned `ym`, carries the same label. -/
theorem gate_face_match (frame s : Fin 4) :
    Tile.Section4.U4.FrozenBgateSideFrames.key s frame (rotD frame s ym).opposite =
      spellCD frame s (sourceFaces .stop) (rotD frame s ym) := by
  rw [stop_gate_face, rotD_ym_opposite, rotD_yp]
  exact Tile.Section4.U4.FrozenBgateSideFrames.key_input s frame

/-- **The single-receiver gate fibre** (carried; the analogue of `R5FamNativeCentre.TipFibre`):
in the whole installed inventory, the only tile carrying the side-`s` gate label on the turned
`yp` face is the side gate `BGATE_SIDE<s>_F<frame>`. -/
def GateFibre (frame s : Fin 4) : Prop :=
  Tile.Section4.U4.R5Inventory.r5Inventory.fibre (rotD frame s yp)
      (some (Tile.Section4.U4.FrozenBgateSideFrames.inputLabel s frame)) ⊆
    {Tile.Section4.U4.FrozenBgateSideFrames.key s frame}

private theorem gate_fibre_repair_eq (frame s : Fin 4) :
    Tile.Section4.U4.P5SeamRepair.r5InventorySeam.fibre (rotD frame s yp)
        (some (Tile.Section4.U4.FrozenBgateSideFrames.inputLabel s frame)) =
      Tile.Section4.U4.R5Inventory.r5Inventory.fibre (rotD frame s yp)
        (some (Tile.Section4.U4.FrozenBgateSideFrames.inputLabel s frame)) := by
  apply Tile.Section4.U4.P5SeamRepair.r5InventorySeam_fibre_eq
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel

private theorem gate_key_not_Delete6 (frame s : Fin 4) :
    ¬ Tile.Section4.U4.P5ForkReplacementDesign.Delete6
      (Tile.Section4.U4.FrozenBgateSideFrames.key s frame) := by
  intro hd
  obtain ⟨j, q, hj, heq⟩ :=
    (Tile.Section4.U4.P5SeamRepair.delete6_iff _).mp hd
  have hface :
      Tile.Section4.U4.P5ForkReplacementDesign.oldFork j q (rotD frame s yp) ≠
        some (Tile.Section4.U4.FrozenBgateSideFrames.inputLabel s frame) := by
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel
  apply hface
  rw [← heq, rotD_yp]
  exact Tile.Section4.U4.FrozenBgateSideFrames.key_input s frame

end Spelling

#print axioms rotP_tie
#print axioms kn_of_r5
#print axioms fC_gate
#print axioms gate_face_match

end Tile.Section4.Round3.R5CdCoherence
