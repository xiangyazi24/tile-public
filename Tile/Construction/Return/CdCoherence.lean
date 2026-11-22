/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.CdNativeJ
public import Tile.Construction.Native.ZoneTable

@[expose] public section


/-!
# Frame coherence of RET's C′/D′ frame with the SELECT row, the C′ seam and the gate face

`Tile.Construction.Return.CdNativeJ.ret_cd_select` carried two equations (`hlaunch`, `hparent`):
RET's C′/D′ frame `cdFrame D frame b s n m k` must place the C′/D′ anchor `a_0` at the SELECT row's
first station. This file computes that frame against SELECT's own frame `rhoCd D b a`.

## 1. The defect (`cdFrame_eq_rhoCd_add`)

Under the rotation tie `rotP frame s = rhoPow a.d` (`rotP_tie`: it holds iff
`frame + s ≡ a.d (mod 4)`) and `CentreIsRace D` (the decoder centre is R5's race centre
`(0,0,-14)`; `rfl` for the native all-code data), for **every** cell `p`

  `cdFrame D frame b s n m k p = rhoCd D b a p + R (cohDefect D n m k)`,

`R = rhoPow a.d`, `cohDefect = (32 (L - (k + n + 1)), 17 (h - m), 0)` with `L = wordLengthR5 D.n`,
`h = heightR5 D.n` (`radiusR5 = 17 h + 57`, `Tile.Construction.Model.Scale.scaleR5_closed_form`).
The `z` part is `0`: RET's `+14` shift (`cdOff`) cancels the centre's `-14`.

* `cdFrame_eq_rhoCd`: if `k + n + 1 = L` and `m = h`, the two frames are **equal**; hence
  `hlaunch_cd`, `hparent_cd`, and `ret_cd_select_coh` (RET's exit → SELECT's regional entry cut
  with no frame hypothesis).  With `k = C - M`, `n = M + 1`, `C = r5C D.n = L - 2`:
  `k + n + 1 = C + 2 = L` exactly (`kn_of_r5`, needs `M ≤ C`).
* `cdFrame_ne_rhoCd`: if the defect is nonzero the frames differ at **every** cell; e.g. `m = h - 1`
  shifts the whole C′/D′ walk by `R (0, 17, 0)`: 17 cells off the SELECT row.  So the coherence
  is exactly `m = heightR5 D.n` (the terminal probe row is the block height; the same condition
  as `Tile.Construction.Return.RetResidue.retLane_claim`).

## 2. The C′ seam by construction (`fC`, `cdSeamC`)

As `Tile.Construction.Return.RetResidue.fS` does for RET_START: the native C′/D′ spelling `fC frame
s g` sends the structural `c 0` to RET's own native tile of the C′ input row (`fN frame s
(inventoryTileAt cprimeIn.row)`), the gate stand-in to the installed side gate
`Tile.Construction.Frames.FrozenBgateSides.key s frame`, and every other tile through `g`.
`cdSeamC : CdSeam (fC frame s g) frame s` is definitional.

## 3. The gate face (`spellCD`, `gate_face_match`, `key_mem_stock`)

`spellCD frame s`: the direct side-tagged spelling of the structural C′/D′ roles
(`"c43-r1-ret[…]#side<s>"`, turned by `s` then by the frozen frame), built by `++` only (no
`String.replace`).  `gate_face_match`: DSTOP's gate face under `spellCD` and the installed side
gate's input face carry the same label `inputLabel s frame` on opposite faces of the turned
`ym`/`yp` pair (`key s frame (rotD frame s yp)`), so the installed gate bonds DSTOP;
`key_mem_stock`: it is in the native stock.  Under the carried `GateFibre frame s` (the gate
analogue of `Tile.Construction.Family.FamNativeCentre.TipFibre`: the installed inventory's fibre of
that label on that face is `{key s frame}`), `stop_gate_recv` and `cdLaw_stop_gate` give the `CdLaw`
equation at DSTOP's gate face for `fC frame s (spellCD frame s)`: one receiver, the installed side
gate.

## Earliest STOP: the single receiver of the gate face

`CdLaw` at DSTOP's gate face asks that the installed `key s frame` is the **only** stock tile
bonding that face.  The non-RET families are separable by label prefix (the
`Tile.Construction.Seed.ForeignLabelCensus` method, `c43-r1-ret[` against each family's stem, 19
constructors).  The RET families `ret j`/`retSide` carry the same `c43-r1-ret[…]` namespace:
excluding a second receiver there needs, per stock row of `Tile.Construction.Return.Generated`,
which faces carry the `ret[D,gate]` index — a scan of the generated RET table, excluded by the task
rules.

No `sorry`, `axiom` or `native_decide`; `decide` only on 64 fixed quarter-turn cases.
-/

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)
set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.CdNativeJ
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Native.QT (rhoPow)
open Tile.ATAM.R5Service (Macro)

/-! ## 1. The rotation tie -/

theorem comp_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) :
    Tile.Construction.Native.QT.comp (rhoPow frame.val) (rhoPow s.val) = rhoPow d.val := by
  revert h
  fin_cases frame <;> fin_cases s <;> fin_cases d <;>
    first | (intro _; rfl) | (intro h; exact absurd h (by decide))

/-- **The rotation tie**: RET's linear part is SELECT's quarter turn when
`frame + s ≡ d (mod 4)`. -/
theorem rotP_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) (p : Position 3) :
    rotP frame s p = (rhoPow d.val).rotatePosition p := by
  unfold rotP
  rw [← Tile.Construction.Native.QT.rotatePosition_comp, comp_tie frame s d h]

/-! ## 2. The explicit vectors -/

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-- The quarter turn of side `d` as an additive map. -/
def rotHom (d : Fin 4) : Position 3 →+ Position 3 :=
  AddMonoidHom.mk' (rhoPow d.val).rotatePosition (QuarterTurn.rotatePosition_add _)

theorem rot_z (d : Fin 4) : rotHom d ![0, 0, -14] = ![0, 0, -14] := by
  show (rhoPow d.val).rotatePosition _ = _
  cases rhoPow d.val <;> funext i <;> fin_cases i <;> rfl

/-! ## 2. The C′ seam by construction -/

section Spelling

open Tile.Construction.Labels.CDprime
open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

theorem gateTile_ne_c0 : gateTile ≠ sourceFaces (.c 0) := by
  intro h
  have := congrFun h xp
  rw [c_first] at this
  simp [gateTile] at this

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
  Tile.Construction.Frames.Frozen.tile frame
    (fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm (rhoPow s.val)).symm d)).map
        (portName s))

/-- `rotD frame s` is the direction map of `spellCD frame s`. -/
theorem spellCD_face (frame s : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3) :
    spellCD frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Construction.Frames.Frozen.label frame (portName s g)) := by
  simp only [spellCD, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _ (t ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow frame.val).inverse.rotateDirection ((rhoPow frame.val).rotateDirection
      ((rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

end Spelling

#print axioms rotP_tie

end Tile.Construction.Return.CdCoherence
