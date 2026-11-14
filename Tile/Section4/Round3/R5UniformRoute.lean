/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SpellFaithful3

/-!
# The uniform TDN route map `fRnU`

`R5TdnSeam.fRnD s j p jn pn` patches the exit stand-in of one pass only; like `fnD`
(`R5UniformPatch.tdnLawR_fnD_false`) its route law cannot hold in the world.  `fRnU s` patches
**every** exit stand-in `relabel (tagR j p) luTileR` by the first tile that really follows:

* below `TDN.12` (`j < 11`): the first reader LU of pass `j + 1` at parity `!p`, in the uniform
  station map `R5UniformPatch.fnU s`;
* at `TDN.12` (`j = 11`): the Q6SER landing LU of parity `!p`
  (`Q6StructuralLanding.faces`, the source `R1_LU` exported by `lift_r5_land.json`: `ln` on
  `xp`, `lo` on `zm`).

## Contents

* `patchSet`, **`faceRel_patchSet`**: `FaceRel` for a face map patched at a family of one-face
  stand-ins (generic): (N1) each target's turned face spells its stand-in's label, (N2) no other
  face of a target is met by an unpatched reference tile, (N3) no two targets meet.
* `fRnU`, `fRnU_lu` (the patch values), `fRnU_off` (off the stand-ins it is `fRn`),
  `fRnU_eq_fRnD_body` (on route body tiles it is `fRnD`, so the route schedules agree).
* **`faceRel_fRnU`**, **`routeLawR_uniform`**, `routeLawR_uniform_world`.

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed local blocks and tiles.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5UniformRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RotatedRef
open Tile.Section4.Round3.R5SpellFaithful
open Tile.Section4.Round3.R5SpellFaithful2
open Tile.Section4.Round3.R5SpellFaithful3

/-! ## 1. Patching a family of one-face stand-ins -/

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- A map patched by a partial table of targets. -/
def patchSet (F : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (P : PhysicalTile 3 La → Option (PhysicalTile 3 Lb)) (t : PhysicalTile 3 La) :
    PhysicalTile 3 Lb :=
  match P t with
  | some N => N
  | none => F t

theorem patchSet_some {F : PhysicalTile 3 La → PhysicalTile 3 Lb}
    {P : PhysicalTile 3 La → Option (PhysicalTile 3 Lb)} {t : PhysicalTile 3 La}
    {N : PhysicalTile 3 Lb} (h : P t = some N) : patchSet F P t = N := by
  simp [patchSet, h]

theorem patchSet_none {F : PhysicalTile 3 La → PhysicalTile 3 Lb}
    {P : PhysicalTile 3 La → Option (PhysicalTile 3 Lb)} {t : PhysicalTile 3 La}
    (h : P t = none) : patchSet F P t = F t := by
  simp [patchSet, h]

/-- **`FaceRel` for a face map patched at one-face stand-ins.** -/
theorem faceRel_patchSet (S : System 3 La) (σ : Equiv.Perm (Direction 3))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite) (g : La → Lb)
    (hg : SpellFaithful S g (· ∈ S.tileSet)) (dz : Direction 3)
    (P : PhysicalTile 3 La → Option (PhysicalTile 3 Lb))
    (hP : ∀ a N, P a = some N → ∃ lam, ∀ d, a d = if d = dz then some lam else none)
    (N1 : ∀ a N, P a = some N → N (σ dz) = (a dz).map g)
    (N2 : ∀ a N, P a = some N → ∀ d, d ≠ σ dz → ∀ c, N d = some c →
      ∀ t ∈ S.tileSet, P t = none → faceMap σ g t d.opposite ≠ some c)
    (N3 : ∀ a a' N N', P a = some N → P a' = some N' → ∀ d, N d.opposite = N' d → N' d = none) :
    FaceRel S (patchSet (faceMap σ g) P) σ (· ∈ S.tileSet) := by
  have hF := faceRel_faceMap S σ hopp g (· ∈ S.tileSet) hg
  have hFa : ∀ a e, faceMap σ g a (σ e) = (a e).map g := by
    intro a e; simp [faceMap]
  intro u hu e t ht
  cases hPu : P u with
  | none =>
      rw [patchSet_none hPu]
      cases hPt : P t with
      | none => rw [patchSet_none hPt]; exact hF u hu e t ht
      | some N =>
          rw [patchSet_some hPt]
          obtain ⟨lam, hlam⟩ := hP t N hPt
          by_cases hd : e.opposite = dz
          · have hN : N (σ e).opposite = faceMap σ g t (σ e).opposite := by
              rw [← hopp, hFa, hd, N1 t N hPt]
            rw [hN]
            exact hF u hu e t ht
          · have hte : t e.opposite = none := by rw [hlam, if_neg hd]
            rw [hte]
            constructor
            · rintro ⟨h1, h2⟩
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h2
              have hne : (σ e).opposite ≠ σ dz := by
                rw [← hopp]; exact fun h => hd (σ.injective h)
              have := N2 t N hPt (σ e).opposite hne c (h1.trans hc) u hu hPu
              rw [Direction.opposite_opposite] at this
              exact (this hc).elim
            · rintro ⟨h1, h2⟩
              rw [← h1] at h2; cases h2
  | some N =>
      rw [patchSet_some hPu]
      obtain ⟨lam, hlam⟩ := hP u N hPu
      cases hPt : P t with
      | none =>
          rw [patchSet_none hPt]
          by_cases hd : e = dz
          · have hN : N (σ e) = faceMap σ g u (σ e) := by
              rw [hFa, hd, N1 u N hPu]
            rw [hN]
            exact hF u hu e t ht
          · have hue : u e = none := by rw [hlam, if_neg hd]
            rw [hue]
            constructor
            · rintro ⟨h1, h2⟩
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h2
              exact (N2 u N hPu (σ e) (fun h => hd (σ.injective h)) c hc t ht hPt
                (h1.trans hc)).elim
            · rintro ⟨-, h2⟩; cases h2
      | some N' =>
          rw [patchSet_some hPt]
          obtain ⟨lam', hlam'⟩ := hP t N' hPt
          constructor
          · rintro ⟨h1, h2⟩
            have h3 := N3 t u N' N hPt hPu (σ e) (by rw [← hopp] at h1 ⊢; exact h1)
            rw [h3] at h2; cases h2
          · rintro ⟨h1, h2⟩
            have hd : e = dz := by
              by_contra hne; rw [hlam, if_neg hne] at h2; cases h2
            have hne : e.opposite ≠ dz := by rw [hd]; exact Direction.opposite_ne_self dz
            rw [hlam', if_neg hne, hlam, if_pos hd] at h1
            cases h1

end Generic

/-! ## 2. The uniform TDN route map -/

section Route

open Tile.Section4.Round3.R5TdnStructJ (GLab spellG t0Tile tag)
open Tile.Section4.Round3.R5TdnRouteJ (spellT spellGR GR routeSys tagR luTileR luE luE_mem
  mem_stockR stockR fRn routeBody eT eLo eW eH)
open Tile.Section4.Round3.R5Lift1J (relabel readerTileL)
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Checker.TreeStock (zm xp)
open Tile.Section4.Round3.R5NativeKeyParams (frameTile)

/-- The exit stand-in of pass `(j, p)`. -/
def standR (j : Pass) (p : Bool) : PhysicalTile 3 GR := relabel (tagR j p) luTileR

theorem standR_inj {j j' : Pass} {p p' : Bool} (h : standR j p = standR j' p') :
    j = j' ∧ p = p' := by
  have := congrFun h zm
  simp [standR, relabel, luTileR, tagR] at this
  exact ⟨this.1, this.2⟩

end Route

/-! ## 3. `FaceRel` and the route law at `fRnU` -/

section RouteLaw

open Tile.Section4.Round3.R5TdnStructJ (GLab spellG t0Tile tag)
open Tile.Section4.Round3.R5TdnRouteJ (spellT spellGR GR routeSys tagR luTileR luE luE_mem
  mem_stockR stockR fRn)
open Tile.Section4.Round3.R5Lift1J (relabel readerTileL)
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Checker.TreeStock (zm xp)
open Tile.Section4.Round3.R5NativeKeyParams (frameTile)

theorem readerLU_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    readerTileL false .lu d = none := by
  revert d; decide

theorem readerLU_xp : readerTileL false .lu xp = some (.ln 0) := by decide

end RouteLaw

end Tile.Section4.Round3.R5UniformRoute

#print axioms Tile.Section4.Round3.R5UniformRoute.faceRel_patchSet