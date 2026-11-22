/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.SeedRaw
import Tile.Construction.Native.ExecutableDecoder

/-!
# The native R5Star seed list is primitive recursive

`Tile.Construction.Native.SeedRaw.nativeSeedRaw code` is built from the code by list maps over
ranges, integer arithmetic (`IntPrimrec`), finite-domain data (template entries,
masks, side indices: `Primrec.dom_finite`) and an index lookup in a fixed list.
`nativeSeedRaw_primrec` composes these facts.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.SeedPrimrec

open Tile.Geometry Tile.Simulation
open Tile.Simulation.IntPrimrec
open Tile.Construction.Seed.Columns (Entry colTemplate)
open Tile.Construction.Seed.MacroSeedCensus (laneX laneY)
open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)
open Tile.Construction.Seed.MacroSeedValid
open Tile.Construction.Native.SeedRaw
open Tile.Construction.Seed.WordsPrimrec

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

/-! ## 1. Entries as data -/

def entryEquiv : Entry ≃ ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool × ℕ × Bool where
  toFun e := (e.x, e.y, e.z, e.c0, e.c1, e.c2, e.c3, e.c4, e.c5, e.route, e.pd, e.prev)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Entry := Primcodable.ofEquiv _ entryEquiv

theorem entryEquiv_primrec : Primrec entryEquiv := Primrec.of_equiv

theorem entry_x_primrec : Primrec Entry.x :=
  (Primrec.fst.comp entryEquiv_primrec).of_eq fun _ => rfl

theorem entry_y_primrec : Primrec Entry.y :=
  (Primrec.fst.comp (Primrec.snd.comp entryEquiv_primrec)).of_eq fun _ => rfl

theorem entry_z_primrec : Primrec Entry.z :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp entryEquiv_primrec))).of_eq fun _ => rfl

/-! ## 2. The keyed manifest -/

theorem centreK_primrec : Primrec centreK := Primrec.dom_finite _

theorem laneY_primrec : Primrec laneY :=
  (sub_primrec.comp (sub_primrec.comp
    (natCast_primrec.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec)
    (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.radiusR5_primrec))
    (Primrec.const 55)).of_eq fun _ => rfl

theorem laneX_primrec : Primrec laneX :=
  (neg_primrec.comp (add_primrec.comp
    (mul_primrec.comp (Primrec.const 32)
      (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.wordLengthR5_primrec))
    (Primrec.const 58))).of_eq fun _ => rfl

attribute [local irreducible] laneY laneX northT westT Tile.Construction.Model.Scale.scaleR5
    Tile.Construction.Model.Scale.wordLengthR5
  Tile.Construction.Model.Scale.radiusR5 Tile.Construction.Model.Scale.heightR5

theorem northT_primrec : Primrec (fun p : ℕ × ℕ => northT p.1 p.2) := by
  have hc : Primrec (fun p : ℕ × ℕ => decide ((p.2 : ℤ) + 1 = laneY p.1)) :=
    Primrec.eq.decide.comp (add_primrec.comp (natCast_primrec.comp Primrec.snd) (Primrec.const 1))
      (laneY_primrec.comp Primrec.fst)
  refine (Primrec.cond hc (Primrec.const turnE) (Primrec.const northE)).of_eq fun p => ?_
  unfold northT
  by_cases h : (p.2 : ℤ) + 1 = laneY p.1 <;> simp [h]

theorem westT_primrec : Primrec (fun p : ℕ × ℕ => westT p.1 p.2) := by
  have hc : Primrec (fun p : ℕ × ℕ => decide ((p.2 : ℤ) + 1 = -laneX p.1)) :=
    Primrec.eq.decide.comp (add_primrec.comp (natCast_primrec.comp Primrec.snd) (Primrec.const 1))
      (neg_primrec.comp (laneX_primrec.comp Primrec.fst))
  refine (Primrec.cond hc (Primrec.const cornerE) (Primrec.const westE)).of_eq fun p => ?_
  unfold westT
  by_cases h : (p.2 : ℤ) + 1 = -laneX p.1 <;> simp [h]

theorem laneK_primrec : Primrec laneK := by
  have hj : Primrec (fun p : ℕ × ℕ => (p.2 : ℤ)) := natCast_primrec.comp Primrec.snd
  have hY : Primrec (fun p : ℕ × ℕ => laneY p.1) := laneY_primrec.comp Primrec.fst
  have hX : Primrec (fun p : ℕ × ℕ => laneX p.1) := laneX_primrec.comp Primrec.fst
  have hnorth : Primrec (fun p : ℕ × ℕ =>
      (((0 : ℤ), (p.2 : ℤ) + 1, (-32 : ℤ)), northT p.1 p.2)) :=
    Primrec.pair (Primrec.pair (Primrec.const 0)
      (Primrec.pair (add_primrec.comp hj (Primrec.const 1)) (Primrec.const (-32)))) northT_primrec
  have hwest : Primrec (fun p : ℕ × ℕ =>
      ((-((p.2 : ℤ) + 1), laneY p.1, (-32 : ℤ)), westT p.1 p.2)) :=
    Primrec.pair (Primrec.pair (neg_primrec.comp (add_primrec.comp hj (Primrec.const 1)))
      (Primrec.pair hY (Primrec.const (-32)))) westT_primrec
  have hriser : Primrec (fun p : ℕ × ℕ => ((laneX p.1, laneY p.1, -31 + (p.2 : ℤ)), riserE)) :=
    Primrec.pair (Primrec.pair hX (Primrec.pair hY (add_primrec.comp (Primrec.const (-31)) hj)))
      (Primrec.const riserE)
  have hr1 : Primrec (fun n : ℕ => List.range (laneY n).toNat) :=
    Primrec.list_range.comp (toNat_primrec.comp laneY_primrec)
  have hr2 : Primrec (fun n : ℕ => List.range (-laneX n).toNat) :=
    Primrec.list_range.comp (toNat_primrec.comp (neg_primrec.comp laneX_primrec))
  have hr3 : Primrec (fun _ : ℕ => List.range 38) := Primrec.const _
  have h1 := Primrec.list_map hr1 hnorth.to₂
  have h2 := Primrec.list_map hr2 hwest.to₂
  have h3 := Primrec.list_map hr3 hriser.to₂
  have hall := Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3
  exact hall.of_eq fun n => by unfold laneK; rfl

theorem resOriginT_primrec : Primrec resOriginT := by
  unfold resOriginT
  refine Primrec.pair (neg_primrec.comp (add_primrec.comp
    (mul_primrec.comp (Primrec.const 32)
      (natCast_primrec.comp Tile.Construction.Native.ExecutableDecoder.wordLengthR5_primrec))
          (Primrec.const 17)))
    (Primrec.pair ?_ (Primrec.const 0))
  exact add_primrec.comp
    ((natCast_primrec.comp
        (Primrec.nat_div.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec
      (Primrec.const 2))).of_eq fun _ => rfl) (Primrec.const 97)

theorem branchTemplates_primrec :
    Primrec (fun t : Bool × Bool × Bool => branchTemplates t.1 t.2.1 t.2.2) :=
  Primrec.dom_finite _

theorem colTemplate_primrec :
    Primrec (fun p : List Bool × ℕ => colTemplate branchTemplates p.1 p.2) := by
  unfold colTemplate
  exact branchTemplates_primrec.comp (Primrec.pair
    ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)
    (Primrec.pair (Primrec.beq.comp Primrec.snd (Primrec.const 0))
      (Primrec.beq.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
        (Primrec.list_length.comp Primrec.fst))))

theorem resK_primrec : Primrec₂ resK := by
  have hO : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry => resOriginT y.1.1.1) :=
    resOriginT_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry => ((y.1.2 : ℕ) : ℤ)) :=
    natCast_primrec.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).1 + (32 * (y.1.2 : ℤ) + y.2.x)) :=
    add_primrec.comp (Primrec.fst.comp hO)
      (add_primrec.comp (mul_primrec.comp (Primrec.const 32) hi)
        (entry_x_primrec.comp Primrec.snd))
  have hy : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).2.1 + y.2.y) :=
    add_primrec.comp (Primrec.fst.comp (Primrec.snd.comp hO)) (entry_y_primrec.comp Primrec.snd)
  have hz : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (resOriginT y.1.1.1).2.2 + y.2.z) :=
    add_primrec.comp (Primrec.snd.comp (Primrec.snd.comp hO)) (entry_z_primrec.comp Primrec.snd)
  have hcell : Primrec (fun y : ((ℕ × List Bool) × ℕ) × Entry =>
      (((resOriginT y.1.1.1).1 + (32 * (y.1.2 : ℤ) + y.2.x), (resOriginT y.1.1.1).2.1 + y.2.y,
        (resOriginT y.1.1.1).2.2 + y.2.z), y.2)) :=
    Primrec.pair (Primrec.pair hx (Primrec.pair hy hz)) Primrec.snd
  have hcolT : Primrec (fun x : (ℕ × List Bool) × ℕ => colTemplate branchTemplates x.1.2 x.2) :=
    colTemplate_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hcol := Primrec.list_map hcolT hcell.to₂
  have hr : Primrec (fun p : ℕ × List Bool => List.range p.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  have hall := Primrec.list_flatMap hr hcol.to₂
  exact (hall.of_eq fun p => by unfold resK; rfl :
    Primrec fun p : ℕ × List Bool => resK p.1 p.2)

theorem pieceK_primrec : Primrec₂ pieceK :=
  (Primrec.list_append.comp (laneK_primrec.comp Primrec.fst) resK_primrec).to₂

theorem keyedRel_primrec :
    Primrec (fun x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool) =>
      keyedRel x.1 x.2.1 x.2.2) := by
  have hcentre : Primrec (fun x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool) =>
      (centreK x.2.1).map (fun c => (c.1, (0 : Fin 4), c.2))) :=
    Primrec.list_map (centreK_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.const 0) (Primrec.snd.comp Primrec.snd))).to₂
  -- y = (x, k)
  have hmask : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      y.1.2.1 y.2) := Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hword : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      y.1.2.2 y.2) := Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hpiece : Primrec (fun y : (ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) × Fin 4 =>
      (pieceK y.1.1 (y.1.2.2 y.2)).map (fun c => (c.1, y.2, c.2))) :=
    Primrec.list_map (pieceK_primrec.comp (Primrec.fst.comp Primrec.fst) hword)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  have hside : Primrec₂ (fun (x : ℕ × (Fin 4 → Bool) × (Fin 4 → List Bool)) (k : Fin 4) =>
      if x.2.1 k then (pieceK x.1 (x.2.2 k)).map (fun c => (c.1, k, c.2)) else []) :=
    (Primrec.ite (Primrec.eq.comp hmask (Primrec.const true)) hpiece
      (Primrec.const [])).to₂
  unfold keyedRel
  exact Primrec.list_append.comp hcentre
    (Primrec.list_flatMap (Primrec.const (List.finRange 4)) hside)

/-! ## 3. Placements -/

theorem rhoT_primrec : Primrec₂ rhoT := by
  have h : ∀ k : Fin 4, Primrec (rhoT k) := by
    intro k
    have h1 : Primrec (fun t : ℤ × ℤ × ℤ => t.1) := Primrec.fst
    have h2 : Primrec (fun t : ℤ × ℤ × ℤ => t.2.1) := Primrec.fst.comp Primrec.snd
    have h3 : Primrec (fun t : ℤ × ℤ × ℤ => t.2.2) := Primrec.snd.comp Primrec.snd
    fin_cases k
    · exact (Primrec.pair h1 (Primrec.pair h2 h3)).of_eq fun _ => rfl
    · exact (Primrec.pair (neg_primrec.comp h2) (Primrec.pair h1 h3)).of_eq fun _ => rfl
    · exact (Primrec.pair (neg_primrec.comp h1)
        (Primrec.pair (neg_primrec.comp h2) h3)).of_eq fun _ => rfl
    · exact (Primrec.pair h2 (Primrec.pair (neg_primrec.comp h1) h3)).of_eq fun _ => rfl
  exact Primrec.fin_curry₁.2 h

theorem placeT_primrec :
    Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => placeT x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hc : Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      (Tile.Construction.Model.Scale.scaleR5 x.1.1 : ℤ)) :=
    natCast_primrec.comp (Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      (Primrec.fst.comp Primrec.fst))
  have hh : Primrec (fun x : (ℕ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      Tile.Construction.Model.Repr.halfScale x.1.1) :=
    (natCast_primrec.comp
        (Primrec.nat_div.comp (Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      (Primrec.fst.comp Primrec.fst)) (Primrec.const 2))).of_eq fun _ => rfl
  unfold placeT
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst))) (add_primrec.comp hh (Primrec.fst.comp Primrec.snd))
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (add_primrec.comp hh (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  · exact add_primrec.comp (mul_primrec.comp hc (Primrec.const 0))
      (add_primrec.comp hh (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem idLookup_primrec : Primrec₂ idLookup := by
  unfold idLookup
  exact ((Primrec.list_getD 0).comp
    ((Primrec.dom_finite fun k : Fin 4 => allEntries.map (idFun k)).comp Primrec.fst)
    ((Primrec.list_idxOf₁ allEntries).comp Primrec.snd)).to₂

attribute [local irreducible] placeT rhoT

theorem placementL_primrec :
    Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      placementL x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hr : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      rhoT x.2.2.1 x.2.1) :=
    rhoT_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      (x.1, rhoT x.2.2.1 x.2.1)) :=
    Primrec.pair Primrec.fst hr
  have hp := placeT_primrec.comp hq
  have hl := Primrec.list_cons.comp (Primrec.fst.comp hp) (Primrec.list_cons.comp
    (Primrec.fst.comp (Primrec.snd.comp hp)) (Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.snd.comp hp)) (Primrec.const ([] : List ℤ))))
  have hid : Primrec (fun x : (ℕ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      idLookup x.2.2.1 x.2.2.2) :=
    idLookup_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcode := (Primrec.of_equiv_symm (e := SeedPlacementCode.equivData)).comp
    (Primrec.pair hl hid)
  exact hcode.of_eq fun _ => rfl

/-! ## 4. The native seed -/

theorem headCoords_primrec : Primrec headCoords := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have hcoords : Primrec PositionCode.coords := by
    have h : Primrec PositionCode.equivList := by
      rw [← Primrec.encode_iff]
      exact Primrec.encode
    exact h
  refine (hcoords.comp (Primrec.fst.comp (Primrec.option_getD.comp
    (Primrec.list_head?.comp hseed) (Primrec.const ((⟨[]⟩ : PositionCode), 0))))).of_eq
    fun code => ?_
  unfold headCoords
  cases code.seed <;> rfl

attribute [local irreducible] maskRaw wordsRaw keyedRel placementL headCoords

theorem maskFun_primrec : Primrec (fun code : CanonicalTargetCode 2 => maskRaw code) :=
  Primrec.fin_curry.2 maskRaw_primrec

theorem wordsFun_primrec : Primrec (fun code : CanonicalTargetCode 2 => wordsRaw code) :=
  Primrec.fin_curry.2 wordsRaw_primrec

theorem keyedCode_primrec : Primrec (fun code : CanonicalTargetCode 2 =>
    keyedRel code.tiles.length (maskRaw code) (wordsRaw code)) := by
  have h :=
      keyedRel_primrec.comp
      (Primrec.pair Tile.Construction.Platform.ExecutableScale.tilesLength_primrec
    (Primrec.pair maskFun_primrec wordsFun_primrec))
  exact h.of_eq fun _ => rfl

theorem originCode_primrec : Primrec (fun code : CanonicalTargetCode 2 =>
    (code.tiles.length, (headCoords code).getD 0 0, (headCoords code).getD 1 0)) :=
  Primrec.pair Tile.Construction.Platform.ExecutableScale.tilesLength_primrec (Primrec.pair
    ((Primrec.list_getD 0).comp headCoords_primrec (Primrec.const 0))
    ((Primrec.list_getD 0).comp headCoords_primrec (Primrec.const 1)))

theorem placementCode_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ((ℤ × ℤ × ℤ) × Fin 4 × Entry) =>
      placementL x.1.tiles.length ((headCoords x.1).getD 0 0) ((headCoords x.1).getD 1 0)
        x.2) := by
  have h := placementL_primrec.comp
    (Primrec.pair (originCode_primrec.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun _ => rfl

/-- **The native seed list is primitive recursive in the code.** -/
theorem nativeSeedRaw_primrec : Primrec nativeSeedRaw := by
  have h := Primrec.list_map keyedCode_primrec placementCode_primrec.to₂
  refine h.of_eq fun code => ?_
  unfold nativeSeedRaw
  rfl

#print axioms keyedRel_primrec
#print axioms placementL_primrec
#print axioms nativeSeedRaw_primrec

end Tile.Construction.Native.SeedPrimrec
