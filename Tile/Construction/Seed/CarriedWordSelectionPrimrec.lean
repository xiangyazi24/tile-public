/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.CarriedWordSelection
import Tile.Simulation.BoundedLengthSearch

/-!
# The Figure-13 flag table is primitive recursive in the target code

`Tile.Construction.Select.CarriedWordSelection.codeTab code hcode r s` (the marks of record `r`,
segment `s`) is stated through the dependent glue alphabet `Fin glueStrengths.length`
and `Fin tiles.length` indices.  This module restates it over raw first-order
data (`codeTabRaw`): a face reads `faces.getD idx none`, an out-of-range glue id
reads blank, two equal in-range glue ids bond with `glueStrengths.getD g 0`, and
the "later binder" test is the bounded existential `anyBelow`.  The restatement
is exact (`codeTab_eq_raw`, for every valid code), and the raw form is
primitive recursive (`codeTabRaw_primrec`).  The validity witness is used only
by the original definition's typing.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Geometry Tile.Simulation Tile.ATAM
open Tile.Construction.Encoding.SideEncoder (Mark tileAt markAt Binds LaterBinds)
open Tile.Construction.Select.CarriedWordSelection (codeTab segDir side4)
open Tile.Simulation.BoundedLengthSearch (anyBelow anyBelow_iff anyBelow_primrec)

/-! ## 1. Marks as data -/

/-- Figure-13 marks as numerals `y = 0`, `f = 1`, `n = 2`. -/
def markEquiv : Mark ≃ Fin 3 where
  toFun m := match m with
    | .y => 0
    | .f => 1
    | .n => 2
  invFun i := ![Mark.y, Mark.f, Mark.n] i
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Mark := Primcodable.ofEquiv (Fin 3) markEquiv

/-! ## 2. Raw first-order restatement -/

variable (code : CanonicalTargetCode 2)

/-- A face of a raw tile code: blank when missing or out of range. -/
def rawPort (tile : TileCode) (idx : ℕ) : Option ℕ :=
  (tile.faces.getD idx none).bind fun g =>
    if g < code.glueStrengths.length then some g else none

/-- The bond of two raw ports. -/
def rawBond (a b : Option ℕ) : ℕ :=
  Option.casesOn (motive := fun _ => ℕ) a 0 fun x =>
    Option.casesOn (motive := fun _ => ℕ) b 0 fun y =>
      if x = y then code.glueStrengths.getD x 0 else 0

/-- Face indices of a segment's binding direction and its opposite. -/
def dirIn (s : Fin 4) : ℕ := directionIndex (segDir s)

def dirOut (s : Fin 4) : ℕ := directionIndex (segDir s).opposite

/-- Tile `i` placed one `segDir s`-step from anchor `j` bonds to it. -/
def bindsRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Bool :=
  rawBond code (rawPort code (code.tiles.getD i TileCode.blank) (dirIn s))
    (rawPort code (code.tiles.getD j TileCode.blank) (dirOut s)) != 0

/-- Some strictly later inventory index binds. -/
def laterRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Bool :=
  anyBelow (fun k => decide (i < k) && bindsRaw code j s k) code.tiles.length

/-- The Figure-13 mark of index `i` on segment `s` of anchor `j`. -/
def markRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Mark :=
  bif bindsRaw code j s i then (bif laterRaw code j s i then Mark.y else Mark.f) else Mark.n

/-- The raw flag table. -/
def codeTabRaw (r : ℕ) (s : Fin 4) : List Mark :=
  if 1 ≤ r ∧ r - 1 < code.tiles.length then
    (List.range code.tiles.length).map (markRaw code (r - 1) s)
  else []

/-! ## 3. Exactness -/

theorem bond_facePort (tile tile' : TileCode) (e e' : Direction 2) :
    code.gluePhysics.bond (code.facePort tile e) (code.facePort tile' e') =
      rawBond code (rawPort code tile (directionIndex e))
        (rawPort code tile' (directionIndex e')) := by
  unfold CanonicalTargetCode.facePort rawPort
  cases h1 : tile.faces.getD (directionIndex e) none with
  | none => simp [rawBond]
  | some g =>
      cases h2 : tile'.faces.getD (directionIndex e') none with
      | none =>
          by_cases hg : g < code.glueStrengths.length
          · simp [rawBond, hg, GluePhysics.bond]
          · simp [rawBond, hg]
      | some g' =>
          by_cases hg : g < code.glueStrengths.length
          · by_cases hg' : g' < code.glueStrengths.length
            · simp only [hg, hg', dif_pos, Option.bind_some, if_true, rawBond]
              by_cases hgg : g = g'
              · subst hgg
                simp [GluePhysics.bond, CanonicalTargetCode.gluePhysics,
                  List.getElem?_eq_getElem hg]
              · have hne : (⟨g, hg⟩ : Fin code.glueStrengths.length) ≠ ⟨g', hg'⟩ := by
                  intro h; exact hgg (congrArg Fin.val h)
                simp [GluePhysics.bond, hne, hgg]
            · simp [rawBond, hg, hg', GluePhysics.bond]
          · simp [rawBond, hg]

variable (hcode : code.Valid)

theorem binds_iff_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    Binds code hcode (tileAt code j) (segDir s) (tileAt code i) ↔
      bindsRaw code j s i = true := by
  unfold Binds bindsRaw
  have hb : bondStrength (code.system hcode).glue.interactionLaw (tileAt code i)
      (tileAt code j) (segDir s) =
      code.gluePhysics.bond (code.facePort (code.tiles[(i : ℕ)]'i.isLt) (segDir s))
        (code.facePort (code.tiles[(j : ℕ)]'j.isLt) (segDir s).opposite) := rfl
  rw [hb, bond_facePort, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  unfold dirIn dirOut
  simp [Nat.pos_iff_ne_zero]

theorem later_iff_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    LaterBinds code hcode (tileAt code j) (segDir s) i ↔
      laterRaw code j s i = true := by
  unfold LaterBinds laterRaw
  rw [anyBelow_iff]
  constructor
  · rintro ⟨k, hik, hk⟩
    exact ⟨k, k.isLt, by simp [hik, (binds_iff_raw code hcode j k s).1 hk]⟩
  · rintro ⟨k, hk, hP⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    exact ⟨⟨k, hk⟩, hP.1, (binds_iff_raw code hcode j ⟨k, hk⟩ s).2 hP.2⟩

theorem markAt_eq_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    markAt code hcode (tileAt code j) (segDir s) i = markRaw code j s i := by
  unfold markAt markRaw
  by_cases hb : Binds code hcode (tileAt code j) (segDir s) (tileAt code i)
  · rw [if_pos hb, (binds_iff_raw code hcode j i s).1 hb, cond_true]
    by_cases hl : LaterBinds code hcode (tileAt code j) (segDir s) i
    · rw [if_pos hl, (later_iff_raw code hcode j i s).1 hl, cond_true]
    · have hf : laterRaw code j s i = false := by
        cases h : laterRaw code j s i
        · rfl
        · exact absurd ((later_iff_raw code hcode j i s).2 h) hl
      rw [if_neg hl, hf, cond_false]
  · have hf : bindsRaw code j s i = false := by
      cases h : bindsRaw code j s i
      · rfl
      · exact absurd ((binds_iff_raw code hcode j i s).2 h) hb
    rw [if_neg hb, hf, cond_false]

/-- **The flag table is its raw restatement.** -/
theorem codeTab_eq_raw (r : ℕ) (s : Fin 4) : codeTab code hcode r s = codeTabRaw code r s := by
  unfold codeTab codeTabRaw
  by_cases h : 1 ≤ r ∧ r - 1 < code.tiles.length
  · rw [dif_pos h, if_pos h]
    have hside : Tile.Construction.Encoding.TileSetEncoder.sideOf code hcode ⟨r - 1, h.2⟩
        (side4 (s + 2)) =
        Tile.Construction.Encoding.SideEncoder.sideString code hcode (tileAt code ⟨r - 1, h.2⟩)
            (segDir s) := by
      unfold Tile.Construction.Encoding.TileSetEncoder.sideOf
      rw [Tile.Construction.Encoding.TileSetEncoder.encT_getElem,
          Tile.Construction.Encoding.TileSetEncoder.record_sides]
      rfl
    rw [hside]
    unfold Tile.Construction.Encoding.SideEncoder.sideString
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro m h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_apply]
      have hm : m < code.tiles.length := by simpa using h2
      exact markAt_eq_raw code hcode ⟨r - 1, h.2⟩ ⟨m, hm⟩ s
  · rw [dif_neg h, if_neg h]

/-! ## 4. Primitive recursion -/

theorem glueStrengths_primrec :
    Primrec (fun code : CanonicalTargetCode 2 => code.glueStrengths) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp hdata

theorem tiles_primrec : Primrec (fun code : CanonicalTargetCode 2 => code.tiles) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp (Primrec.snd.comp hdata)

theorem faces_primrec : Primrec TileCode.faces := by
  have h : Primrec TileCode.equivList := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact h

theorem rawPort_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × TileCode × ℕ => rawPort x.1 x.2.1 x.2.2) := by
  unfold rawPort
  have hget : Primrec (fun x : CanonicalTargetCode 2 × TileCode × ℕ =>
      x.2.1.faces.getD x.2.2 none) :=
    (Primrec.list_getD none).comp (faces_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hin : Primrec₂ (fun (x : CanonicalTargetCode 2 × TileCode × ℕ) (g : ℕ) =>
      if g < x.1.glueStrengths.length then some g else none) :=
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd
        (Primrec.list_length.comp (glueStrengths_primrec.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact Primrec.option_bind hget hin

theorem rawBond_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × Option ℕ × Option ℕ =>
      rawBond x.1 x.2.1 x.2.2) := by
  unfold rawBond
  have hy : Primrec₂ (fun (p : (CanonicalTargetCode 2 × Option ℕ × Option ℕ) × ℕ) (y : ℕ) =>
      if p.2 = y then p.1.1.glueStrengths.getD p.2 0 else 0) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp
        (glueStrengths_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)).to₂
  have hinner : Primrec₂ (fun (x : CanonicalTargetCode 2 × Option ℕ × Option ℕ) (a : ℕ) =>
      Option.casesOn (motive := fun _ => ℕ) x.2.2 0 fun y =>
        if a = y then x.1.glueStrengths.getD a 0 else 0) :=
    (Primrec.option_casesOn (o := fun p : (CanonicalTargetCode 2 × Option ℕ × Option ℕ) × ℕ =>
      p.1.2.2) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0) hy).to₂
  exact Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const 0) hinner

theorem bindsRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      bindsRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold bindsRaw
  have hcode : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ => x.1) := Primrec.fst
  have hs : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpi : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      rawPort x.1 (x.1.tiles.getD x.2.2.2 TileCode.blank) (dirIn x.2.2.1)) :=
    rawPort_primrec.comp (Primrec.pair hcode (Primrec.pair
      ((Primrec.list_getD TileCode.blank).comp (tiles_primrec.comp hcode)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      ((Primrec.dom_finite dirIn).comp hs)))
  have hpj : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      rawPort x.1 (x.1.tiles.getD x.2.1 TileCode.blank) (dirOut x.2.2.1)) :=
    rawPort_primrec.comp (Primrec.pair hcode (Primrec.pair
      ((Primrec.list_getD TileCode.blank).comp (tiles_primrec.comp hcode)
        (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_finite dirOut).comp hs)))
  have hb := rawBond_primrec.comp (Primrec.pair hcode (Primrec.pair hpi hpj))
  exact Primrec.not.comp (Primrec.beq.comp hb (Primrec.const 0))

theorem laterRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      laterRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold laterRaw
  have hP : Primrec₂ (fun (x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ) (k : ℕ) =>
      decide (x.2.2.2 < k) && bindsRaw x.1 x.2.1 x.2.2.1 k) := by
    refine (Primrec.and.comp
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.fst))) Primrec.snd)
      (bindsRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd))))).to₂
  exact anyBelow_primrec hP (Primrec.list_length.comp (tiles_primrec.comp Primrec.fst))

theorem markRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 × ℕ =>
      markRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold markRaw
  exact Primrec.cond bindsRaw_primrec
    (Primrec.cond laterRaw_primrec (Primrec.const Mark.y) (Primrec.const Mark.f))
    (Primrec.const Mark.n)

/-- **The raw flag table is primitive recursive** in `(code, r, s)`. -/
theorem codeTabRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => codeTabRaw x.1 x.2.1 x.2.2) := by
  unfold codeTabRaw
  have hlen : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => x.1.tiles.length) :=
    Primrec.list_length.comp (tiles_primrec.comp Primrec.fst)
  have hr : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : PrimrecPred (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 =>
      1 ≤ x.2.1 ∧ x.2.1 - 1 < x.1.tiles.length) :=
    (Primrec.nat_le.comp (Primrec.const 1) hr).and
      (Primrec.nat_lt.comp (Primrec.nat_sub.comp hr (Primrec.const 1)) hlen)
  have hmap : Primrec (fun x : CanonicalTargetCode 2 × ℕ × Fin 4 =>
      (List.range x.1.tiles.length).map (markRaw x.1 (x.2.1 - 1) x.2.2)) :=
    Primrec.list_map (Primrec.list_range.comp hlen)
      (markRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_sub.comp (hr.comp Primrec.fst) (Primrec.const 1))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂
  exact Primrec.ite hc hmap (Primrec.const [])

#print axioms bond_facePort
#print axioms binds_iff_raw
#print axioms markAt_eq_raw
#print axioms codeTab_eq_raw
#print axioms codeTabRaw_primrec

end Tile.Construction.Seed.CarriedWordSelectionPrimrec
