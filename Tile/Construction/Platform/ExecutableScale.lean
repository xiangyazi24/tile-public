/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.Repr
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Tile.Simulation.ProgramData
import all Mathlib.Data.PNat.Notation

@[expose] public section


/-!
# Executable native R5 scale

The native scale uses the existing bounded width iteration.  This module
certifies that computation as primitive recursive, exposes its predecessor
on canonical target codes, and proves exact program-scale readback.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableScale

open Tile.Simulation
/-- Primitive recursion for natural exponentiation, independent of the sealed
compiler route. -/
private theorem nat_pow_primrec :
    Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/- Use the proved arithmetic identity for the counter maximum. -/
attribute [local irreducible] Tile.Construction.Model.Scale.maxCounter

/-- Binary size is computed by a bounded greatest-power search. This proof
uses only the generic Mathlib arithmetic/computability interfaces. -/
theorem nat_size_primrec : Primrec (Nat.size : ℕ → ℕ) := by
  let p : ℕ → ℕ → Prop := fun n k => 2 ^ k ≤ n
  have hp : PrimrecRel p := by
    dsimp [p]
    exact Primrec.nat_le.comp₂
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂
        (Primrec.const 2) Primrec₂.right)
      Primrec₂.left
  have hgreatest : Primrec (fun n : ℕ => Nat.findGreatest (p n) n) :=
    Primrec.nat_findGreatest Primrec.id hp
  have hzero : PrimrecPred (fun n : ℕ => n = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  refine (Primrec.ite hzero (Primrec.const 0)
    (Primrec.nat_add.comp hgreatest (Primrec.const 1))).of_eq ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hbase : p n 0 := by
      dsimp [p]
      simpa using (Nat.one_le_iff_ne_zero.mpr hn)
    have hlow : 2 ^ Nat.findGreatest (p n) n ≤ n :=
      Nat.findGreatest_spec (m := 0) (n := n) (Nat.zero_le _)
        hbase
    have hlt : Nat.findGreatest (p n) n < Nat.size n :=
      (Nat.lt_size).2 hlow
    have hupper : Nat.size n ≤ Nat.findGreatest (p n) n + 1 := by
      apply (Nat.size_le).2
      by_contra hnot
      have hpow : 2 ^ (Nat.findGreatest (p n) n + 1) ≤ n :=
        Nat.le_of_not_gt hnot
      have hbound : Nat.findGreatest (p n) n + 1 ≤ n := by
        have hpow' : Nat.findGreatest (p n) n + 1 ≤
            2 ^ (Nat.findGreatest (p n) n + 1) := by
          induction Nat.findGreatest (p n) n with
          | zero => simp
          | succ k ih =>
              rw [Nat.pow_succ]
              omega
        omega
      exact Nat.findGreatest_is_greatest
        (Nat.lt_succ_self _) hbound hpow
    have hlower : Nat.findGreatest (p n) n + 1 ≤ Nat.size n :=
      Nat.succ_le_of_lt hlt
    have heq : Nat.findGreatest (p n) n + 1 = Nat.size n :=
      Nat.le_antisymm hlower hupper
    simp [hn, heq]

#print axioms nat_size_primrec

theorem nat_size_computable : Computable (Nat.size : ℕ → ℕ) :=
  nat_size_primrec.to_comp

#print axioms nat_size_computable

theorem passRows_primrec : Primrec Tile.Construction.Model.Scale.passRows := by
  change Primrec (fun n : ℕ => n + 14)
  exact Primrec.nat_add.comp Primrec.id (Primrec.const 14)

#print axioms passRows_primrec

theorem wordLength_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2) := by
  have hn : Primrec (fun q : ℕ × ℕ × ℕ => q.1) :=
    Primrec.fst
  have hw : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hwh : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hn2 : Primrec (fun q : ℕ × ℕ × ℕ => q.1 ^ 2) :=
    nat_pow_primrec.comp hn (Primrec.const 2)
  have hbase : Primrec (fun q : ℕ × ℕ × ℕ =>
      4 * q.1 ^ 2 + 5 * q.1 + 4) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) hn2)
        (Primrec.nat_mul.comp (Primrec.const 5) hn))
      (Primrec.const 4)
  have hstored : Primrec (fun q : ℕ × ℕ × ℕ =>
      15 * (1 + 2 * q.2.1)) :=
    Primrec.nat_mul.comp (Primrec.const 15)
      (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 2) hw))
  have hbody : Primrec (fun q : ℕ × ℕ × ℕ =>
      4 * q.1 ^ 2 + 5 * q.1 + 4 +
        15 * (1 + 2 * q.2.1) + q.2.2 + 3) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp hbase hstored) hwh)
      (Primrec.const 3)
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    1 + 6 * (4 * q.1 ^ 2 + 5 * q.1 + 4 +
      15 * (1 + 2 * q.2.1) + q.2.2 + 3))
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 6) hbody)

#print axioms wordLength_primrec

theorem roundUp17_primrec : Primrec₂ Tile.Construction.Model.Scale.roundUp17 := by
  change Primrec (fun q : ℕ × ℕ =>
    q.1 + (q.2 + 16 * q.1) % 17)
  exact Primrec.nat_add.comp Primrec.fst
    (Primrec.nat_mod.comp
      (Primrec.nat_add.comp Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst))
      (Primrec.const 17))

#print axioms roundUp17_primrec

theorem radius_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2) := by
  have hrows : Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.passRows q.1) :=
    passRows_primrec.comp Primrec.fst
  have harg : Primrec (fun q : ℕ × ℕ × ℕ =>
      32 * Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2 +
        17 * Tile.Construction.Model.Scale.passRows q.1 + 320) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 32) wordLength_primrec)
        (Primrec.nat_mul.comp (Primrec.const 17) hrows))
      (Primrec.const 320)
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    Tile.Construction.Model.Scale.roundUp17
      (32 * Tile.Construction.Model.Scale.wordLength q.1 q.2.1 q.2.2 +
        17 * Tile.Construction.Model.Scale.passRows q.1 + 320) 6)
  exact roundUp17_primrec.comp harg (Primrec.const 6)

#print axioms radius_primrec

theorem pitch_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.pitch q.1 q.2.1 q.2.2) := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    Tile.Construction.Model.Scale.roundUp17
      (2 * Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2 + 210) 0)
  exact roundUp17_primrec.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) radius_primrec)
      (Primrec.const 210))
    (Primrec.const 0)

#print axioms pitch_primrec

theorem height_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2) := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    (Tile.Construction.Model.Scale.radius q.1 q.2.1 q.2.2 - 57) / 17)
  exact Primrec.nat_div.comp
    (Primrec.nat_sub.comp radius_primrec (Primrec.const 57))
    (Primrec.const 17)

#print axioms height_primrec

theorem maxCounter_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ =>
      Tile.Construction.Model.Scale.maxCounter q.1 q.2.1 q.2.2) := by
  have hvalue : Primrec (fun q : ℕ × ℕ × ℕ =>
      2 * Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2 + 1 -
        Tile.Construction.Model.Scale.passRows q.1) :=
    Primrec.nat_sub.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) height_primrec)
        (Primrec.const 1))
      (passRows_primrec.comp Primrec.fst)
  exact hvalue.of_eq
    (fun q => (Tile.Construction.Model.Scale.maxCounter_eq q.1 q.2.1 q.2.2).symm)

#print axioms maxCounter_primrec

theorem widthStep_primrec : Primrec₂ Tile.Construction.Model.Scale.widthStep := by
  change Primrec (fun q : ℕ × ℕ × ℕ =>
    (max 1 (Nat.size (Tile.Construction.Model.Scale.maxCounter q.1 q.2.1 q.2.2)),
      max 1 (Nat.size (Tile.Construction.Model.Scale.height q.1 q.2.1 q.2.2))))
  exact
    (Primrec.nat_max.comp (Primrec.const 1)
      (nat_size_primrec.comp maxCounter_primrec)).pair
    (Primrec.nat_max.comp (Primrec.const 1)
      (nat_size_primrec.comp height_primrec))

#print axioms widthStep_primrec

theorem trialWidth_primrec : Primrec Tile.Construction.Model.Scale.trialWidth := by
  change Primrec (fun n : ℕ => 20 + 2 * Nat.size n)
  exact Primrec.nat_add.comp (Primrec.const 20)
    (Primrec.nat_mul.comp (Primrec.const 2) nat_size_primrec)

#print axioms trialWidth_primrec

theorem widths_primrec : Primrec Tile.Construction.Model.Scale.widths := by
  change Primrec (fun n : ℕ =>
    (Tile.Construction.Model.Scale.widthStep n)^[2 * Tile.Construction.Model.Scale.trialWidth n]
      ((1, 1) : ℕ × ℕ))
  exact Primrec.nat_iterate
    (Primrec.nat_mul.comp (Primrec.const 2) trialWidth_primrec)
    (Primrec.const ((1, 1) : ℕ × ℕ))
    widthStep_primrec

#print axioms widths_primrec

/- Later proofs use the certified iteration through its interface. -/
attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch

theorem scaleR5_primrec : Primrec Tile.Construction.Model.Scale.scaleR5 := by
  change Primrec (fun n : ℕ =>
    Tile.Construction.Model.Scale.pitch n (Tile.Construction.Model.Scale.widths n).1
        (Tile.Construction.Model.Scale.widths n).2)
  have hpair : Primrec (fun n : ℕ => (n, Tile.Construction.Model.Scale.widths n)) :=
    Primrec.id.pair widths_primrec
  have hcomp := pitch_primrec.comp hpair
  exact hcomp

#print axioms scaleR5_primrec

attribute [local irreducible] Tile.Construction.Model.Scale.scaleR5

theorem widthStep_computable : Computable₂ Tile.Construction.Model.Scale.widthStep :=
  widthStep_primrec.to_comp

#print axioms widthStep_computable

theorem widths_computable : Computable Tile.Construction.Model.Scale.widths :=
  widths_primrec.to_comp

#print axioms widths_computable

theorem scaleR5_computable : Computable Tile.Construction.Model.Scale.scaleR5 :=
  scaleR5_primrec.to_comp

#print axioms scaleR5_computable

/-- Extract the target-tile count using the installed canonical encoding. -/
theorem tilesLength_primrec :
    Primrec (fun code : CanonicalTargetCode 2 => code.tiles.length) := by
  have hcode : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have htiles : Primrec (fun code : CanonicalTargetCode 2 =>
      (CanonicalTargetCode.equivData 2 code).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hcode)
  exact Primrec.list_length.comp htiles

#print axioms tilesLength_primrec

/-- The predecessor of the existing native positive block scale. -/
def scalePred (code : CanonicalTargetCode 2) : ℕ :=
  Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1

theorem scalePred_spec (code : CanonicalTargetCode 2) :
    scalePred code + 1 =
      (Tile.Construction.Model.Repr.blockScale code.tiles.length : ℕ) := by
  change Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1 + 1 =
    Tile.Construction.Model.Scale.scaleR5 code.tiles.length
  have h := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).2.1
  omega

#print axioms scalePred_spec

theorem scalePred_primrec : Primrec scalePred := by
  change Primrec (fun code : CanonicalTargetCode 2 =>
    Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1)
  exact Primrec.nat_sub.comp
    (scaleR5_primrec.comp tilesLength_primrec) (Primrec.const 1)

#print axioms scalePred_primrec

theorem scalePred_computable : Computable scalePred :=
  scalePred_primrec.to_comp

#print axioms scalePred_computable

/-- Any program emitted with this predecessor reads back the native scale. -/
theorem emitted_scale (code : CanonicalTargetCode 2)
    (seed : List SeedPlacementCode) (decoder : List (Option ℕ)) :
    (⟨scalePred code, seed, decoder⟩ : ProgramData).scale =
      Tile.Construction.Model.Repr.blockScale code.tiles.length := by
  apply Subtype.ext
  change scalePred code + 1 =
    (Tile.Construction.Model.Repr.blockScale code.tiles.length : ℕ)
  exact scalePred_spec code

#print axioms emitted_scale

end Tile.Construction.Platform.ExecutableScale
