/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.Witness.FlippedL.Table
import Tile.ATAM.TranslateCancel

/-!
# Literal frozen/native flipped-L comparisons

The frozen MW17 definitions retain their original bodies.  These comparisons
identify their bounded labels, tile inventory, singleton seed, and whole system
with the native witness.  In particular, the frozen natural-number glue function
is compared with `g` only on `Fin (N + 1)` and the arm only on `Fin N`.

Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126,
`mw17-p2m/frozen/Definitions/Def_MW17_defs.lean.txt`.
-/

set_option autoImplicit false

namespace MW17.Compatibility.FlippedL

open Tile Tile.ATAM Tile.Geometry

universe u

/-- The two independently declared label families have the same literal carrier. -/
theorem label_eq (N : ℕ) : _root_.MW17.FlippedL.Label.{u} N = Tile.Witness.FlippedL.Label.{u} N :=
    rfl

/-- The modulo presentation agrees with the native horizontal label on its domain. -/
theorem glue_eq_g (N : ℕ) (k : Fin (N + 1)) :
    _root_.MW17.FlippedL.glue.{u} N k.val = Tile.Witness.FlippedL.g N k := by
  apply congrArg ULift.up
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have hk := k.isLt; omega)

/-- The last label is the vertical label. -/
theorem glue_eq_uLabel (N : ℕ) :
    _root_.MW17.FlippedL.glue.{u} N (N + 1) = Tile.Witness.FlippedL.uLabel N := by
  apply congrArg ULift.up
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by omega)

/-- Frozen and native tile constructors agree at every orientation. -/
theorem mkTile_eq {Label : Type u} (n e s w : GluePort Label) :
    _root_.MW17.mkTile n e s w = Tile.Witness.FlippedL.mkTile n e s w := by
  funext dir
  rcases dir with ⟨axis, sign⟩
  cases sign <;> rfl

/-- The east-only seed type agrees port by port. -/
theorem seedTile_eq (N : ℕ) :
    _root_.MW17.FlippedL.seedTile.{u} N = Tile.Witness.FlippedL.seedTile N := by
  have hg := glue_eq_g.{u} N (0 : Fin (N + 1))
  change _root_.MW17.FlippedL.glue N 0 = Tile.Witness.FlippedL.g N 0 at hg
  obtain ⟨he, hw, hn, hs⟩ := Tile.Witness.FlippedL.seedTile_ports.{u} N
  apply Tile.Witness.FlippedL.tile_ext
  · exact hn.symm
  · exact (congrArg some hg).trans he.symm
  · exact hs.symm
  · exact hw.symm

/-- The horizontal arm comparison uses exactly the native bounded arm domain. -/
theorem armTile_eq (N : ℕ) (k : Fin N) :
    _root_.MW17.FlippedL.armTile.{u} N k.val = Tile.Witness.FlippedL.horizTile N k := by
  have hwest := glue_eq_g.{u} N k.castSucc
  have heast := glue_eq_g.{u} N k.succ
  obtain ⟨hw, he, hn, hs⟩ := Tile.Witness.FlippedL.horizTile_ports.{u} N k
  apply Tile.Witness.FlippedL.tile_ext
  · exact hn.symm
  · exact (congrArg some heast).trans he.symm
  · exact hs.symm
  · exact (congrArg some hwest).trans hw.symm

/-- The corner has the same west horizontal and north vertical labels. -/
theorem cornerTile_eq (N : ℕ) :
    _root_.MW17.FlippedL.cornerTile.{u} N = Tile.Witness.FlippedL.cornerTile N := by
  have hwest := glue_eq_g.{u} N (Fin.last N)
  have hnorth := glue_eq_uLabel.{u} N
  obtain ⟨hw, hn, he, hs⟩ := Tile.Witness.FlippedL.cornerTile_ports.{u} N
  apply Tile.Witness.FlippedL.tile_ext
  · exact (congrArg some hnorth).trans hn.symm
  · exact he.symm
  · exact hs.symm
  · exact (congrArg some hwest).trans hw.symm

/-- The vertical type has the same two vertical labels and two blank ports. -/
theorem columnTile_eq (N : ℕ) :
    _root_.MW17.FlippedL.columnTile.{u} N = Tile.Witness.FlippedL.vertTile N := by
  have hg := glue_eq_uLabel.{u} N
  obtain ⟨hs, hn, he, hw⟩ := Tile.Witness.FlippedL.vertTile_ports.{u} N
  apply Tile.Witness.FlippedL.tile_ext
  · exact (congrArg some hg).trans hn.symm
  · exact he.symm
  · exact (congrArg some hg).trans hs.symm
  · exact hw.symm

/-- The nested insert/range inventory equals the native ranked inventory. -/
theorem tileSet_eq (N : ℕ) :
    _root_.MW17.FlippedL.tileSet.{u} N = Tile.Witness.FlippedL.tileSet N := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    simp only [_root_.MW17.FlippedL.tileSet, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at ht
    rcases ht with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [seedTile_eq]
      exact Tile.Witness.FlippedL.typeAt_mem_tileSet N 0
    · rw [cornerTile_eq]
      exact Tile.Witness.FlippedL.typeAt_mem_tileSet N (N + 1)
    · rw [columnTile_eq]
      exact Tile.Witness.FlippedL.typeAt_mem_tileSet N (N + 2)
    · rw [show _root_.MW17.FlippedL.armTile N k = Tile.Witness.FlippedL.horizTile N ⟨k, hk⟩ from
        armTile_eq N ⟨k, hk⟩]
      exact Tile.Witness.FlippedL.typeAt_mem_tileSet N (k + 1)
  · intro ht
    obtain ⟨r, rfl⟩ := Tile.Witness.FlippedL.mem_tileSet_iff.mp ht
    simp only [_root_.MW17.FlippedL.tileSet, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    by_cases hz : r = 0
    · subst r
      exact Or.inl (seedTile_eq N).symm
    · by_cases hr : r ≤ N
      · let k : Fin N := ⟨r - 1, by omega⟩
        refine Or.inr (Or.inr (Or.inr ⟨k.val, k.isLt, ?_⟩))
        rw [armTile_eq N k]
        change Tile.Witness.FlippedL.typeAt N (k.val + 1) = Tile.Witness.FlippedL.typeAt N r
        have hk : k.val + 1 = r := by dsimp [k]; omega
        rw [hk]
      · by_cases hc : r = N + 1
        · subst r
          exact Or.inr (Or.inl (cornerTile_eq N).symm)
        · refine Or.inr (Or.inr (Or.inl ?_))
          exact (Tile.Witness.FlippedL.typeAt_of_le (by omega) (by omega)).trans
            (columnTile_eq N).symm

/-- The frozen singleton-root seed is the native empty/place singleton. -/
theorem seed_eq (N : ℕ) : _root_.MW17.FlippedL.seed.{u} N = Tile.Witness.FlippedL.rawSeed N := by
  unfold _root_.MW17.FlippedL.seed System.SingletonRoot.raw Tile.Witness.FlippedL.rawSeed
  rw [seedTile_eq]

/-- The glue physics is literally the constant strength-one function. -/
theorem gluePhysics_eq (N : ℕ) :
    (_root_.MW17.FlippedL.system.{u} N).glue = Tile.Witness.FlippedL.gluePhysics N := rfl

/-- Whole-system equality follows from its actual data fields and proof irrelevance. -/
theorem system_eq (N : ℕ) :
    _root_.MW17.FlippedL.system.{u} N = Tile.Witness.FlippedL.system N := by
  apply System.ext
  · exact gluePhysics_eq N
  · exact tileSet_eq N
  · exact seed_eq N
  · rfl

end MW17.Compatibility.FlippedL

#print axioms MW17.Compatibility.FlippedL.label_eq
#print axioms MW17.Compatibility.FlippedL.glue_eq_g
#print axioms MW17.Compatibility.FlippedL.glue_eq_uLabel
#print axioms MW17.Compatibility.FlippedL.mkTile_eq
#print axioms MW17.Compatibility.FlippedL.seedTile_eq
#print axioms MW17.Compatibility.FlippedL.armTile_eq
#print axioms MW17.Compatibility.FlippedL.cornerTile_eq
#print axioms MW17.Compatibility.FlippedL.columnTile_eq
#print axioms MW17.Compatibility.FlippedL.tileSet_eq
#print axioms MW17.Compatibility.FlippedL.seed_eq
#print axioms MW17.Compatibility.FlippedL.gluePhysics_eq
#print axioms MW17.Compatibility.FlippedL.system_eq
