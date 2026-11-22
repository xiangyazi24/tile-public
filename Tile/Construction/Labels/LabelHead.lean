/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.LastClosed
public import Tile.Construction.Native.CommonSeedSourceDecoder
public import Tile.Construction.Take.Prime

@[expose] public section


/-!
# Foreign label heads: neither a SELECT store face nor the SEED centre bond

`docs/r5-m1m2-proof.md` §0.1: the prime TAKE face is a side-`i` store label
`c43-r1-BF<i>:north[north17[base,store[…` (`Tile.Construction.Take.Prime.TakePrime`), and the prime
decoder's seed table recognizes exactly the source SEED centre
`Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre`, whose only glue is `SEED:zm` on
`-z`.  A label is **foreign** (`Fg`) when it begins with a literal that separates from every store
head (one of the existing BF stems `Tile.Construction.Labels.BFNamespaceCensus.Stem`,
`Tile.Construction.Labels.SelExhaustion.BStem`, or a direct store-head separation) and from the SEED
bonds (`Tile.Construction.Seed.RootedNative.Stem`, whose literals do not begin with `S`).

* `Fg.append`, `FgTile.frame`, `FgTile.lift`: closure under right-append, the frozen frames
  and uniform label maps;
* `FgTile.not_takePrime`, `FgTile.ne_sourceCentre`: a tile all of whose labels are foreign is
  neither a prime TAKE tile nor the SEED centre.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- A literal prefix-incomparable with every side's store head. -/
def StoreSep (p : String) : Prop :=
  ∀ i : Fin 4, ¬ p.toList <+: (Tile.Construction.Take.LastClosed.storeHead i).toList ∧
    ¬ (Tile.Construction.Take.LastClosed.storeHead i).toList <+: p.toList

/-- Not a store label: one of the BF stems, or a direct store-head separation. -/
def NB (l : String) : Prop :=
  Tile.Construction.Labels.BFNamespaceCensus.Stem l ∨
      Tile.Construction.Labels.SelExhaustion.BStem l ∨
    ∃ p rest, StoreSep p ∧ l = p ++ rest

/-- Not a SEED bond. -/
def NS (l : String) : Prop := Tile.Construction.Seed.RootedNative.Stem l

/-- A foreign label. -/
def Fg (l : String) : Prop := NB l ∧ NS l

theorem NB.append {l : String} (h : NB l) (x : String) : NB (l ++ x) := by
  rcases h with h | h | ⟨p, rest, hp, rfl⟩
  · exact Or.inl (h.append x)
  · exact Or.inr (Or.inl (h.append x))
  · exact Or.inr (Or.inr ⟨p, rest ++ x, hp, String.append_assoc ..⟩)

theorem Fg.append {l : String} (h : Fg l) (x : String) : Fg (l ++ x) :=
  ⟨h.1.append x, h.2.append x⟩

theorem Fg.label {l : String} (h : Fg l) (j : Fin 4) :
    Fg (Tile.Construction.Frames.Frozen.label j l) :=
  h.append _

theorem Fg.of_stems {l : String} (h1 : Tile.Construction.Labels.BFNamespaceCensus.Stem l)
    (h2 : Tile.Construction.Seed.RootedNative.Stem l) : Fg l := ⟨Or.inl h1, h2⟩

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]; exact List.prefix_append _ _

/-- A framed store label begins with its side's store head. -/
theorem storeLabel_framed_head (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    (Tile.Construction.Take.LastClosed.storeHead i).toList <+:
      (Tile.Construction.Frames.Frozen.label j (storeLabel i p bp s t)).toList := by
  obtain ⟨R, hR⟩ := Tile.Construction.Take.LastClosed.storeLabel_head i p bp s t
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR, String.append_assoc]
  exact prefix_append_str _ _

/-- A framed store label is in the BF namespace. -/
theorem storeLabel_BFNs (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.BFNs (Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t)) :=
  (Tile.Construction.Take.LastClosed.storeLabel_digit i p bp s t j).BFNs

/-- **A label that is not a store label.** -/
theorem NB.ne_store {l : String} (h : NB l) (i : Fin 4)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) : l ≠ Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t) := by
  intro he
  have hb := storeLabel_BFNs i p bp s t j
  rw [← he] at hb
  rcases h with h | h | ⟨q, rest, hq, rfl⟩
  · exact h.not_BFNs hb
  · exact h.not_BFNs hb
  · have h1 := storeLabel_framed_head i p bp s t j
    rw [← he] at h1
    rcases List.prefix_or_prefix_of_prefix (prefix_append_str q rest) h1 with h' | h'
    · exact (hq i).1 h'
    · exact (hq i).2 h'

/-- **A label that is not the SEED centre bond.** -/
theorem NS.ne_seed {l : String} (h : NS l) : l ≠ "SEED:zm" := by
  obtain ⟨p, rest, ⟨hne, hS, -, -⟩, rfl⟩ := h
  intro he
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  have hl := congrArg String.toList he
  rw [String.toList_append, hc] at hl
  have h1 : c = 'S' := by
    have := congrArg List.head? hl
    simpa using this
  apply hS
  rw [hc, h1]
  rfl

/-- Every present face label of a tile is foreign. -/
def FgTile (t : TileType 3 (GluePort String)) : Prop :=
  ∀ e l, t e = some l → Fg l

/-- Every tile of a placed list is foreign. -/
def FgMoves (xs : List (Position 3 × TileType 3 (GluePort String))) : Prop :=
  ∀ m ∈ xs, FgTile m.2

theorem FgTile.frame {t : TileType 3 (GluePort String)} (h : FgTile t) (j : Fin 4) :
    FgTile (Tile.Construction.Frames.Frozen.tile j t) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hl
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (h _ a ha).label j

theorem FgTile.lift {α : Type} (f : α → String) (hf : ∀ a, Fg (f a))
    (t : TileType 3 (GluePort α)) : FgTile (GlueLift.liftTile f t) := by
  intro e l hl
  rw [GlueLift.liftTile_apply] at hl
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hf a

theorem FgTile.none : FgTile (fun _ => Option.none) := by
  intro e l h; cases h

/-- **A foreign tile is not a prime TAKE tile.** -/
theorem FgTile.not_takePrime {t : TileType 3 (GluePort String)} (h : FgTile t) (i : Fin 4)
    (k : Nat) : ¬ Tile.Construction.Take.Prime.TakePrime i k t := by
  rintro ⟨s, u, -, hz⟩
  exact (h _ _ hz).1.ne_store i .e true s u _ rfl

/-- The source SEED centre carries `SEED:zm` on `-z`. -/
theorem sourceCentre_zm :
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre Tile.Checker.TreeStock.zm =
        some "SEED:zm" := by
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
  rw [GlueLift.liftTile_apply]
  have h : Tile.Construction.Family.Seed.centre 15 Tile.Checker.TreeStock.zm =
      some ("SEED:" ++ "zm") := by
    unfold Tile.Construction.Family.Seed.centre Tile.Construction.Family.Seed.tile
    simp only [Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp]
    decide
  rw [h]
  decide

#print axioms NB.ne_store
#print axioms NS.ne_seed
#print axioms FgTile.frame
#print axioms FgTile.lift
#print axioms FgTile.not_takePrime
#print axioms sourceCentre_zm

end Tile.Construction.Labels.LabelHead
