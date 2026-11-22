/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Tower.StarTransfer

@[expose] public section


/-!
# EAvoid by label heads

`docs/r5-sender-fibre-proof.md` §1.3 Step 1, the E side of Lemma ST.  The deleted tiles `E` are
the rendered DELAY deposit-prefix tiles `oldTile a j i`.  Every face label of such a tile is
`render (tagAdd j (taggedSpell l))` for a DELAY structural label `l`, so its characters are those
of a DELAY spelling:

* `E_label_head`: every face label of an `E` tile has `'U'` at index 0 (the unused excursion
  spelling) or one of `'r'`, `'e'`, `'g'`, `'n'` at index 7 (`c43-r1-reset…`, `c43-r1-edge…`,
  `c43-r1-guide…`, `c43-r1-north…`);
* `E_no_label`: hence no `E` tile carries, on any face, a label with `'c'` at index 0 and a
  different character at index 7;
* `star_fibre_eq_seam_of_head`: for such a label the U* fibre EQUALS the U5 fibre on every
  face, since the `N` side is `Tile.Construction.Tower.StarTransfer.N_label_head` (`'!'` at 0, or
  `'r'`/`'n'` at 7).

This is EAvoid for every family whose labels are spelled `c43-r1-X…` with `X ∉ {r,e,g,n}`
(for example the CBP namespace `c43-r1-BF…`, `bfns_star_fibre_eq_seam`), by one structural
argument over the DELAY label grammar, with no stock enumeration.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.EAvoid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Tower.StarTransfer

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-- The head shape of a DELAY spelling. -/
def DelayHead (s : String) : Prop :=
  s.toList[0]? = some 'U' ∨ s.toList[7]? = some 'r' ∨ s.toList[7]? = some 'e' ∨
    s.toList[7]? = some 'g' ∨ s.toList[7]? = some 'n'

theorem DelayHead.r {s : String} (h : s.toList[7]? = some 'r') : DelayHead s :=
  Or.inr (Or.inl h)
theorem DelayHead.e {s : String} (h : s.toList[7]? = some 'e') : DelayHead s :=
  Or.inr (Or.inr (Or.inl h))
theorem DelayHead.g {s : String} (h : s.toList[7]? = some 'g') : DelayHead s :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem DelayHead.n {s : String} (h : s.toList[7]? = some 'n') : DelayHead s :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem north_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port).toList[7]? = some 'n' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
  cases port <;>
    (unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell
     try unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase
     simp only [String.append_assoc]
     exact char_append _ _ 7 'n' (by decide))

theorem guide_head (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (next : Tile.Construction.Passes.Delay.Control.DState)
        (port : Tile.Construction.Passes.Delay.Core.GuidePort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p next port).toList[7]? =
        some 'g' ∨
      (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p next port).toList[7]? =
          some 'e' := by
  cases port with
  | entrance =>
    left
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'g' (by decide)
  | edge i =>
    right
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'e' (by decide)
  | fork =>
    left
    unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'g' (by decide)

theorem west_head (g : Tile.Construction.Passes.Delay.West.WestLabel) :
    (Tile.Construction.Passes.Delay.WestSpelling.spell g).toList[7]? = some 'r' ∨
      (Tile.Construction.Passes.Delay.WestSpelling.spell g).toList[7]? = some 'e' := by
  obtain ⟨mode, parity, key, port⟩ := g
  cases port with
  | entrance =>
    left
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'r' (by decide)
  | edge i =>
    right
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'e' (by decide)
  | arrive =>
    left
    unfold Tile.Construction.Passes.Delay.WestSpelling.spell
        Tile.Construction.Passes.Delay.WestSpelling.portSpell
    simp only [String.append_assoc]
    exact char_append _ _ 7 'r' (by decide)

theorem route_head (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (port :
        Tile.Construction.Passes.Delay.Core.RoutePort) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k port).toList[7]? = some 'r' ∨
      (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k port).toList[7]? = some 'e' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  cases port <;>
    (unfold Tile.Construction.Passes.Delay.Spelling.routePortSpell; simp only
        [String.append_assoc]) <;>
    first
      | exact Or.inl (char_append _ _ 7 'r' (by decide))
      | exact Or.inr (char_append _ _ 7 'e' (by decide))

theorem excursion_char :
    ("UNUSED-EXCURSION-LABEL" : String).toList[0]? = some 'U' := by decide

/-- **Every tagged DELAY spelling has a DELAY head.** -/
theorem taggedSpell_head (l : Tile.Construction.Passes.Delay.Core.Label) :
    DelayHead (Tile.Construction.Family.F0DelayTagged.taggedSpell l).1 := by
  cases l with
  | north μ port => exact DelayHead.n (north_char μ port)
  | guide μ p next port =>
    rcases guide_head μ p next port with h | h
    · exact DelayHead.g h
    · exact DelayHead.e h
  | excursion μ p k port => exact Or.inl excursion_char
  | resetStart μ p token => exact DelayHead.r (resetStart_char μ p token)
  | west g =>
    rcases west_head g with h | h
    · exact DelayHead.r h
    · exact DelayHead.e h
  | route μ p k port =>
    rcases route_head μ p k port with h | h
    · exact DelayHead.r h
    · exact DelayHead.e h
  | gate μ p => exact DelayHead.n (gateBase_char μ p)

/-- Rendering a rotated tagged label keeps the head. -/
theorem render_head (j : Fin 4) (x : String × Fin 4) (h : DelayHead x.1) :
    DelayHead (Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j x)) := by
  have hc : ∀ n c, x.1.toList[n]? = some c →
      (Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
          String).rotLabel j x)).toList[n]? =
        some c := fun n c hn => render_char x.1 (x.2 + j) n c hn
  rcases h with h | h | h | h | h
  · exact Or.inl (hc 0 'U' h)
  · exact DelayHead.r (hc 7 'r' h)
  · exact DelayHead.e (hc 7 'e' h)
  · exact DelayHead.g (hc 7 'g' h)
  · exact DelayHead.n (hc 7 'n' h)

/-- **Every face label of a deleted tile has a DELAY head.** -/
theorem E_label_head (u : PhysicalTile 3 String) (hu : u ∈ E) (e : Direction 3) (g : String)
    (h : u e = some g) : DelayHead g := by
  obtain ⟨a, j, i, rfl⟩ := (mem_E_iff u).mp hu
  rw [oldTile, renderTile_face] at h
  obtain ⟨raw, hraw, hspell⟩ := Option.map_eq_some_iff.mp h
  rw [GlueLift.liftTile_apply] at hraw
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp hraw
  rw [← hspell]
  exact render_head j _ (taggedSpell_head l)

/-- **No deleted tile carries a `c43-r1-X…` label with `X ∉ {r,e,g,n}`.** -/
theorem E_no_label (g : String) (h0 : g.toList[0]? = some 'c')
    (h7 : g.toList[7]? ≠ some 'r' ∧ g.toList[7]? ≠ some 'e' ∧ g.toList[7]? ≠ some 'g' ∧
      g.toList[7]? ≠ some 'n') :
    ∀ u ∈ E, ∀ e, u e ≠ some g := by
  intro u hu e he
  rcases E_label_head u hu e g he with h | h | h | h | h
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · exact h7.1 h
  · exact h7.2.1 h
  · exact h7.2.2.1 h
  · exact h7.2.2.2 h

/-- **Lemma ST for every such label: the U* fibre equals the U5 fibre on every face.** -/
theorem star_fibre_eq_seam_of_head (e : Direction 3) (g : String)
    (h0 : g.toList[0]? = some 'c')
    (h7 : g.toList[7]? ≠ some 'r' ∧ g.toList[7]? ≠ some 'e' ∧ g.toList[7]? ≠ some 'g' ∧
      g.toList[7]? ≠ some 'n') :
    starInventory.fibre e (some g) =
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  refine star_fibre_eq_seam e g (fun u hu => E_no_label g h0 h7 u hu e) ?_
  intro u hu he
  rcases N_label_head u hu e g he with h | h | h
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · exact h7.1 h
  · exact h7.2.2.2 h

/-- **CBP namespace.** Every `c43-r1-BF…` label has equal U* and U5 fibres on every face. -/
theorem bfns_star_fibre_eq_seam (e : Direction 3) (g : String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    starInventory.fibre e (some g) =
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  obtain ⟨h0, h7⟩ := bfns_chars g h
  refine star_fibre_eq_seam_of_head e g h0 ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [h7]; decide)

#print axioms taggedSpell_head
#print axioms E_label_head
#print axioms E_no_label
#print axioms star_fibre_eq_seam_of_head
#print axioms bfns_star_fibre_eq_seam

end Tile.Construction.Tower.EAvoid
