/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairFibres
public import Tile.Construction.Passes.Delay.DepositBoundaryEncoding
public import Tile.Construction.Labels.SelExhaustion

@[expose] public section


/-!
# Star transfer: U* fibres away from the deposit labels

`docs/r5-sender-fibre-proof.md` §1.3 Step 1 (Lemma ST).  The repaired stock is
`U* = (U5 \ E) ∪ N` (`Tile.Construction.Passes.Delay.DepositRepairStock.stock_star`), so every U*
fibre is contained in the U5 fibre plus the fibre of the fresh family `N`
(`Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre`).

* `star_fibre_subset_seam`: if no `N` tile carries `g` on face `e`, the U* fibre is inside
  the U5 fibre;
* `star_fibre_eq_seam`: if moreover no `E` tile carries it, the two fibres are equal;
* `N_label_head`: every face label of an `N` tile starts with `'!'` (a fresh label) or has
  character `'r'` or `'n'` at index 7 (the reset-start, tail-fork or TRAVEL-gate boundary
  labels, all spelled `c43-r1-r…`/`c43-r1-n…`);
* `bf_star_fibre_subset_seam`: hence a label of the `c43-r1-B…` namespace (index 0 `'c'`,
  index 7 `'B'`) has U* fibre inside its U5 fibre, on every face.

The last statement is the U* half of the audit of the checked SELECT label `(4,[1])`, whose
spelling coincides with the FAN reader-start port name
(`Tile.Construction.Orientation.CertSelNativeProved`, module doc and `H4`): no fresh deposit tile
can receive any CBP-namespace label.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

/-- **Lemma ST, equality form.** -/
theorem star_fibre_eq_seam (e : Direction 3) (g : String)
    (hE : ∀ u ∈ E, u e ≠ some g) (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) =
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  apply Finset.Subset.antisymm (star_fibre_subset_seam e g hN)
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre]
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, fun htE => ?_⟩)
  exact hE t htE (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem resetStart_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

theorem tailFork_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

/-- The final boundary label of a repaired deposit path. -/
theorem final_boundary_char (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
        some 'r' ∨
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
          some 'n' := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    left
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact render_char _ _ 7 'r' (tailFork_char _ _ _)
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    right
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact render_char _ _ 7 'n' (gateBase_char _ _)

/-- **Every face label of a fresh deposit tile** is a fresh label (`'!'` first) or a
boundary label spelled `c43-r1-r…` or `c43-r1-n…`. -/
theorem N_label_head (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) :
    g.toList[0]? = some '!' ∨ g.toList[7]? = some 'r' ∨ g.toList[7]? = some 'n' := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · right; left
    rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact render_char _ _ 7 'r' (resetStart_char _ _ _)
  · left
    exact freshRendered_first _ _
  · right
    exact final_boundary_char a j d l hf

/-- **No fresh deposit tile carries a `c43-r1-B…` label**, on any face. -/
theorem N_no_bf (g : String) (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    ∀ u ∈ N, ∀ e, u e ≠ some g := by
  intro u hu e he
  rcases N_label_head u hu e g he with h | h | h
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)

/-- **CBP-namespace labels**: their U* fibre lies inside the U5 fibre, on every face. -/
theorem bf_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  star_fibre_subset_seam e g fun u hu => N_no_bf g h0 h7 u hu e

#print axioms star_fibre_subset_seam
#print axioms star_fibre_eq_seam
#print axioms N_label_head
#print axioms N_no_bf
#print axioms bf_star_fibre_subset_seam

/-- Prefix characters of a `c43-r1-BF` label. -/
theorem bfns_chars (g : String) (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    g.toList[0]? = some 'c' ∧ g.toList[7]? = some 'B' := by
  obtain ⟨rest, hr⟩ := h
  rw [← hr]
  have hs : ("c43-r1-BF" : String).toList = ['c','4','3','-','r','1','-','B','F'] := by decide
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- **Every `c43-r1-BF` label** (in particular the checked SELECT label `(4,[1])` whenever it
spells the FAN reader-start port `c43-r1-BF<d>:north[north17[base,ln[e,e:kH.out,0]]]`,
`Tile.Construction.Orientation.CertSelNativeProved.checked_tail`) has its U* fibre inside its U5
fibre on every face: no fresh deposit tile receives it. With
`Tile.Construction.Orientation.CertSelNativeProved.H4` (no non-CBP installed family carries a
checked label) and `E ⊆ U0` its U* receivers are CBP-family tiles. -/
theorem bfns_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  bf_star_fibre_subset_seam e g (bfns_chars g h).1 (bfns_chars g h).2

#print axioms bfns_star_fibre_subset_seam

end Tile.Construction.Tower.StarTransfer
