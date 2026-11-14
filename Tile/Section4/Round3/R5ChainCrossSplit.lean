/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTemplatesAll
public import Tile.Section4.Round3.R5ServiceModel

@[expose] public section


/-!
# The cross/core split of an R5 block's own chains

Every own-chain cell of block `b` (`R5ChainFootprint.chainCells`, all 24 legs of chains
0, 1, 3 on all four sides) either lies in `b`'s home block, or is a pass of one of the five
crossing sites of `RetentionR5Home.leg`, inside that site's pass range.

* `siteLeg n s`: the `chainLegs` leg that carries site `s` (its full pass range).
* **`passTemplates n : PassTemplates n`**: the crossing templates induced by
  `R5ChainTemplatesAll.chainTemplates n`: site `s`, pass `i` has the template cells of
  `siteLeg n s`, pass `i`.  Its `box` is the chain leg's `stdBox`.
* **`chain_split`**: for every `n`, side, chain leg, pass and template cell in the leg's
  box, the placed cell is in the home cube `[-H, H)³` or the leg is `siteLeg n s` and the
  pass is in `(leg n s).lo … (leg n s).hi`.  `omega` on the `ScaleR5` closed forms
  (`R5ChainFootprint.params`), side by side (the cube is half-open, so the four sides are
  checked separately).  The pass ranges are exactly the census's: chain 0 TDN passes
  `4 … 11`, chain 1 TDN `1 … 8`, chain 3 stage 4 `h+14, h+15`, stage 5 and TDN all.
* **`chainCell_out_transit`**: an own-chain cell of `b` outside `b`'s block is an
  `r5Transit n (passTemplates n) b` cell.
* **`chainCells_split`**: every own-chain cell of macro `b` is in
  `chainCore n (chainTemplates n) b`, in `R5ServiceModel.crossCells n (passTemplates n) b`,
  or in some `portOwn n c`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Section4.Round3 Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.R5ChainTemplatesGen (chainCore)
open Tile.Section4.Round3.R5ChainTemplatesAll (chainTemplates)
open Tile.Section4.Round3.RetentionR5Home
  (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)
open Tile.Section4.Round3.RetentionR5Commit (InCube place_eq_at blockIndex_at)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice portOwn)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

/-! ## 1. The chain leg of each crossing site, and the induced pass templates -/

/-- The `chainLegs` leg carrying site `s`, with its full pass range. -/
def siteLeg (n : ℕ) : Site → ChainLeg
  | .c0tdn => ⟨⟨ScaleR5.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 0, 11⟩, .std⟩
  | .c1tdn => ⟨⟨0, 17 * hz n + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩
  | .c3stage4 => ⟨⟨0, 0, 21, 3, T33 n, 0, 0, hz n + 15⟩, .std⟩
  | .c3stage5 => ⟨⟨0, 17 * hz n + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩
  | .c3tdn => ⟨⟨0, 17 * hz n + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩

theorem siteLeg_mem (n : ℕ) (s : Site) : siteLeg n s ∈ chainLegs n := by
  cases s <;> simp [siteLeg, chainLegs, chain0, chain1, chain3]

theorem siteLeg_kind (n : ℕ) (s : Site) : (siteLeg n s).kind = .std := by
  cases s <;> rfl

/-- The site leg places pass `i` exactly as the crossing leg does. -/
theorem siteLeg_place (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    (siteLeg n s).leg.place i u = (leg n s).place i u := by
  cases s <;> rfl

/-- The site's pass range lies in its chain leg's. -/
theorem siteLeg_range (n : ℕ) (s : Site) :
    (siteLeg n s).leg.lo ≤ (leg n s).lo ∧ (leg n s).hi ≤ (siteLeg n s).leg.hi := by
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  cases s <;> simp [siteLeg, leg] <;> omega

/-- **The crossing templates induced by the chain templates**: site `s`, pass `i` has
the template cells of pass `i` of `siteLeg n s`. -/
def passTemplates (n : ℕ) : PassTemplates n where
  cells s i := (chainTemplates n).cells (siteLeg n s) i
  box s i u hu := by
    have h := (chainTemplates n).box (siteLeg n s) i u hu
    rw [siteLeg_kind] at h
    exact h

/-! ## 2. Every chain pass stays home, or is a crossing-site pass -/

/-- The split property of one chain leg, over all sides and passes. -/
def LegSplit (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi

/-- A leg whose every pass stays in the home cube. -/
macro "split_home " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  left
  rw [hH]
  fin_cases side <;>
    simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
    omega))

/-- A crossing leg: passes from `b` on are the site's, earlier passes stay home. -/
macro "split_cross " n:term ", " s:term ", " b:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  by_cases hc : $b ≤ i
  · right
    refine ⟨$s, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
  · obtain ⟨x, y, z⟩ := u
    simp only [kindBox, stdBox, dlyBox] at hu
    left
    rw [hH]
    fin_cases side <;>
      simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
      omega))

theorem chain0_split (n : ℕ) : ∀ l ∈ chain0 n, LegSplit n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_cross n, Site.c0tdn, (4 : ℤ)

theorem chain1_split (n : ℕ) : ∀ l ∈ chain1 n, LegSplit n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_cross n, Site.c1tdn, (1 : ℤ)

theorem chain3_split (n : ℕ) : ∀ l ∈ chain3 n, LegSplit n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_home n
  · split_cross n, Site.c3stage4, hz n + 14
  · split_cross n, Site.c3stage5, (0 : ℤ)
  · split_cross n, Site.c3tdn, (0 : ℤ)

/-- **Every own-chain pass stays home or is a crossing-site pass** (every `n`, side,
leg, pass, template cell in the leg's box). -/
theorem chain_split (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u) :
    InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_split n l hl side i u hlo hhi hu
  · exact chain1_split n l hl side i u hlo hhi hu
  · exact chain3_split n l hl side i u hlo hhi hu

/-! ## 3. The split of the own-chain footprint -/

/-- **An own-chain cell outside its block is a transit cell** of its block for the
induced templates. -/
theorem chainCell_out_transit {n : ℕ} {b p : Position 3}
    (hp : p ∈ chainCells n (chainTemplates n) b)
    (hb : blockIndex (ReprR5.blockScale n) p ≠ b) :
    r5Transit n (passTemplates n) b p := by
  obtain ⟨side, l, hl, i, hlo, hhi, u, hu, rfl⟩ := hp
  rcases chain_split n side hl hlo hhi ((chainTemplates n).box l i u hu) with hin | ⟨s, rfl, hs1, hs2⟩
  · exact absurd (by rw [place_eq_at]; exact blockIndex_at n b hin) hb
  · refine ⟨⟨side, s, i, hs1, hs2, u, hu, ?_⟩, hb⟩
    rw [siteLeg_place]

/-- **The cross/core split**: every own-chain cell of macro `b` is in its in-block core,
in its crossing footprint `crossCells`, or an interface (port) cell. -/
theorem chainCells_split (n : ℕ) (b : Position 2) {p : Position 3}
    (hp : p ∈ chainCells n (chainTemplates n) (slice.embed b)) :
    p ∈ chainCore n (chainTemplates n) b ∨
      p ∈ R5ServiceModel.crossCells n (passTemplates n) b ∨ ∃ c, p ∈ portOwn n c := by
  by_cases hb : blockIndex (ReprR5.blockScale n) p = slice.embed b
  · exact Or.inl ⟨hp, hb⟩
  · have htr := chainCell_out_transit hp hb
    by_cases hport : ∃ c, p ∈ portOwn n c
    · exact Or.inr (Or.inr hport)
    · exact Or.inr (Or.inl ⟨htr, fun c hc => hport ⟨c, hc⟩⟩)

/-- The same split as a set inclusion. -/
theorem chainCells_subset (n : ℕ) (b : Position 2) :
    chainCells n (chainTemplates n) (slice.embed b) ⊆
      chainCore n (chainTemplates n) b ∪ R5ServiceModel.crossCells n (passTemplates n) b ∪
        ⋃ c, portOwn n c := by
  intro p hp
  rcases chainCells_split n b hp with h | h | ⟨c, hc⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨c, hc⟩)

end Tile.Section4.Round3.R5ChainCrossSplit

open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms passTemplates
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms siteLeg_mem
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms siteLeg_range
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms chain_split
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms chainCell_out_transit
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms chainCells_split
open Tile.Section4.Round3.R5ChainCrossSplit in
#print axioms chainCells_subset
