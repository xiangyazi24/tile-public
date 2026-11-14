/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.SharedGatewaySelector.States

/-!
# The five exact candidate sets, proved structurally

```
candidates selSpec selSystem startState = {(gateCell, select0Tile), (gateCell, select1Tile)}
candidates selSpec selSystem sel0State  = {(out0Cell, out0Tile)}
candidates selSpec selSystem sel1State  = {(out1Cell, out1Tile)}
candidates selSpec selSystem done0State = ∅
candidates selSpec selSystem done1State = ∅
```

The first equality is the substance of the gadget: the enabled set at the
declared start is a **two-element** set whose two members share a position.
Everything the certificate says about nondeterminism, exclusion and termination
is read off these five.

## How they are proved

Not by enumeration. `candidates` scans `scanned ×ˢ tileSet`, and **the five
full candidate equalities are structural**: no `decide +kernel`, no
`native_decide`, no generated truth table, no split enumeration and no
heartbeat raise appears anywhere in this development.

Ordinary `decide` *is* used, and only in one place: the already-reduced finite
glue leaves. Once an occupant tile has been fixed, each classification lemma
below discharges a statement whose sole remaining quantifier ranges over the
six directions, and that leaf is decided. No `decide` ever sees the candidate
scan, the region, or an unfixed inventory member — the bounded form
`∀ t ∈ tileSet, …` is deliberately destructured first, because leaving it
bound makes `decide` enumerate the whole function space.

The argument is structural and has three steps.

1. `attach_neighbor`: at temperature one a legal placement has a supporting
   side, so the placed tile and the occupant of some neighbouring cell carry
   the *same* positive glue on the two sides of one face.
2. Six glue-classification lemmas, one per possible occupant — `bond_to_hubTile`
   and friends. Each says: given that the occupant is this tile, which
   inventory tiles can bond to it, and through which face. Each is a finite
   check over the six directions and the six-tile inventory *after* the
   occupant has been fixed, and is discharged by `decide` on that small
   statement alone.
3. `pos_of_translate`: a face has one mate, so knowing the supporting direction
   and the occupied neighbour cell determines the candidate position exactly.

What remains is bookkeeping: each surviving triple either *is* one of the
listed candidates, or targets a cell that is already occupied and therefore
fails the vacancy clause of `System.CanAttach`. The second kind is what makes
the two empty tables true, and — at `sel0State` and `sel1State` — it is
precisely how the losing selector disappears.
-/

namespace Tile
namespace Gadgets
namespace SharedGatewaySelector

open Tile.ATAM
open Tile.Checker

/-! ### One option, and what it is not

The `rcases` chains below traverse deep terms — the occupancy alternatives of a
state, then the six inventory alternatives, then the six directions — and the
default recursion limit of `512` is exceeded while *traversing* them.
`maxRecDepth` bounds that traversal. It is not a proof-search budget and cannot
turn a failing reduction into a passing one; `maxHeartbeats` is not raised
anywhere in this development, and no `decide +kernel` or `native_decide`
appears. -/

/-! ## 1. The three structural tools -/

/-- **A legal placement has a supporting neighbour.** At temperature one the
threshold is met by a single face, so there is a direction `e` in which the
neighbouring cell is occupied and the two abutting ports bond with positive
strength. Nothing here is specific to this gadget. -/
theorem attach_neighbor {st : selSystem.State} {p : Geometry.Position 3}
    {t : TileType 3 (GluePort Glue)} (h : selSystem.CanAttach st p t) :
    ∃ (e : Geometry.Direction 3) (nb : TileType 3 (GluePort Glue)),
      (st : RawAssembly 3 (GluePort Glue))
          (Geometry.Position.translate e.step p) = some nb ∧
        0 < gluePhysics.bond (t e) (nb e.opposite) := by
  have henabled : EnabledAt 1 gluePhysics.interactionLaw
      (st : RawAssembly 3 (GluePort Glue)) p t := h.2
  obtain ⟨-, e, hside⟩ :=
    (enabledAt_one_iff gluePhysics.interactionLaw
      (st : RawAssembly 3 (GluePort Glue)) p t).mp henabled
  unfold SupportingSide contribution at hside
  cases hnb : (st : RawAssembly 3 (GluePort Glue))
      (Geometry.Position.translate e.step p) with
  | none => simp [hnb] at hside
  | some nb =>
      refine ⟨e, nb, hnb, ?_⟩
      simpa [hnb, bondStrength, GluePhysics.interactionLaw] using hside

/-- **A face has exactly one mate.** Knowing the supporting direction and the
occupied neighbour cell pins the candidate position. -/
theorem pos_of_translate {e : Geometry.Direction 3}
    {p q : Geometry.Position 3}
    (h : Geometry.Position.translate e.step p = q) :
    p = Geometry.Position.translate e.opposite.step q := by
  subst h
  rw [Geometry.Direction.step_opposite, Geometry.Position.translate_neg]

/-- A candidate cell is vacant, so an occupied cell is never a candidate cell.
This single lemma is what removes every spurious face match below, and it is
the same clause that permanently retires the losing selector. -/
theorem not_vacant {st : selSystem.State} {p : Geometry.Position 3}
    {t : TileType 3 (GluePort Glue)} (h : selSystem.CanAttach st p t)
    (hocc : (st : RawAssembly 3 (GluePort Glue)) p ≠ none) : False :=
  hocc h.2.1

/-! ### Opposites and mates of the four directions the gadget uses -/

@[simp] theorem xp_opposite : xp.opposite = xm := rfl
@[simp] theorem xm_opposite : xm.opposite = xp := rfl
@[simp] theorem zp_opposite : zp.opposite = zm := rfl
@[simp] theorem zm_opposite : zm.opposite = zp := rfl

theorem tr_xp_hub : Geometry.Position.translate xp.step hubCell = gateCell :=
  step_hub_gate.symm

theorem tr_xm_hub :
    Geometry.Position.translate xm.step hubCell = entranceCell :=
  step_hub_entrance.symm

theorem tr_xp_entrance :
    Geometry.Position.translate xp.step entranceCell = hubCell := by
  funext i; fin_cases i <;>
    simp [entranceCell, hubCell, pt, xp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem tr_xm_gate :
    Geometry.Position.translate xm.step gateCell = hubCell := by
  funext i; fin_cases i <;>
    simp [gateCell, hubCell, pt, xm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem tr_zm_gate :
    Geometry.Position.translate zm.step gateCell = out0Cell :=
  step_gate_out0.symm

theorem tr_zp_gate :
    Geometry.Position.translate zp.step gateCell = out1Cell :=
  step_gate_out1.symm

theorem tr_zp_out0 :
    Geometry.Position.translate zp.step out0Cell = gateCell := by
  funext i; fin_cases i <;>
    simp [out0Cell, gateCell, pt, zp, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

theorem tr_zm_out1 :
    Geometry.Position.translate zm.step out1Cell = gateCell := by
  funext i; fin_cases i <;>
    simp [out1Cell, gateCell, pt, zm, Geometry.Position.translate,
      Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-! ## 2. Which inventory tiles can bond to which occupant

One lemma per occupant tile. Together they replace the composed scan: instead
of testing every position against every tile, the glue table is consulted once
per occupant and the answer is reused at every state.

Each is proved by fixing the six inventory alternatives and then deciding a
statement whose only remaining quantifier ranges over the six directions. -/

/-- Only the two selectors bond to a placed hub, and only through the hub's
`+x` face — which is the shared gateway. The entrance also matches, but from
the west, at a cell the seed already fills. -/
theorem bond_to_hubTile {t : TileType 3 (GluePort Glue)} (ht : t ∈ tileSet)
    {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (hubTile e.opposite)) :
    (e = xm ∧ (t = select0Tile ∨ t = select1Tile)) ∨
      (e = xp ∧ t = entranceTile) := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

/-- Only the hub bonds to a placed entrance. -/
theorem bond_to_entranceTile {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (entranceTile e.opposite)) :
    e = xm ∧ t = hubTile := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

/-- A placed branch-0 selector is bonded to by the hub behind it and by its own
output tile in front of it, and by nothing else. -/
theorem bond_to_select0Tile {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (select0Tile e.opposite)) :
    (e = xp ∧ t = hubTile) ∨ (e = zp ∧ t = out0Tile) := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

/-- The branch-1 mirror. -/
theorem bond_to_select1Tile {t : TileType 3 (GluePort Glue)}
    (ht : t ∈ tileSet) {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (select1Tile e.opposite)) :
    (e = xp ∧ t = hubTile) ∨ (e = zm ∧ t = out1Tile) := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

/-- Only its own selector bonds to a placed branch-0 output. In particular the
observable `O0` it exposes outward is matched by **no** inventory tile, which is
why the completed state has no candidate and why nothing escapes. -/
theorem bond_to_out0Tile {t : TileType 3 (GluePort Glue)} (ht : t ∈ tileSet)
    {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (out0Tile e.opposite)) :
    e = zm ∧ t = select0Tile := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

/-- The branch-1 mirror. -/
theorem bond_to_out1Tile {t : TileType 3 (GluePort Glue)} (ht : t ∈ tileSet)
    {e : Geometry.Direction 3}
    (hb : 0 < gluePhysics.bond (t e) (out1Tile e.opposite)) :
    e = zp ∧ t = select1Tile := by
  rcases (mem_tileSet_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hb <;> revert e <;> decide

private theorem mem_candidates_of_scanned (G : GadgetSpec 3 Glue)
    (S : System 3 Glue) (st : S.State) (p : Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) (hscan : p ∈ G.scanned)
    (hattach : S.CanAttach st p t) : (p, t) ∈ candidates G S st := by
  unfold candidates
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hscan, hattach.1⟩, hattach⟩

attribute [local irreducible] candidates

/-! ## 3. The declared start: exactly two candidates, at one cell -/

/-- **The same-cell race, as an exact equality.** The enabled set of the
declared start has two members and they share a position. This is the fact the
conflict-classification clause is asked about, and it is the reason this gadget
is not deterministic. -/
theorem candidates_start_eq :
    candidates selSpec selSystem startState =
      {(gateCell, select0Tile), (gateCell, select1Tile)} := by
  ext ptx
  rcases ptx with ⟨p, t⟩
  constructor
  · intro hmem
    have hattach := canAttach_of_mem_candidates selSpec selSystem hmem
    have ht : t ∈ tileSet := hattach.1
    obtain ⟨e, nb, hnb, hb⟩ := attach_neighbor hattach
    rw [startState_val] at hnb
    rcases rawSeed_eq_some hnb with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · rcases bond_to_hubTile ht hb with ⟨rfl, hsel⟩ | ⟨rfl, rfl⟩
      · have hp : p = gateCell := by
          rw [pos_of_translate hq, xm_opposite, tr_xp_hub]
        subst hp
        rcases hsel with rfl | rfl <;> simp
      · have hp : p = entranceCell := by
          rw [pos_of_translate hq, xp_opposite, tr_xm_hub]
        subst hp
        exact (not_vacant hattach (by simp)).elim
    · obtain ⟨rfl, rfl⟩ := bond_to_entranceTile ht hb
      have hp : p = hubCell := by
        rw [pos_of_translate hq, xm_opposite, tr_xp_entrance]
      subst hp
      exact (not_vacant hattach (by simp)).elim
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_candidates_of_scanned selSpec selSystem startState gateCell select0Tile
        gateCell_mem_scanned canAttach_select0_start
    · exact mem_candidates_of_scanned selSpec selSystem startState gateCell select1Tile
        gateCell_mem_scanned canAttach_select1_start

/-- **The two gateway candidates are distinct.** Without this the "two-element"
table would be a one-element table written twice. -/
theorem gateway_candidates_ne :
    ((gateCell, select0Tile) : Geometry.Position 3 × TileType 3 (GluePort Glue))
      ≠ (gateCell, select1Tile) := by
  intro h
  exact select0Tile_ne_select1Tile (congrArg Prod.snd h)

/-- The start really offers a choice: its candidate set has two members. -/
theorem card_candidates_start :
    (candidates selSpec selSystem startState).card = 2 := by
  rw [candidates_start_eq]
  rw [Finset.card_insert_of_notMem (by simpa using gateway_candidates_ne),
    Finset.card_singleton]

/-! ## 4. After branch 0 wins: exactly its own continuation

The losing selector is gone here, and the reason is visible in the proof: its
face match against the hub survives, but the cell it would occupy is the
gateway, which is no longer vacant. -/

theorem candidates_sel0_eq :
    candidates selSpec selSystem sel0State = {(out0Cell, out0Tile)} := by
  ext ptx
  rcases ptx with ⟨p, t⟩
  constructor
  · intro hmem
    have hattach := canAttach_of_mem_candidates selSpec selSystem hmem
    have ht : t ∈ tileSet := hattach.1
    obtain ⟨e, nb, hnb, hb⟩ := attach_neighbor hattach
    rw [sel0State_val] at hnb
    rcases sel0Raw_eq_some hnb with ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · rcases bond_to_select0Tile ht hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hp : p = hubCell := by
          rw [pos_of_translate hq, xp_opposite, tr_xm_gate]
        subst hp
        exact (not_vacant hattach (by simp)).elim
      · have hp : p = out0Cell := by
          rw [pos_of_translate hq, zp_opposite, tr_zm_gate]
        subst hp
        simp
    · rcases bond_to_hubTile ht hb with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · have hp : p = gateCell := by
          rw [pos_of_translate hq, xm_opposite, tr_xp_hub]
        subst hp
        exact (not_vacant hattach (by simp)).elim
      · have hp : p = entranceCell := by
          rw [pos_of_translate hq, xp_opposite, tr_xm_hub]
        subst hp
        exact (not_vacant hattach (by simp)).elim
    · obtain ⟨rfl, rfl⟩ := bond_to_entranceTile ht hb
      have hp : p = hubCell := by
        rw [pos_of_translate hq, xm_opposite, tr_xp_entrance]
      subst hp
      exact (not_vacant hattach (by simp)).elim
  · intro hmem
    rw [Finset.mem_singleton, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact mem_candidates_of_scanned selSpec selSystem sel0State out0Cell out0Tile
      out0Cell_mem_scanned canAttach_out0_sel0

/-- The branch-1 mirror. -/
theorem candidates_sel1_eq :
    candidates selSpec selSystem sel1State = {(out1Cell, out1Tile)} := by
  ext ptx
  rcases ptx with ⟨p, t⟩
  constructor
  · intro hmem
    have hattach := canAttach_of_mem_candidates selSpec selSystem hmem
    have ht : t ∈ tileSet := hattach.1
    obtain ⟨e, nb, hnb, hb⟩ := attach_neighbor hattach
    rw [sel1State_val] at hnb
    rcases sel1Raw_eq_some hnb with ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · rcases bond_to_select1Tile ht hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hp : p = hubCell := by
          rw [pos_of_translate hq, xp_opposite, tr_xm_gate]
        subst hp
        exact (not_vacant hattach (by simp)).elim
      · have hp : p = out1Cell := by
          rw [pos_of_translate hq, zm_opposite, tr_zp_gate]
        subst hp
        simp
    · rcases bond_to_hubTile ht hb with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · have hp : p = gateCell := by
          rw [pos_of_translate hq, xm_opposite, tr_xp_hub]
        subst hp
        exact (not_vacant hattach (by simp)).elim
      · have hp : p = entranceCell := by
          rw [pos_of_translate hq, xp_opposite, tr_xm_hub]
        subst hp
        exact (not_vacant hattach (by simp)).elim
    · obtain ⟨rfl, rfl⟩ := bond_to_entranceTile ht hb
      have hp : p = hubCell := by
        rw [pos_of_translate hq, xm_opposite, tr_xp_entrance]
      subst hp
      exact (not_vacant hattach (by simp)).elim
  · intro hmem
    rw [Finset.mem_singleton, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact mem_candidates_of_scanned selSpec selSystem sel1State out1Cell out1Tile
      out1Cell_mem_scanned canAttach_out1_sel1

/-! ## 5. The completed states are terminal

Every face match at a completed state points at a cell that is already
occupied. In particular the exposed observable `O0` (respectively `O1`) is
matched by no tile of this inventory, so the gadget does not grow past its own
output — a closed-inventory statement, not a claim about a composed system. -/

theorem candidates_done0_eq :
    candidates selSpec selSystem done0State = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, t⟩ hmem
  have hattach := canAttach_of_mem_candidates selSpec selSystem hmem
  have ht : t ∈ tileSet := hattach.1
  obtain ⟨e, nb, hnb, hb⟩ := attach_neighbor hattach
  rw [done0State_val] at hnb
  rcases done0Raw_eq_some hnb with ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩
  · obtain ⟨rfl, rfl⟩ := bond_to_out0Tile ht hb
    have hp : p = gateCell := by
      rw [pos_of_translate hq, zm_opposite, tr_zp_out0]
    subst hp
    exact not_vacant hattach (by simp)
  · rcases bond_to_select0Tile ht hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp : p = hubCell := by
        rw [pos_of_translate hq, xp_opposite, tr_xm_gate]
      subst hp
      exact not_vacant hattach (by simp)
    · have hp : p = out0Cell := by
        rw [pos_of_translate hq, zp_opposite, tr_zm_gate]
      subst hp
      exact not_vacant hattach (by simp)
  · rcases bond_to_hubTile ht hb with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · have hp : p = gateCell := by
        rw [pos_of_translate hq, xm_opposite, tr_xp_hub]
      subst hp
      exact not_vacant hattach (by simp)
    · have hp : p = entranceCell := by
        rw [pos_of_translate hq, xp_opposite, tr_xm_hub]
      subst hp
      exact not_vacant hattach (by simp)
  · obtain ⟨rfl, rfl⟩ := bond_to_entranceTile ht hb
    have hp : p = hubCell := by
      rw [pos_of_translate hq, xm_opposite, tr_xp_entrance]
    subst hp
    exact not_vacant hattach (by simp)

/-- The branch-1 mirror. -/
theorem candidates_done1_eq :
    candidates selSpec selSystem done1State = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, t⟩ hmem
  have hattach := canAttach_of_mem_candidates selSpec selSystem hmem
  have ht : t ∈ tileSet := hattach.1
  obtain ⟨e, nb, hnb, hb⟩ := attach_neighbor hattach
  rw [done1State_val] at hnb
  rcases done1Raw_eq_some hnb with ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, rfl⟩
  · obtain ⟨rfl, rfl⟩ := bond_to_out1Tile ht hb
    have hp : p = gateCell := by
      rw [pos_of_translate hq, zp_opposite, tr_zm_out1]
    subst hp
    exact not_vacant hattach (by simp)
  · rcases bond_to_select1Tile ht hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp : p = hubCell := by
        rw [pos_of_translate hq, xp_opposite, tr_xm_gate]
      subst hp
      exact not_vacant hattach (by simp)
    · have hp : p = out1Cell := by
        rw [pos_of_translate hq, zm_opposite, tr_zp_gate]
      subst hp
      exact not_vacant hattach (by simp)
  · rcases bond_to_hubTile ht hb with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · have hp : p = gateCell := by
        rw [pos_of_translate hq, xm_opposite, tr_xp_hub]
      subst hp
      exact not_vacant hattach (by simp)
    · have hp : p = entranceCell := by
        rw [pos_of_translate hq, xp_opposite, tr_xm_hub]
      subst hp
      exact not_vacant hattach (by simp)
  · obtain ⟨rfl, rfl⟩ := bond_to_entranceTile ht hb
    have hp : p = hubCell := by
      rw [pos_of_translate hq, xm_opposite, tr_xp_entrance]
    subst hp
    exact not_vacant hattach (by simp)

end SharedGatewaySelector
end Gadgets
end Tile
