/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationOutside
public import Tile.Section4.Round3.R5StarOrientationSeed

@[expose] public section


/-!
# Orientation: the cone certificate from source roles, all six `Valid` clauses

The assembly of the field `orientation` (`PaperStatic.ExistsCertificate`).  A **cone** is a type
`Src` of source roles, each with a certificate tile `tile s` and a designated input face
`input s`.  The cone carrier is the image of `tile`; aliases (two sources on one physical tile)
are kept as separate predecessor faces, as in `R5StarOrientationProjection.certificate`.

`certificate tile input`: a cone tile gets the inputs of its sources; every other tile gets all its
nonblank faces, except a `zp` face carrying a seed port label (`R5SeedRootedNative.portP`) on a
tile that has another nonblank face (`Ex`).

`ConeLaw tile input` is the checked shape of the family contact theorems, with the **closure**
built in: a positive bond of a source tile with any U* tile is on that source's input, or the
partner is the tile of a source (a role of the same cone) whose input is the opposite face.  A
child named by a family law therefore has to be a source, with its own law.

`valid`: all six clauses of `PaperStatic.Valid` from

* `hlaw` — the cone law (the family laws, wired per family in `R5StarOrientationCertificate`);
* `hin` — every source input is nonblank; `hinOK` — no source input is an exposed port face;
* `hhead` — the ordinary HEAD of each parity and turn is a source tile with input `zm`;
* `hzm` — every U* tile carrying a port label on `zm` is a source tile (the residue gate's
  receivers; it follows from the gate's own law, `zm_of_gateLaw`);
* `hgate` — a seed tile whose `zp` neighbour is vacant has a nonblank face other than `zp`.

The seed-base clauses use `R5StarOrientationSeed.occupied_of_input` (the only exposed seed faces
are `zp` port faces).  No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationCone

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic
open R5StarOrientationOutside (bond_symm mem_nonblank tile_stock)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

/-- A seed port face: `zp` carrying a port label. -/
def PortFace (t : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  d = zp ∧ ∃ l, t zp = some l ∧ R5SeedRootedNative.portP l

/-- The excluded face of a tile off the cone: a port face, on a tile with another face. -/
def Ex (t : R5StarOutgoingSource.PaperStatic.Tile) (d : Direction 3) : Prop :=
  PortFace t.val d ∧ ∃ d', d' ≠ zp ∧ (t.val d').isSome = true

section Cone

variable {Src : Type} (tile : Src → R5StarOutgoingSource.PaperStatic.Tile)
  (input : Src → Direction 3)

/-- The cone carrier: the tiles of the sources. -/
def InCone (t : R5StarOutgoingSource.PaperStatic.Tile) : Prop := ∃ s, tile s = t

/-- **The cone certificate.** -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun t => if InCone tile t then
      Finset.univ.filter fun d => ∃ s, tile s = t ∧ input s = d
    else Finset.univ.filter fun d => (t.val d).isSome = true ∧ ¬ Ex t d⟩

theorem mem_predecessors (t : R5StarOutgoingSource.PaperStatic.Tile) (d : Direction 3) :
    d ∈ (certificate tile input).predecessors t ↔
      (∃ s, tile s = t ∧ input s = d) ∨
        (¬ InCone tile t ∧ (t.val d).isSome = true ∧ ¬ Ex t d) := by
  classical
  unfold certificate
  by_cases h : InCone tile t
  · simp only [if_pos h, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl, fun hd => hd.elim id (fun hd => absurd h hd.1)⟩
  · simp only [if_neg h, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hd => Or.inr ⟨h, hd⟩, fun hd => hd.elim ?_ (fun hd => hd.2)⟩
    rintro ⟨s, hs, -⟩
    exact absurd ⟨s, hs⟩ h

/-- The role of a source. -/
def sourceRole (s : Src) : Role (certificate tile input) :=
  ⟨tile s, ⟨input s, (mem_predecessors tile input _ _).mpr (Or.inl ⟨s, rfl, rfl⟩)⟩⟩

/-- **The cone law, closure built in.** -/
def ConeLaw : Prop :=
  ∀ (s : Src) (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ DelayDepositRepairStock.starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tile s).val u e →
      e = input s ∨ ∃ s', (tile s').val = u ∧ e.opposite = input s'

/-- Every U* tile with a port label on `zm` is a cone tile. -/
def ZmClosed : Prop :=
  ∀ u ∈ DelayDepositRepairStock.starInventory.stock, ∀ l, u zm = some l →
    R5SeedRootedNative.portP l → ∃ s, (tile s).val = u

theorem zp_opposite : (zp : Direction 3).opposite = zm := rfl

/-- **Contact for every role**, from the cone law and `ZmClosed`. -/
theorem contact (hlaw : ConeLaw tile input) (hzm : ZmClosed tile)
    (role : Role (certificate tile input)) (u : PhysicalTile 3 String) (e : Direction 3)
    (hstock : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileOf role) u e) :
    (e = pred role ∧ Prev role u) ∨
      ∃ child : Role (certificate tile input), u = tileOf child ∧ e.opposite = pred child := by
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hnb : u ∈ nonblankStock := mem_nonblank hstock hT
  have hprev : e = pred role → (e = pred role ∧ Prev role u) := by
    intro hd
    refine ⟨hd, hstock, label, ?_, ?_⟩
    · rw [← hd]; exact hX
    · rw [← hd]; exact hT
  have hchild : e.opposite ∈ (certificate tile input).predecessors ⟨u, hnb⟩ →
      ∃ child : Role (certificate tile input), u = tileOf child ∧ e.opposite = pred child :=
    fun h => ⟨⟨⟨u, hnb⟩, ⟨e.opposite, h⟩⟩, rfl, rfl⟩
  obtain ⟨t, d, hd⟩ := role
  change t.val e = some label at hX
  change 0 < bondStrength R5Platform.glue.interactionLaw t.val u e at hpos
  rcases (mem_predecessors tile input t d).mp hd with ⟨s, rfl, rfl⟩ | ⟨hXt, -, -⟩
  · rcases hlaw s u e hstock hpos with h | ⟨s', hu, hin⟩
    · exact Or.inl (hprev h)
    · subst hu
      exact Or.inr ⟨sourceRole tile input s', rfl, hin⟩
  · by_cases hdir : e = d
    · exact Or.inl (hprev hdir)
    · right
      apply hchild
      by_cases hXu : InCone tile ⟨u, hnb⟩
      · obtain ⟨s, hs⟩ := hXu
        have hsv : (tile s).val = u := congrArg Subtype.val hs
        have hpos' : 0 < bondStrength R5Platform.glue.interactionLaw (tile s).val t.val
            e.opposite := by
          rw [hsv]; exact bond_symm _ _ _ hpos
        rcases hlaw s t.val e.opposite (tile_stock t) hpos' with h | ⟨s', ht, -⟩
        · exact (mem_predecessors tile input _ _).mpr (Or.inl ⟨s, hs, h.symm⟩)
        · exact absurd ⟨s', Subtype.ext ht⟩ hXt
      · refine (mem_predecessors tile input _ _).mpr (Or.inr ⟨hXu, ?_, ?_⟩)
        · change (u e.opposite).isSome = true
          rw [hT]; rfl
        · rintro ⟨⟨hz, l, hl, hp⟩, -⟩
          have he : e = zm := by
            rw [← Direction.opposite_opposite e, hz]; rfl
          have hl' : u zp = some label := by rw [← hz]; exact hT
          change u zp = some l at hl
          rw [hl'] at hl
          cases hl
          obtain ⟨s, hs⟩ := hzm t.val (tile_stock t) label (by rw [← he]; exact hX) hp
          exact hXt ⟨s, Subtype.ext hs⟩

/-- Every predecessor face is nonblank. -/
theorem nonblank_pred (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (role : Role (certificate tile input)) :
    ∃ label : String, tileOf role (pred role) = some label := by
  obtain ⟨t, d, hd⟩ := role
  change ∃ label : String, t.val d = some label
  rcases (mem_predecessors tile input t d).mp hd with ⟨s, rfl, rfl⟩ | ⟨-, hs, -⟩
  · exact Option.isSome_iff_exists.mp (hin s)
  · exact Option.isSome_iff_exists.mp hs

theorem exists_face (t : R5StarOutgoingSource.PaperStatic.Tile) :
    ∃ d, (t.val d).isSome = true := by
  have h := ((R5StarOrientationProjection.mem_nonblankStock_iff t.val).mp t.property).2
  unfold nonblank at h
  obtain ⟨face, -, hf⟩ := List.any_eq_true.mp h
  exact ⟨_, hf⟩

/-- **Coverage**, unconditionally. -/
theorem coverage (t : R5StarOutgoingSource.PaperStatic.Tile) :
    ((certificate tile input).predecessors t).Nonempty := by
  by_cases hXt : InCone tile t
  · obtain ⟨s, hs⟩ := hXt
    exact ⟨input s, (mem_predecessors tile input t _).mpr (Or.inl ⟨s, hs, rfl⟩)⟩
  · obtain ⟨d, hdn⟩ := exists_face t
    by_cases hEx : Ex t d
    · obtain ⟨d', hd', hs'⟩ := hEx.2
      refine ⟨d', (mem_predecessors tile input t _).mpr (Or.inr ⟨hXt, hs', ?_⟩)⟩
      rintro ⟨⟨h, -⟩, -⟩
      exact hd' h
    · exact ⟨d, (mem_predecessors tile input t _).mpr (Or.inr ⟨hXt, hdn, hEx⟩)⟩

/-- The HEAD clause. -/
theorem head (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ s,
      (tile s).val = ordinaryHead parity turn ∧ input s = zm)
    (parity : Bool) (turn : Fin 4) :
    ∃ role : Role (certificate tile input), tileOf role = ordinaryHead parity turn ∧
      pred role = zm := by
  obtain ⟨s, ht, hi⟩ := hhead parity turn
  exact ⟨sourceRole tile input s, ht, hi⟩

/-- A seed tile whose `zp` neighbour is vacant has a nonblank face other than `zp`. -/
def GateFaces : Prop :=
  ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (t : PhysicalTile 3 String),
    (R5StarConstruction.simulator code hcode hseed 0 []).seed position = some t →
    (R5StarConstruction.simulator code hcode hseed 0 []).seed (nbr position zp) = none →
    ∃ d, d ≠ zp ∧ (t d).isSome = true

/-- **The seed base, at every seed position** (root and other). -/
theorem base (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (hinOK : ∀ s, ¬ PortFace (tile s).val (input s)) (hgate : GateFaces)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role (certificate tile input))
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some (tileOf role)) :
    InitiallyOccupied (certificate tile input) code hcode hseed position role := by
  obtain ⟨label, hl⟩ := nonblank_pred tile input hin role
  unfold InitiallyOccupied
  by_cases hport : pred role = zp ∧ R5SeedRootedNative.portP label
  · obtain ⟨t, d, hd⟩ := role
    change d = zp ∧ _ at hport
    change t.val d = some label at hl
    obtain ⟨hz, hp⟩ := hport
    subst hz
    rcases (mem_predecessors tile input t zp).mp hd with ⟨s, rfl, hs⟩ | ⟨-, -, hEx⟩
    · exact absurd ⟨hs, label, hl, hp⟩ (hinOK s)
    · cases hn : (R5StarConstruction.simulator code hcode hseed 0 []).seed
          (nbr position zp) with
      | some n => exact ⟨n, hn⟩
      | none =>
        obtain ⟨d', hd', hs'⟩ := hgate code hcode hseed position t.val hvalue hn
        exact absurd ⟨⟨rfl, label, hl, hp⟩, d', hd', hs'⟩ hEx
  · exact R5StarOrientationSeed.occupied_of_input code hcode hseed position (tileOf role)
      (pred role) label hvalue hl hport

/-- **All six clauses of `PaperStatic.Valid`** for the cone certificate. -/
theorem valid (hlaw : ConeLaw tile input) (hzm : ZmClosed tile)
    (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (hinOK : ∀ s, ¬ PortFace (tile s).val (input s))
    (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ s,
      (tile s).val = ordinaryHead parity turn ∧ input s = zm)
    (hgate : GateFaces) :
    Valid (certificate tile input) where
  coverage := coverage tile input
  nonblank_pred := nonblank_pred tile input hin
  contact := contact tile input hlaw hzm
  head := head tile input hhead
  root_base := fun code hcode _ hseed position role _ hvalue =>
    base tile input hin hinOK hgate code hcode hseed position role hvalue
  other_base := fun code hcode _ hseed position role _ hvalue =>
    base tile input hin hinOK hgate code hcode hseed position role hvalue

/-- `ZmClosed` from the law of a cone source presenting each port label on `zp`: every
receiver of the label on `zm` bonds that source across a non-input face. -/
theorem zm_of_gateLaw (hlaw : ConeLaw tile input)
    (gate : Fin 4 → Src) (hgzp : ∀ k, (tile (gate k)).val zp =
      some (R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k)))
    (hgin : ∀ k, input (gate k) ≠ zp) : ZmClosed tile := by
  intro u hu l hl hp
  obtain ⟨k, rfl⟩ := hp
  have hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tile (gate k)).val u zp := by
    change 0 < R5Platform.glue.bond ((tile (gate k)).val zp) (u zp.opposite)
    rw [hgzp k, zp_opposite, hl]
    exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨_, rfl, rfl, by change (0 : ℕ) < 1; omega⟩
  rcases hlaw (gate k) u zp hu hpos with h | ⟨s', hs', -⟩
  · exact absurd h.symm (hgin k)
  · exact ⟨s', hs'⟩

end Cone

end Tile.Section4.Round3.R5StarOrientationCone

#print axioms Tile.Section4.Round3.R5StarOrientationCone.contact
#print axioms Tile.Section4.Round3.R5StarOrientationCone.coverage
#print axioms Tile.Section4.Round3.R5StarOrientationCone.base
#print axioms Tile.Section4.Round3.R5StarOrientationCone.valid
#print axioms Tile.Section4.Round3.R5StarOrientationCone.zm_of_gateLaw
