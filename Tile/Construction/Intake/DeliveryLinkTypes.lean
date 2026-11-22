/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Platform.Glue
public import Tile.Construction.Passes.Out.OutgoingDispatch
public import Tile.Construction.Family.OwnedFrameTurn
public import Tile.Construction.Frames.Frozen
public import Tile.Geometry.QuarterTurn
public import Tile.ATAM.Glue
public import Tile.ATAM.TileType

@[expose] public section

/-!
# Positive links, linked lists and serial chains of moves

The link vocabulary of `Tile.Construction.Intake.DeliveryLinks` (`Move`, `SLink`, `Linked`, `Serial`
and their lemmas, `place_step`, `frame_sLink`), moved out under the same namespace (same full names)
so that its users need not import the simulator. `sLink_of_port` closes the glue strength by
`Nat.zero_lt_one` (the proof of `Tile.Construction.Platform.Platform.glue_positive`) instead of
citing it.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

/-- A positioned tile of a delivery list. -/
abbrev Move := Position 3 × TileType 3 (GluePort String)

/-- **A positive link**: `a` is on face `e` of `b` and the two facing faces carry one label
(every label of the repaired glue has positive strength). -/
def SLink (a b : Move) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw b.2 a.2 e

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

/-- Every entry links to an earlier entry or to a context entry. -/
def Linked (ctx : Move → Prop) (l : List Move) : Prop :=
  ∀ i : Fin l.length, (∃ j : Fin l.length, j.val < i.val ∧ SLink (l.get j) (l.get i)) ∨
    ∃ a, ctx a ∧ SLink a (l.get i)

/-- **Composition**: a linked first part, then a part linked to the context or to the first
part. -/
theorem Linked.append {ctx : Move → Prop} {l₁ l₂ : List Move} (h₁ : Linked ctx l₁)
    (h₂ : Linked (fun a => ctx a ∨ a ∈ l₁) l₂) : Linked ctx (l₁ ++ l₂) := by
  intro i
  by_cases hi : i.val < l₁.length
  · have hget : (l₁ ++ l₂).get i = l₁.get ⟨i.val, hi⟩ := by
      simp only [List.get_eq_getElem]; exact List.getElem_append_left hi
    rcases h₁ ⟨i.val, hi⟩ with ⟨j, hj, hl⟩ | ⟨a, ha, hl⟩
    · left
      refine ⟨⟨j.val, by rw [List.length_append]; omega⟩, hj, ?_⟩
      have hgj : (l₁ ++ l₂).get ⟨j.val, by rw [List.length_append]; omega⟩ = l₁.get j := by
        simp only [List.get_eq_getElem]; exact List.getElem_append_left j.isLt
      rw [hget, hgj]; exact hl
    · right; exact ⟨a, ha, by rw [hget]; exact hl⟩
  · have hk : i.val - l₁.length < l₂.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hget : (l₁ ++ l₂).get i = l₂.get ⟨i.val - l₁.length, hk⟩ := by
      simp only [List.get_eq_getElem]; exact List.getElem_append_right (by omega)
    rcases h₂ ⟨i.val - l₁.length, hk⟩ with ⟨j, hj, hl⟩ | ⟨a, ha | ha, hl⟩
    · left
      refine ⟨⟨j.val + l₁.length, by rw [List.length_append]; omega⟩, by simp only at hj ⊢; omega,
          ?_⟩
      have hgj : (l₁ ++ l₂).get ⟨j.val + l₁.length, by rw [List.length_append]; omega⟩ =
          l₂.get j := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget, hgj]; exact hl
    · right; exact ⟨a, ha, by rw [hget]; exact hl⟩
    · left
      obtain ⟨k, hk', hka⟩ := List.getElem_of_mem ha
      refine ⟨⟨k, by rw [List.length_append]; omega⟩, by simp only; omega, ?_⟩
      have hgk : (l₁ ++ l₂).get ⟨k, by rw [List.length_append]; omega⟩ = a := by
        simp only [List.get_eq_getElem]; rw [List.getElem_append_left hk']; exact hka
      rw [hget, hgk]; exact hl

/-- A serial chain: every entry links to the one before it. -/
def Serial (l : List Move) : Prop :=
  ∀ (i : Nat) (h : i + 1 < l.length), SLink (l[i]'(by omega)) (l[i + 1]'h)

theorem linked_of_serial {ctx : Move → Prop} {l : List Move} (hs : Serial l)
    (hfirst : ∀ h : 0 < l.length, ∃ a, ctx a ∧ SLink a (l[0]'h)) : Linked ctx l := by
  intro i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => right; exact hfirst hk
  | succ k =>
    left
    exact ⟨⟨k, by omega⟩, by simp, hs k hk⟩

theorem serial_nil : Serial [] := fun _ h => absurd h (by simp)

theorem serial_singleton (a : Move) : Serial [a] := fun _ h => absurd h (by simp)

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

/-- A serial chain stays serial under `take`. -/
theorem Serial.take {l : List Move} (h : Serial l) (k : Nat) : Serial (l.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact h i (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks
