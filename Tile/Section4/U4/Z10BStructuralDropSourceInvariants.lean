/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralDrop
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


section

/-! Translation laws for the source DROP7 crossing invariant. They reduce
arbitrary station origins to fixed constructor pieces without expanding words. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)

/-- The source direction selector is unchanged by a common translation. -/
theorem toward_add (d a b : Pt) : toward (add d a) (add d b) = toward a b := by
  have h1 : d.1+b.1 = d.1+a.1+1 ↔ b.1=a.1+1 := by omega
  have h2 : d.1+b.1 = d.1+a.1-1 ↔ b.1=a.1-1 := by omega
  have h3 : d.2.1+b.2.1 = d.2.1+a.2.1+1 ↔ b.2.1=a.2.1+1 := by omega
  have h4 : d.2.1+b.2.1 = d.2.1+a.2.1-1 ↔ b.2.1=a.2.1-1 := by omega
  have h5 : d.2.2+b.2.2 = d.2.2+a.2.2+1 ↔ b.2.2=a.2.2+1 := by omega
  simp only [toward, add, h1, h2, h3, h4, h5]

/-- Manhattan distance is unchanged by the same translation. -/
theorem distance_add (d a b : Pt) : distance (add d a) (add d b) = distance a b := by
  simp [distance, add]

/-- Translate the row cut with the tiles; the seven-cell lift then commutes
with translation, including an arbitrary vertical component. -/
theorem lift_add (y : Int) (d a : Pt) :
    lift (d.2.1+y) (add d a) = add d (lift y a) := by
  have h : d.2.1+a.2.1 < d.2.1+y+13 ↔ a.2.1 < y+13 := by omega
  simp only [lift, add, h]
  split_ifs <;> simp [Int.add_assoc]

/-- Every valid source edge remains valid at an arbitrary translated origin. -/
theorem edgeOK_moved (y : Int) (d : Pt) (a b : TileAt) :
    EdgeOK (d.2.1+y) (moved d a) (moved d b) ↔ EdgeOK y a b := by
  have ha : (moved d a).1 = add d a.1 := by simp [moved, add, Int.add_comm]
  have hb : (moved d b).1 = add d b.1 := by simp [moved, add, Int.add_comm]
  simp only [EdgeOK, ha, hb, lift_add, distance_add, toward_add]
  simp [moved, add]

#print axioms toward_add
#print axioms distance_add
#print axioms lift_add
#print axioms edgeOK_moved
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Compositional source-chain laws used to assemble DROP7 station and reset
pieces. Parameters stay symbolic; no full writer path is expanded. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)

/-- The last original source tile after consuming a prefix. -/
def endpoint : Option TileAt → List TileAt → Option TileAt
  | p, [] => p
  | _, b :: bs => endpoint (some b) bs

/-- Source endpoints compose with list concatenation. -/
theorem endpoint_append (previous : Option TileAt) (as bs : List TileAt) :
    endpoint previous (as ++ bs) = endpoint (endpoint previous as) bs := by
  induction as generalizing previous with
  | nil => rfl
  | cons a as ih => exact ih (some a)

/-- Source endpoints commute with a tile transformation. -/
theorem endpoint_map (f : TileAt → TileAt) (previous : Option TileAt) (as : List TileAt) :
    endpoint (previous.map f) (as.map f) = (endpoint previous as).map f := by
  induction as generalizing previous with
  | nil => rfl
  | cons a as ih => exact ih (some a)

/-- An adjacent boundary can precede a valid piece without inspecting labels. -/
theorem chainOK_prepend_adjacent (y : Int) (a b : TileAt) (bs : List TileAt)
    (h : ChainOK y none (b :: bs))
    (hd : distance (lift y b.1) (lift y a.1) = 1) :
    ChainOK y (some a) (b :: bs) := ⟨Or.inl hd, h⟩

/-- Chain validity splits at a source-piece boundary with its actual last tile
as predecessor of the next piece. -/
theorem chainOK_append (y : Int) (previous : Option TileAt) (as bs : List TileAt) :
    ChainOK y previous (as ++ bs) ↔
      ChainOK y previous as ∧ ChainOK y (endpoint previous as) bs := by
  induction as generalizing previous with
  | nil => simp [ChainOK, endpoint]
  | cons a as ih =>
    cases previous <;> simp [ChainOK, endpoint, ih, and_assoc]

/-- Two valid pieces compose when their actual boundary tiles remain adjacent
under the lift. Empty pieces require no special source assumptions. -/
theorem chainOK_append_adjacent (y : Int) (as bs : List TileAt)
    (ha : ChainOK y none as) (hb : ChainOK y none bs)
    (hd : ∀ a b, endpoint none as = some a → bs.head? = some b →
      distance (lift y b.1) (lift y a.1) = 1) :
    ChainOK y none (as ++ bs) := by
  apply (chainOK_append y none as bs).mpr
  refine ⟨ha, ?_⟩
  cases he : endpoint none as with
  | none => exact hb
  | some a =>
    cases bs with
    | nil => trivial
    | cons b bs => exact chainOK_prepend_adjacent y a b bs hb (hd a b he rfl)

/-- Translating every piece and the row cut preserves the complete invariant. -/
theorem chainOK_moved (y : Int) (d : Pt) (previous : Option TileAt) (tiles : List TileAt) :
    ChainOK (d.2.1+y) (previous.map (moved d)) (tiles.map (moved d)) ↔
      ChainOK y previous tiles := by
  induction tiles generalizing previous with
  | nil => simp [ChainOK]
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b)
    | some a => exact and_congr (edgeOK_moved y d a b) (ih (some b))

/-- A uniform source prefix preserves the crossing wire on both endpoints. -/
theorem edgeOK_relabel (tag : String) (y : Int) (a b : TileAt)
    (h : EdgeOK y a b) : EdgeOK y (relabel tag a) (relabel tag b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨prefixLabel tag g, by simp [relabel, ha], by simp [relabel, hb], hz⟩

/-- Uniform prefixing preserves an ordered source chain. -/
theorem chainOK_relabel (tag : String) (y : Int) (previous : Option TileAt)
    (tiles : List TileAt) (h : ChainOK y previous tiles) :
    ChainOK y (previous.map (relabel tag)) (tiles.map (relabel tag)) := by
  induction tiles generalizing previous with
  | nil => trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b) h
    | some a => exact ⟨edgeOK_relabel tag y a b h.1, ih (some b) h.2⟩

/-- The launch-preserving DRP7 rename is applied to both sides of every source
wire, so it also preserves crossing validity. -/
theorem edgeOK_relabel7 (launch : String) (y : Int) (a b : TileAt)
    (h : EdgeOK y a b) : EdgeOK y (relabel7 launch a) (relabel7 launch b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · exact Or.inl h
  · refine Or.inr ⟨if g=launch then g else prefixLabel "DRP7" g, ?_, ?_, hz⟩
    · simp [relabel7, ha]
    · simp [relabel7, hb]

/-- Lift DRP7 source renaming from one wire to the ordered chain. -/
theorem chainOK_relabel7 (launch : String) (y : Int) (previous : Option TileAt)
    (tiles : List TileAt) (h : ChainOK y previous tiles) :
    ChainOK y (previous.map (relabel7 launch)) (tiles.map (relabel7 launch)) := by
  induction tiles generalizing previous with
  | nil => trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b) h
    | some a => exact ⟨edgeOK_relabel7 launch y a b h.1, ih (some b) h.2⟩

#print axioms chainOK_append
#print axioms chainOK_moved
#print axioms chainOK_relabel7
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Local source-piece crossing checks for DROP7. The bit branch is the DRP
identity writer's two source constructors; no control-state or stock is indexed.
Whole words will be assembled by list induction and translation. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralNativeReturn (toward)

/-- Edge validity is decidable by reading the unique possible source wire;
there is no search through the unbounded String label type. -/
instance edgeOKDecidable (y : Int) (a b : TileAt) : Decidable (EdgeOK y a b) := by
  unfold EdgeOK
  let decCross : Decidable (∃ g : String,
      a.2 (toward a.1 b.1) = some g ∧ b.2 (toward b.1 a.1) = some g ∧
      ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7) := by
    cases hg : a.2 (toward a.1 b.1) with
    | none => exact isFalse (by rintro ⟨g, h, _⟩; simp [hg] at h)
    | some g =>
      by_cases h : b.2 (toward b.1 a.1) = some g ∧
          ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7
      · exact isTrue ⟨g, rfl, h⟩
      · exact isFalse (by
          rintro ⟨g', he, hb, hz⟩
          have hgg : g = g' := by simpa [hg] using he
          subst g'
          exact h ⟨hb, hz⟩)
  exact @instDecidableOr _ _ inferInstance decCross
/-- The chain decision follows source order and calls only the local edge
criterion; it does not construct a family or enumerate physical stock. -/
instance chainOKDecidable (y : Int) (previous : Option TileAt) (tiles : List TileAt) :
    Decidable (ChainOK y previous tiles) := by
  induction tiles generalizing previous with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b)
    | some a => exact @instDecidableAnd _ _ (edgeOKDecidable y a b) (ih (some b))

set_option maxHeartbeats 800000 in
/-- The local even identity station respects every shear crossing for either
read bit. This checks the bounded source path, before translation or keying. -/
theorem station_chain (b : Bool) : ChainOK 0 none (stationPiece false b) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 800000 in
/-- Each bounded reset source path satisfies the same crossing criterion.
The bridge phase is included here only as a source geometry lemma; DROP7's
routeRaw never selects it. -/
theorem reset_piece_chain (ph : Tile.Section4.Round3.Q6StructuralProbeResetLN.Phase) :
    ChainOK 0 none (resetPiece false ph) := by
  cases ph <;> decide +kernel

#print edgeOKDecidable
#print axioms edgeOKDecidable
#print axioms chainOKDecidable
#print axioms station_chain
#print axioms reset_piece_chain
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Source-piece interface positions for compositional DROP7 success. These
are local role geometry; translations and arbitrary word lengths are symbolic
in the composition layer. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralProbeResetLN (Phase)
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt)

/-- Both bit stations begin with the same LU position. -/
theorem station_head_position (b : Bool) :
    ((stationPiece false b).head?).map Prod.fst = some (-1,1,1) := by
  cases b <;> decide +kernel

/-- Both bit stations end with the decision fork at the same local position. -/
theorem station_endpoint_position (b : Bool) :
    (endpoint none (stationPiece false b)).map Prod.fst = some (31,1,0) := by
  cases b <;> decide +kernel

/-- First source position in each reset phase. -/
def resetFirst : Phase → Pt
  | .tail | .bridge => (0,2,0)
  | .lowerFirst | .lowerMiddle => (0,8,4)
  | .west => (-2,8,5)
  | .head => (0,8,6)

/-- Last source position in each reset phase, before any face patch. -/
def resetLast : Phase → Pt
  | .tail => (1,8,5)
  | .lowerFirst | .lowerMiddle => (-1,8,5)
  | .west => (-31,8,5)
  | .head => (0,18,0)
  | .bridge => (0,4,0)

/-- Source phase entry positions, including the complete head path. -/
theorem reset_head_position (ph : Phase) :
    ((resetPiece false ph).head?).map Prod.fst = some (resetFirst ph) := by
  cases ph <;> decide +kernel

/-- Source phase endpoints used to join the repeating route pieces. -/
theorem reset_endpoint_position (ph : Phase) :
    (endpoint none (resetPiece false ph)).map Prod.fst = some (resetLast ph) := by
  cases ph <;> decide +kernel

#print axioms station_head_position
#print axioms station_endpoint_position
#print axioms reset_head_position
#print axioms reset_endpoint_position
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Indexed view of the same source ChainOK predicate, used for zipIdx's first
and last source-face patches. Quantification remains over source positions. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

theorem chainOK_tail (y : Int) (xs : List TileAt) (h : ChainOK y none xs) :
    ChainOK y none xs.tail := by
  cases xs with
  | nil => trivial
  | cons a as =>
    cases as with
    | nil => trivial
    | cons b bs => exact h.2

/-- A valid source chain supplies its consecutive edge at every symbolic index. -/
theorem chainOK_getEdge (y : Int) (xs : List TileAt) (h : ChainOK y none xs)
    (i : Nat) (hi : i+1 < xs.length) :
    EdgeOK y xs[i] xs[i+1] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases as with
      | nil => simp at hi
      | cons b bs => exact h.1
    | succ i =>
      have ht := chainOK_tail y (a :: as) h
      simpa only [List.getElem_cons_succ] using ih ht i (by simpa using hi)

/-- Conversely, symbolic consecutive-edge contracts establish the whole chain. -/
theorem chainOK_of_getEdge (y : Int) (xs : List TileAt)
    (h : ∀ i, (hi : i+1 < xs.length) → EdgeOK y xs[i] xs[i+1]) :
    ChainOK y none xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      refine ⟨h 0 (by simp), ?_⟩
      apply ih
      intro i hi
      convert h (i+1) (by simpa using hi) using 1 <;>
        simp [List.getElem_cons_succ, Nat.add_assoc]

#print axioms chainOK_getEdge
#print axioms chainOK_of_getEdge
end Tile.Section4.U4.Z10BStructuralDrop
end
