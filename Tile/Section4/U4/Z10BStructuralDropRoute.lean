/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralDropSourceInvariants
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


section

/-! Assemble the actual DRP station portion of passTiles by word induction.
The helper below is its existing source flatMap body, with symbolic origin and
index; it introduces no new station grammar or physical stock. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- Exactly one translated/relabelled summand of passTiles. -/
def stationBlock (ox y : Int) (i : Nat) (b : Bool) : List TileAt :=
  (stationPiece false b).map fun t => relabel "DRP" (moved (ox+32*(i:Int),y,0) t)

/-- The source station invariant survives its actual position and namespace. -/
theorem stationBlock_chain (ox y : Int) (i : Nat) (b : Bool) :
    ChainOK y none (stationBlock ox y i b) := by
  have hm := (chainOK_moved 0 (ox+32*(i:Int),y,0) none (stationPiece false b)).mpr
    (station_chain b)
  have hr := chainOK_relabel "DRP" y none
    ((stationPiece false b).map (moved (ox+32*(i:Int),y,0))) (by simpa using hm)
  simpa [stationBlock, List.map_map, Function.comp_def] using hr

/-- Physical entry position of a translated source station. -/
theorem stationBlock_head (ox y : Int) (i : Nat) (b : Bool) :
    (stationBlock ox y i b).head?.map Prod.fst = some (ox+32*(i:Int)-1,y+1,1) := by
  have h := station_head_position b
  cases hh : (stationPiece false b).head? with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = (-1,1,1) := by simpa [hh] using h
    simp [stationBlock, List.head?_map, hh, relabel, moved, ht, add, Int.add_comm]
    omega

/-- Physical exit position of a translated source station. -/
theorem stationBlock_endpoint (ox y : Int) (i : Nat) (b : Bool) :
    (endpoint none (stationBlock ox y i b)).map Prod.fst =
      some (ox+32*(i:Int)+31,y+1,0) := by
  have h := station_endpoint_position b
  have he := endpoint_map
    (fun t => relabel "DRP" (moved (ox+32*(i:Int),y,0) t)) none (stationPiece false b)
  change endpoint none (stationBlock ox y i b) = _ at he
  rw [he]
  cases hh : endpoint none (stationPiece false b) with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = (31,1,0) := by simpa [hh] using h
    simp [relabel, moved, ht, add, Int.add_comm]

#print axioms stationBlock_chain
#print axioms stationBlock_head
#print axioms stationBlock_endpoint
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Symbolic word induction for the station prefix of the actual DROP7
renderer. The starting ordinal is generalized solely to expose zipIdx recursion. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- The existing passTiles station flatMap with a generalized starting ordinal. -/
def sourceStations (bits : List Bool) (ox y : Int) (start : Nat) : List TileAt :=
  (bits.zipIdx start).flatMap fun bi => stationBlock ox y bi.2 bi.1

theorem sourceStations_cons (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    sourceStations (b :: bs) ox y start =
      stationBlock ox y start b ++ sourceStations bs ox y (start+1) := rfl

/-- A nonempty station run enters at its first source station's LU. -/
theorem sourceStations_head (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    (sourceStations (b :: bs) ox y start).head?.map Prod.fst =
      some (ox+32*(start:Int)-1,y+1,1) := by
  rw [sourceStations_cons, List.head?_append]
  have h := stationBlock_head ox y start b
  cases hh : (stationBlock ox y start b).head? with
  | none => simp [hh] at h
  | some t => simpa [hh] using h

/-- Every input word gives a valid source station run. Only the two local bit
constructors were checked; all lengths, ordinals and origins remain symbolic. -/
theorem sourceStations_chain (bits : List Bool) (ox y : Int) (start : Nat) :
    ChainOK y none (sourceStations bits ox y start) := by
  induction bits generalizing start with
  | nil => trivial
  | cons b bs ih =>
    rw [sourceStations_cons]
    apply chainOK_append_adjacent y _ _ (stationBlock_chain ox y start b) (ih (start+1))
    intro a c ha hc
    have haPos : a.1 = (ox+32*(start:Int)+31,y+1,0) := by
      have h := stationBlock_endpoint ox y start b
      simpa [ha] using h
    cases bs with
    | nil => simp [sourceStations] at hc
    | cons b' bs =>
      have hcPos : c.1 = (ox+32*((start+1:Nat):Int)-1,y+1,1) := by
        have h := sourceStations_head b' bs ox y (start+1)
        simpa [hc] using h
      have hy : y+1 < y+13 := by omega
      simp [lift, distance, haPos, hcPos, hy]
      ring

/-- A nonempty input has a nonempty source station prefix. -/
theorem sourceStations_nonempty (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    sourceStations (b :: bs) ox y start ≠ [] := by
  intro h
  have hh := sourceStations_head b bs ox y start
  simp [h] at hh

/-- A nonempty station run ends at the last source fork, at exactly the x
coordinate used by routeRaw's initial tail. -/
theorem sourceStations_endpoint (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    (endpoint none (sourceStations (b :: bs) ox y start)).map Prod.fst =
      some (ox+32*((start+bs.length+1:Nat):Int)-1,y+1,0) := by
  induction bs generalizing b start with
  | nil =>
    simp only [sourceStations_cons, sourceStations, List.zipIdx_nil, List.flatMap_nil,
      List.append_nil]
    have h := stationBlock_endpoint ox y start b
    convert h using 1 <;> simp <;> congr 1 <;> push_cast <;> ring
  | cons b' bs ih =>
    rw [sourceStations_cons, endpoint_append]
    have hn := sourceStations_nonempty b' bs ox y (start+1)
    have he : endpoint (endpoint none (stationBlock ox y start b))
        (sourceStations (b' :: bs) ox y (start+1)) =
        endpoint none (sourceStations (b' :: bs) ox y (start+1)) := by
      cases hs : sourceStations (b' :: bs) ox y (start+1) with
      | nil => exact False.elim (hn hs)
      | cons t ts => rfl
    rw [he]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih b' (start+1)

#print axioms sourceStations_chain
#print axioms sourceStations_endpoint
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! The two repeated local blocks in routeRaw, with their source fork included.
No word length is instantiated; all later uses transport these local blocks. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- Initial continue-tail and its first reset fork, as used in routeRaw. -/
def tailBlock : List TileAt := resetPiece false .tail ++ [resetFork false true]

/-- One westward lower-reset iteration, including the fork32 columns west. -/
def lowerBlock (first : Bool) : List TileAt :=
  resetPiece false (if first then .lowerFirst else .lowerMiddle) ++
    resetPiece false .west ++ [moved (-32,0,0) (resetFork false false)]

theorem tailBlock_chain : ChainOK 0 none tailBlock := by decide +kernel

theorem lowerBlock_chain (first : Bool) : ChainOK 0 none (lowerBlock first) := by
  cases first <;> decide +kernel

theorem tailBlock_head : tailBlock.head?.map Prod.fst = some (0,2,0) := by decide +kernel

theorem tailBlock_endpoint : (endpoint none tailBlock).map Prod.fst = some (0,8,5) := by
  decide +kernel

theorem lowerBlock_head (first : Bool) :
    (lowerBlock first).head?.map Prod.fst = some (0,8,4) := by
  cases first <;> decide +kernel

theorem lowerBlock_endpoint (first : Bool) :
    (endpoint none (lowerBlock first)).map Prod.fst = some (-32,8,5) := by
  cases first <;> decide +kernel

#print axioms tailBlock_chain
#print axioms lowerBlock_chain
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Arbitrary-length westward reset iteration. Selection of the first/middle
constructor stays a symbolic function; both have the same interface geometry. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt)

/-- A source-piece head position transported by the existing moved operation. -/
theorem head_position_moved (xs : List TileAt) (p d : Pt)
    (h : xs.head?.map Prod.fst = some p) :
    (xs.map (moved d)).head?.map Prod.fst = some (add p d) := by
  cases hh : xs.head? with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = p := by simpa [hh] using h
    simp [List.head?_map, hh, moved, ht]

/-- A source-piece endpoint transported by the existing moved operation. -/
theorem endpoint_position_moved (xs : List TileAt) (p d : Pt)
    (h : (endpoint none xs).map Prod.fst = some p) :
    (endpoint none (xs.map (moved d))).map Prod.fst = some (add p d) := by
  have he := endpoint_map (moved d) none xs
  change endpoint none (xs.map (moved d)) = _ at he
  rw [he]
  cases hh : endpoint none xs with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = p := by simpa [hh] using h
    simp [moved, ht]

/-- The source lower-reset block placed at the j-th westward iteration. -/
def lowerAt (pick : Nat → Bool) (ox y : Int) (j : Nat) : List TileAt :=
  (lowerBlock (pick j)).map (moved (ox-1+32*(j:Int),y,0))

theorem lowerAt_chain (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    ChainOK y none (lowerAt pick ox y j) := by
  simpa [lowerAt] using (chainOK_moved 0 (ox-1+32*(j:Int),y,0) none
    (lowerBlock (pick j))).mpr (lowerBlock_chain (pick j))

theorem lowerAt_head (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    (lowerAt pick ox y j).head?.map Prod.fst = some (ox-1+32*(j:Int),y+8,4) := by
  simpa [lowerAt, add, Int.add_comm] using head_position_moved
    (lowerBlock (pick j)) (0,8,4) (ox-1+32*(j:Int),y,0) (lowerBlock_head (pick j))

theorem lowerAt_endpoint (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    (endpoint none (lowerAt pick ox y j)).map Prod.fst =
      some (ox-1+32*(j:Int)-32,y+8,5) := by
  have h := endpoint_position_moved (lowerBlock (pick j)) (-32,8,5)
    (ox-1+32*(j:Int),y,0) (lowerBlock_endpoint (pick j))
  convert h using 1 <;> simp [lowerAt, add, Int.add_comm] <;> congr 1 <;> omega

/-- Exactly the source descending-ordinal traversal, retaining symbolic n. -/
def lowerRun (pick : Nat → Bool) (ox y : Int) (n : Nat) : List TileAt :=
  (List.range n).reverse.flatMap fun k => lowerAt pick ox y (k+1)

theorem lowerRun_succ (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    lowerRun pick ox y (n+1) = lowerAt pick ox y (n+1) ++ lowerRun pick ox y n := by
  simp [lowerRun, List.range_succ, List.reverse_append]

theorem lowerRun_head (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    (lowerRun pick ox y (n+1)).head?.map Prod.fst =
      some (ox-1+32*((n+1:Nat):Int),y+8,4) := by
  rw [lowerRun_succ, List.head?_append]
  have h := lowerAt_head pick ox y (n+1)
  cases hh : (lowerAt pick ox y (n+1)).head? with
  | none => simp [hh] at h
  | some t => simpa [hh] using h

/-- On a nonempty source list, its final tile is independent of the incoming
predecessor used while traversing it. -/
theorem endpoint_nonempty (previous : Option TileAt) (xs : List TileAt) (h : xs ≠ []) :
    endpoint previous xs = endpoint none xs := by
  cases xs with
  | nil => contradiction
  | cons a as => rfl

theorem lowerRun_nonempty (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    lowerRun pick ox y (n+1) ≠ [] := by
  intro h
  have hh := lowerRun_head pick ox y n
  simp [h] at hh

/-- Every nonempty westward reset run ends at the fixed head fork. -/
theorem lowerRun_endpoint (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    (endpoint none (lowerRun pick ox y (n+1))).map Prod.fst = some (ox-1,y+8,5) := by
  induction n with
  | zero =>
    rw [lowerRun_succ, endpoint_append]
    simpa [lowerRun, endpoint] using lowerAt_endpoint pick ox y 1
  | succ n ih =>
    rw [lowerRun_succ, endpoint_append,
      endpoint_nonempty _ _ (lowerRun_nonempty pick ox y n)]
    exact ih

/-- The repeating reset part is a valid source chain for every length and
first/middle role selection. Its block boundaries remain unit steps after lift. -/
theorem lowerRun_chain (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    ChainOK y none (lowerRun pick ox y n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [lowerRun_succ]
    apply chainOK_append_adjacent y _ _ (lowerAt_chain pick ox y (n+1)) ih
    intro a b ha hb
    have haPos : a.1 = (ox-1+32*((n+1:Nat):Int)-32,y+8,5) := by
      simpa [ha] using lowerAt_endpoint pick ox y (n+1)
    cases n with
    | zero => simp [lowerRun] at hb
    | succ n =>
      have hbPos : b.1 = (ox-1+32*((n+1:Nat):Int),y+8,4) := by
        simpa [hb] using lowerRun_head pick ox y n
      have hy : y+8 < y+13 := by omega
      simp [lift, distance, haPos, hbPos, hy]
      ring

#print axioms lowerRun_chain
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Source reset-route assembly from its initial tail, descending lower blocks,
and final head. All lengths and origins remain symbolic. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- Source prefix before the final head path. -/
def routePrefix (ox y : Int) (n : Nat) : List TileAt :=
  tailBlock.map (moved (ox+32*(n:Int)-1,y,0)) ++
    lowerRun (fun j => decide (j=n)) ox y n

/-- The decomposition is the actual routeRaw constructor, including its
first/middle phase selection and westward fork translation. -/
theorem routeRaw_eq (ox y : Int) (n : Nat) :
    routeRaw false ox y n = routePrefix ox y n ++
      (resetPiece false .head).map (moved (ox-1,y,0)) := by
  simp [routeRaw, routePrefix, tailBlock, lowerRun, lowerAt, lowerBlock,
    List.map_append, moved, add, sub_eq_add_neg, Int.add_assoc, Int.add_comm,
    Int.add_left_comm]

/-- Initial tail and arbitrary lower-run join by a unit vertical source step. -/
theorem routePrefix_chain (ox y : Int) (n : Nat) : ChainOK y none (routePrefix ox y n) := by
  have ht : ChainOK y none (tailBlock.map (moved (ox+32*(n:Int)-1,y,0))) := by
    simpa using (chainOK_moved 0 (ox+32*(n:Int)-1,y,0) none tailBlock).mpr tailBlock_chain
  apply chainOK_append_adjacent y _ _ ht (lowerRun_chain _ ox y n)
  intro a b ha hb
  have haPos : a.1 = (ox+32*(n:Int)-1,y+8,5) := by
    have h := endpoint_position_moved tailBlock (0,8,5)
      (ox+32*(n:Int)-1,y,0) tailBlock_endpoint
    simpa [ha, add, Int.add_comm] using h
  cases n with
  | zero => simp [lowerRun] at hb
  | succ n =>
    have hbPos : b.1 = (ox-1+32*((n+1:Nat):Int),y+8,4) := by
      simpa [hb] using lowerRun_head (fun j => decide (j=n+1)) ox y n
    have hy : y+8 < y+13 := by omega
    simp [lift, distance, haPos, hbPos, hy]
    ring

/-- The complete reset prefix ends at the head fork even at length zero. -/
theorem routePrefix_endpoint (ox y : Int) (n : Nat) :
    (endpoint none (routePrefix ox y n)).map Prod.fst = some (ox-1,y+8,5) := by
  unfold routePrefix
  rw [endpoint_append]
  cases n with
  | zero =>
    have h := endpoint_position_moved tailBlock (0,8,5) (ox-1,y,0) tailBlock_endpoint
    simpa [lowerRun, endpoint, add, Int.add_comm] using h
  | succ n =>
    rw [endpoint_nonempty _ _ (lowerRun_nonempty _ ox y n)]
    exact lowerRun_endpoint _ ox y n

/-- Raw reset route succeeds locally for every word length; namespace keying
and endpoint face patches are handled by the next layer. -/
theorem routeRaw_chain (ox y : Int) (n : Nat) : ChainOK y none (routeRaw false ox y n) := by
  rw [routeRaw_eq]
  have hh : ChainOK y none ((resetPiece false .head).map (moved (ox-1,y,0))) := by
    simpa using (chainOK_moved 0 (ox-1,y,0) none (resetPiece false .head)).mpr
      (reset_piece_chain .head)
  apply chainOK_append_adjacent y _ _ (routePrefix_chain ox y n) hh
  intro a b ha hb
  have haPos : a.1 = (ox-1,y+8,5) := by simpa [ha] using routePrefix_endpoint ox y n
  have hbPos : b.1 = (ox-1,y+8,6) := by
    have h := head_position_moved (resetPiece false .head) (0,8,6)
      (ox-1,y,0) (reset_head_position .head)
    simpa [hb, resetFirst, add, Int.add_comm] using h
  have hy : y+8 < y+13 := by omega
  simp [lift, distance, haPos, hbPos, hy]

#print axioms routeRaw_eq
#print axioms routePrefix_chain
#print axioms routeRaw_chain
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! The endpoint edges touched by keyedRoute remain geometrically adjacent.
Consequently their face patches cannot enter the shear crossing branch. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- The source tail alone supplies at least two route cells. -/
theorem routeRaw_length_two (ox y : Int) (n : Nat) : 2 ≤ (routeRaw false ox y n).length := by
  have ht : 2 ≤ (resetPiece false .tail).length := by decide +kernel
  simp only [routeRaw, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- The first source edge rises within the lower lifted band. -/
theorem routeRaw_first_edge (ox y : Int) (n : Nat) :
    distance (lift y ((routeRaw false ox y n)[1]'(by have := routeRaw_length_two ox y n; omega)).1)
      (lift y ((routeRaw false ox y n)[0]'(by have := routeRaw_length_two ox y n; omega)).1) = 1 := by
  change distance (lift y (add (0,2,1) (ox+32*(n:Int)-1,y,0)))
    (lift y (add (0,2,0) (ox+32*(n:Int)-1,y,0))) = 1
  have hy : 2+y < y+13 := by omega
  simp [add, lift, distance, hy]

/-- Last cell of the head, observed as the first cell of the reversed route. -/
theorem routeRaw_reverse_first (ox y : Int) (n : Nat) :
    ((routeRaw false ox y n).reverse[0]'(by simp; have := routeRaw_length_two ox y n; omega)).1 =
      (ox-1,y+18,0) := by
  simp only [routeRaw_eq, List.reverse_append]
  change (add (0,18,0) (ox-1,y,0)) = _
  simp [add, Int.add_comm]

/-- Penultimate head cell, also inside the upper unsheared band. -/
theorem routeRaw_reverse_second (ox y : Int) (n : Nat) :
    ((routeRaw false ox y n).reverse[1]'(by simp; have := routeRaw_length_two ox y n; omega)).1 =
      (ox-1,y+18,-1) := by
  simp only [routeRaw_eq, List.reverse_append]
  change (add (0,18,-1) (ox-1,y,0)) = _
  simp [add, Int.add_comm]

/-- The last source edge stays adjacent after lifting, so its outward launch
patch does not affect shear totality. -/
theorem routeRaw_last_edge (ox y : Int) (n : Nat) :
    distance (lift y ((routeRaw false ox y n)[(routeRaw false ox y n).length-1]'(by
      have := routeRaw_length_two ox y n; omega)).1)
      (lift y ((routeRaw false ox y n)[(routeRaw false ox y n).length-2]'(by
      have := routeRaw_length_two ox y n; omega)).1) = 1 := by
  have h0 := routeRaw_reverse_first ox y n
  have h1 := routeRaw_reverse_second ox y n
  rw [List.getElem_reverse] at h0 h1
  simp only [Nat.sub_zero, Nat.sub_sub, Nat.reduceAdd] at h0 h1
  have hy : ¬ y+18 < y+13 := by omega
  simp [h0, h1, lift, distance, hy]

#print axioms routeRaw_first_edge
#print axioms routeRaw_last_edge
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Exact zipIdx keying from keyedRoute. Interior faces receive one uniform
namespace map; first and last patches touch only edges already proved adjacent. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralProbeReader (paritySpell)

/-- The existing keyedRoute per-occurrence operation, exposed for its proof. -/
def keyedAt (p : Bool) (launch : String) (len i : Nat) (t : TileAt) : TileAt :=
  let keyed : TileAt := (t.1,fun e => (t.2 e).map (fun l => l ++ "#DRP.PFX"))
  let first := if i=0 then withFace keyed ym
    (some ("c43-r1-reset-start[" ++ paritySpell p ++ ",DRP.PFX]")) else keyed
  let last := if i+1=len then withFace first zp none else first
  let named := relabel "DRP" last
  if i+1=len then withFace named zp (some launch) else named

theorem keyedRoute_eq (p : Bool) (ox y : Int) (n : Nat) (launch : String) :
    keyedRoute p ox y n launch = (routeRaw p ox y n).zipIdx.map fun ti =>
      keyedAt p launch (routeRaw p ox y n).length ti.2 ti.1 := rfl

/-- Keying and endpoint face patches never move a source occurrence. -/
theorem keyedAt_position (p : Bool) (launch : String) (len i : Nat) (t : TileAt) :
    (keyedAt p launch len i t).1 = t.1 := by
  unfold keyedAt
  split_ifs <;> rfl

/-- Away from endpoint indices, keying is one common map on every face. -/
theorem keyedAt_interior (p : Bool) (launch : String) (len i : Nat) (t : TileAt)
    (hi : i ≠ 0) (hl : i+1 ≠ len) (e : Direction 3) :
    (keyedAt p launch len i t).2 e =
      (t.2 e).map (fun l => prefixLabel "DRP" (l ++ "#DRP.PFX")) := by
  simp [keyedAt, hi, hl, relabel, Option.map_map, Function.comp_def]

/-- A crossing between two interior occurrences retains its common source
wire after the actual namespace map. -/
theorem keyedAt_edge (p : Bool) (launch : String) (len i : Nat) (y : Int) (a b : TileAt)
    (hi : i ≠ 0) (hl : i+1 < len) (hlast : i+2 ≠ len) (h : EdgeOK y a b) :
    EdgeOK y (keyedAt p launch len i a) (keyedAt p launch len (i+1) b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · apply Or.inl
    simpa only [keyedAt_position] using h
  · refine Or.inr ⟨prefixLabel "DRP" (g ++ "#DRP.PFX"), ?_, ?_, ?_⟩
    · rw [keyedAt_position, keyedAt_position, keyedAt_interior _ _ _ _ _ hi (by omega)]
      simp [ha]
    · rw [keyedAt_position, keyedAt_position, keyedAt_interior _ _ _ _ _ (by omega) (by omega)]
      simp [hb]
    · simpa only [keyedAt_position] using hz

/-- Exact keyed route preserves ChainOK for arbitrary length, origin and public
launch. Endpoint changes use geometric adjacency; all other edges use the
uniform source label map. -/
theorem keyedRoute_chain (ox y : Int) (n : Nat) (launch : String) :
    ChainOK y none (keyedRoute false ox y n launch) := by
  rw [keyedRoute_eq]
  apply chainOK_of_getEdge
  intro i hi
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hz : i=0
  · subst i
    apply Or.inl
    simpa only [keyedAt_position] using routeRaw_first_edge ox y n
  · by_cases he : i+2 = (routeRaw false ox y n).length
    · apply Or.inl
      simp only [keyedAt_position]
      have h0 : i = (routeRaw false ox y n).length-2 := by omega
      have h1 : i+1 = (routeRaw false ox y n).length-1 := by omega
      simpa only [← h1, ← h0] using routeRaw_last_edge ox y n
    · exact keyedAt_edge false launch _ i y _ _ hz hi he
        (chainOK_getEdge y _ (routeRaw_chain ox y n) i hi)

#print axioms keyedRoute_chain
end Tile.Section4.U4.Z10BStructuralDrop
end

section

/-! Totality of the actual DROP7 source renderer for every input word, origin
and launch. All Option failure branches are excluded by source constructor
contracts, before any concrete Family is formed. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource

/-- Raw source route starts immediately north of the last station fork. -/
theorem routeRaw_head (ox y : Int) (n : Nat) :
    (routeRaw false ox y n).head?.map Prod.fst = some (ox+32*(n:Int)-1,y+2,0) := by
  change some (add (0,2,0) (ox+32*(n:Int)-1,y,0)) = _
  simp [add, Int.add_comm]

/-- The exact first indexed face patch leaves the route entry position intact. -/
theorem keyedRoute_head (ox y : Int) (n : Nat) (launch : String) :
    (keyedRoute false ox y n launch).head?.map Prod.fst = some (ox+32*(n:Int)-1,y+2,0) := by
  rw [keyedRoute_eq]
  have h := routeRaw_head ox y n
  cases hh : routeRaw false ox y n with
  | nil => simp [hh] at h
  | cons a as =>
    simpa only [List.zipIdx_cons, List.map_cons, List.head?_cons, Option.map_some,
      keyedAt_position, hh] using h

/-- Existing passTiles is exactly its station prefix followed by keyedRoute. -/
theorem passTiles_eq (bits : List Bool) (ox y : Int) (launch : String) :
    passTiles bits ox y launch = sourceStations bits ox y 0 ++
      keyedRoute false ox y bits.length launch := rfl

/-- Source chain validity for every input word, including the empty word's
standalone reset route. No success assumption occurs in this theorem. -/
theorem passTiles_chain (bits : List Bool) (ox y : Int) (launch : String) :
    ChainOK y none (passTiles bits ox y launch) := by
  rw [passTiles_eq]
  apply chainOK_append_adjacent y _ _ (sourceStations_chain bits ox y 0)
    (keyedRoute_chain ox y bits.length launch)
  intro a b ha hb
  cases bits with
  | nil => simp [sourceStations, endpoint] at ha
  | cons bit bits =>
    have haPos : a.1 = (ox+32*((bits.length+1:Nat):Int)-1,y+1,0) := by
      simpa [ha] using sourceStations_endpoint bit bits ox y 0
    have hbPos : b.1 = (ox+32*((bits.length+1:Nat):Int)-1,y+2,0) := by
      have h := keyedRoute_head ox y (bit :: bits).length launch
      rw [hb] at h
      simpa using h
    have hy1 : y+1 < y+13 := by omega
    have hy2 : y+2 < y+13 := by omega
    simp [lift, distance, haPos, hbPos, hy1, hy2]

/-- The actual checked DROP7 writer returns a source occurrence list for every
word and public launch. This discharges failure before occurrence indexing. -/
theorem writer_some (bits : List Bool) (ox y : Int) (launch : String) :
    ∃ out, writer bits ox y launch = some out := by
  unfold writer
  exact shear_success y _ (chainOK_relabel7 launch y none _ (passTiles_chain bits ox y launch))

/-- The private writer is total because its outer label map follows the same
proved-successful source shear. -/
theorem privateWriter_some (bits : List Bool) (ox y : Int) (launch : String) :
    ∃ out, privateWriter bits ox y launch = some out := by
  obtain ⟨out, h⟩ := writer_some bits ox y launch
  exact ⟨out.map (privateTile launch), by simp [privateWriter, h]⟩

#print axioms passTiles_chain
#print axioms writer_some
#print axioms privateWriter_some
end Tile.Section4.U4.Z10BStructuralDrop
end
