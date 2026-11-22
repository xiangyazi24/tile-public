/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.StationSupport
import Tile.Construction.Family.OwnedSource
import Tile.Construction.Prefix.PositiveParent

/-!
# Typed odd-station route faces: designated input, output, and nothing else

For every odd Q6SER source station `stationPiece true s b` (every semantic
state `s` and read bit `b`) and every source occurrence `k`, this module names
the designated input direction `inDir s b k` (the opposite of the previous
occurrence's checked output; `zm` at the LU) and the checked output direction
`outDir s b k`, and proves:

* the typed receiver fibre of the output face over the WHOLE typed odd station
  stock is exactly the next occurrence (`out_fibre`, from the station route
  certificate `Tile.Construction.Prefix.GuideFork.stationPiece_routeOK`);
* every nonblank face of a non-terminal occurrence is its input, its output, or
  (at EN only) the other branch output (`face_cases`), from the structural
  support theorem `Tile.Construction.Prefix.StationSupport.station_support`;
* the terminal fork's input is `xm` (`fork_input`).

No stock, catalogue or state enumeration is used.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.StationSupport
open Tile.Construction.Family.OwnedSource (SL SL_tileSet SL_strength occAtG)

/-! ## Generic route indexing -/

theorem routeOK_at {La : Type} [DecidableEq La] (S : System 3 La) (idx : PortIndex 3 La) :
    ∀ (l : List (PhysicalMove 3 La)) (occ : Finset (Position 3)), RouteOK S idx occ l →
      ∀ j (h : j + 1 < l.length),
        ∃ out, LocalStepOK S idx (occAtG occ l j) ⟨l[j], out, l[j + 1]⟩ := by
  intro l
  induction l with
  | nil => intro _ _ j h; simp at h
  | cons a rest ih =>
      intro occ hok j h
      cases rest with
      | nil => simp at h
      | cons b rest' =>
          obtain ⟨hloc, hrest⟩ := hok
          cases j with
          | zero =>
              have he : occAtG occ (a :: b :: rest') 0 = occ := by
                simp [occAtG]
              rw [he]
              simpa using hloc
          | succ j =>
              obtain ⟨out, hout⟩ := ih (insert a.1 occ) hrest j (by simp at h ⊢; omega)
              refine ⟨out, ?_⟩
              have he : occAtG (insert a.1 occ) (b :: rest') j =
                  occAtG occ (a :: b :: rest') (j + 1) := by
                ext q
                simp only [occAtG, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
                  List.take_succ_cons, List.map_cons, List.mem_cons]
                tauto
              rw [← he]
              simpa using hout

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

/-! ## The station route -/

abbrev route (s : State) (b : Bool) : List (PhysicalMove 3 Label) := stationPiece true s b

abbrev idx : PortIndex 3 Label := canonicalIndex SL.tileSet

theorem routeOK_SL (s : State) (b final : Bool) :
    RouteOK SL idx (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) (route s b) :=
  Tile.Construction.Prefix.GuideFork.stationPiece_routeOK SL SL_tileSet s b final SL_strength

theorem nodup (s : State) (b : Bool) : ((route s b).map Prod.fst).Nodup :=
  routeOK_positions_nodup SL idx _ _ (routeOK_SL s b false)

theorem pos_inj_index (s : State) (b : Bool) {i j : ℕ} (hi : i < (route s b).length)
    (hj : j < (route s b).length) (h : ((route s b)[i]).1 = ((route s b)[j]).1) : i = j := by
  have hn := nodup s b
  have hi' : i < ((route s b).map Prod.fst).length := by simpa using hi
  have hj' : j < ((route s b).map Prod.fst).length := by simpa using hj
  have := (List.Nodup.getElem_inj_iff hn (i := i) (j := j) (hi := hi') (hj := hj')).mp
    (by simpa using h)
  exact this

theorem step_exists (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ∃ out, LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b
        false)
      (route s b) k) ⟨(route s b)[k], out, (route s b)[k + 1]⟩ :=
  routeOK_at SL idx _ _ (routeOK_SL s b false) k hk

/-- The checked output direction of occurrence `k` (junk past the fork). -/
noncomputable def outDir (s : State) (b : Bool) (k : ℕ) : Direction 3 :=
  if h : k + 1 < (route s b).length then Classical.choose (step_exists s b k h) else xm

theorem outDir_spec (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
      (route s b) k) ⟨(route s b)[k], outDir s b k, (route s b)[k + 1]⟩ := by
  unfold outDir
  rw [dif_pos hk]
  exact Classical.choose_spec (step_exists s b k hk)

/-- The designated input of occurrence `k`: `zm` at the LU, else the face
opposite the previous occurrence's checked output. -/
noncomputable def inDir (s : State) (b : Bool) : ℕ → Direction 3
  | 0 => zm
  | k + 1 => (outDir s b k).opposite

theorem SL_bond (a c : GluePort Label) :
    0 < SL.glue.interactionLaw.strength a c ↔ a = c ∧ c.isSome :=
  Tile.Construction.Native.RotatedRef.pos_bond_iff _ SL_strength a c

theorem mem_idx_iff (u x : PhysicalTile 3 Label) (d : Direction 3) :
    x ∈ indexedIncoming SL idx u d ↔
      x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧ x d.opposite = u d ∧
          (u d).isSome := by
  rw [indexedIncoming_eq_incomingTiles SL idx (canonicalIndex_checkB _), mem_incomingTiles,
    SL_bond, SL_tileSet]

/-- The typed whole-station-stock receiver fibre of a checked output. -/
theorem out_fibre (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 Label) :
    (x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧
      x (outDir s b k).opposite = ((route s b)[k]).2 (outDir s b k)) ↔
      x = ((route s b)[k + 1]).2 := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  constructor
  · rintro ⟨hx, hf⟩
    have hm : x ∈ indexedIncoming SL idx ((route s b)[k]).2 (outDir s b k) :=
      (mem_idx_iff _ _ _).mpr ⟨hx, hf, hsome⟩
    rw [h3] at hm
    exact Finset.mem_singleton.mp hm
  · rintro rfl
    exact ⟨((mem_idx_iff _ _ _).mp hmem).1, ((mem_idx_iff _ _ _).mp hmem).2.1⟩

theorem out_face (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k]).2 (outDir s b k) ≠ none := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  intro h; rw [h] at hsome; cases hsome

theorem next_input (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k + 1]).2 (inDir s b (k + 1)) = ((route s b)[k]).2 (outDir s b k) :=
  ((out_fibre s b k hk _).mpr rfl).2

theorem nbr_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k]).1 (outDir s b k) = ((route s b)[k + 1]).1 :=
  (outDir_spec s b k hk).1

theorem nbr_in (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k + 1]).1 (inDir s b (k + 1)) = ((route s b)[k]).1 := by
  change nbr _ (outDir s b k).opposite = _
  rw [← nbr_out s b k hk]
  exact nbr_nbr_opposite _ _

/-! ## Fixed reader cells -/

theorem len_gt (s : State) (b : Bool) : 8 < (route s b).length := by
  simp [route, stationPiece, nativePiece, readerPiece]

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

theorem route_three (s : State) (b : Bool) (h : 3 < (route s b).length) :
    (route s b)[3] = (readerPos b .bl, readerTile true s b .bl) := rfl

theorem route_four (s : State) (b : Bool) (h : 4 < (route s b).length) :
    (route s b)[4] = (readerPos b .en, readerTile true s b .en) := rfl

theorem route_five (s : State) (b : Bool) (h : 5 < (route s b).length) :
    (route s b)[5] = (readerPos b .branch, readerTile true s b .branch) := rfl

theorem lu_input (s : State) (b : Bool) (h : 0 < (route s b).length) :
    ((route s b)[0]).2 (inDir s b 0) ≠ none := by
  rw [route_zero s b h]
  change readerTile true s b .lu zm ≠ none
  simp [readerTile, rawTile, zm, xp]

theorem in_face (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 (inDir s b k) ≠ none := by
  cases k with
  | zero => exact lu_input s b hk
  | succ k =>
      rw [next_input s b k hk]
      exact out_face s b k hk

/-- The input neighbour is occupied when the occurrence is placed. -/
theorem in_occupied (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    nbr ((route s b)[k]).1 (inDir s b k) ∈
      occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false) (route s b) k := by
  cases k with
  | zero =>
      rw [route_zero s b hk]
      apply Finset.mem_union_left
      change nbr (pos (-1) 1 1) zm ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false
      have : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by funext i; fin_cases i <;> rfl
      rw [this]
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied]
  | succ k =>
      rw [nbr_in s b k hk]
      apply Finset.mem_union_right
      simp only [List.mem_toFinset, List.mem_map]
      refine ⟨(route s b)[k], ?_, rfl⟩
      rw [List.take_succ]
      apply List.mem_append_right
      simp

theorem in_ne_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    inDir s b k ≠ outDir s b k := by
  intro h
  have h1 := in_occupied s b k (Nat.lt_of_succ_lt hk)
  rw [h, nbr_out s b k hk] at h1
  exact (outDir_spec s b k hk).2.1 h1

theorem out_three (s : State) (b : Bool) (hk : 3 + 1 < (route s b).length) :
    outDir s b 3 = xp := by
  have h := nbr_out s b 3 hk
  rw [route_three, route_four] at h
  apply nbr_dir_inj (p := readerPos b .bl)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem out_four (s : State) (b : Bool) (hk : 4 + 1 < (route s b).length) :
    outDir s b 4 = (if b then yp else ym) := by
  have h := nbr_out s b 4 hk
  rw [route_four, route_five] at h
  apply nbr_dir_inj (p := readerPos b .en)
  rw [h]
  cases b <;> (funext i; fin_cases i <;> rfl)

/-- The EN branch face not taken at read bit `b`. -/
def enOther (b : Bool) : Direction 3 := if b then ym else yp

theorem en_faces (s : State) (b : Bool) (d : Direction 3)
    (h : readerTile true s b .en d ≠ none) : d = xm ∨ d = ym ∨ d = yp := by
  by_contra hc
  push Not at hc
  apply h
  simp [readerTile, rawTile, hc.1, hc.2.1, hc.2.2]

/-! ## The fork -/

theorem route_split (s : State) (b : Bool) :
    route s b = Tile.Construction.Family.OwnedSource.xsT (s, b, []) ++
        [(pos 31 1 0, forkTile true s b)] := rfl

theorem route_last (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hlast : k + 1 = (route s b).length) :
    (route s b)[k] = (pos 31 1 0, forkTile true s b) := by
  have hlen : (route s b).length = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length +
      1 := by
    rw [route_split]; simp
  have hkx : k = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length := by omega
  subst hkx
  simp only [route_split, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_singleton]

theorem fork_index (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (h : ((route s b)[k]).1 = pos 31 1 0) : k + 1 = (route s b).length := by
  have hlen : (route s b).length = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length +
      1 := by
    rw [route_split]; simp
  have hl : (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length < (route s b).length := by
      omega
  have hget := congrArg Prod.fst (route_last s b _ hl (by omega))
  have := pos_inj_index s b hk hl (h.trans hget.symm)
  omega

theorem tail_avoids (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hk0 : 0 < k) :
    ((route s b)[k]).1 ∉ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final := by
  apply routeOK_tail_avoids SL idx _ _ (routeOK_SL s b final)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < (route s b).tail.length := by simp; omega
  have he : (route s b)[j + 1] = (route s b).tail[j] := by simp [List.getElem_tail]
  rw [he]
  exact List.getElem_mem hj

theorem fork_faces (s : State) (b : Bool) (d : Direction 3)
    (h : forkTile true s b d ≠ none) : d = xm ∨ d = zp ∨ d = yp := by
  by_contra hc
  push Not at hc
  apply h
  simp [forkTile, hc.1, hc.2.1, hc.2.2]

/-- The terminal fork's designated input is `xm`. -/
theorem fork_input (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hlast : k + 1 = (route s b).length) : inDir s b k = xm := by
  have hk8 := len_gt s b
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjk : j + 1 < (route s b).length := hk
  have hrl := route_last s b (j + 1) hk hlast
  have hin := in_face s b (j + 1) hk
  rw [hrl] at hin
  have hnbr := nbr_in s b j hjk
  rw [hrl] at hnbr
  change nbr (pos 31 1 0) (inDir s b (j + 1)) = _ at hnbr
  have hj0 : 0 < j := by omega
  rcases fork_faces s b _ hin with hx | hz | hy
  · exact hx
  · exfalso
    rw [hz] at hnbr
    have h1 : nbr (pos 31 1 0) zp = pos 31 1 1 := by funext i; fin_cases i <;> rfl
    rw [h1] at hnbr
    apply tail_avoids s b true j (by omega) hj0
    rw [← hnbr]
    simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied]
  · exfalso
    rw [hy] at hnbr
    have h1 : nbr (pos 31 1 0) yp = pos 31 2 0 := by funext i; fin_cases i <;> rfl
    rw [h1] at hnbr
    apply tail_avoids s b false j (by omega) hj0
    rw [← hnbr]
    simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied]

/-! ## Face cases of a non-terminal occurrence -/

theorem en_index (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (h : ((route s b)[k]).1 = readerPos b .en) : k = 4 := by
  have h4 : 4 < (route s b).length := by have := len_gt s b; omega
  exact pos_inj_index s b hk h4 (h.trans (congrArg Prod.fst (route_four s b h4)).symm)

/-- **Face cases.** Every nonblank face of a non-terminal occurrence is its
designated input, its checked output, or (only at EN, `k = 4`) the branch
output of the other read bit. -/
theorem face_cases (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (d : Direction 3) (hd : ((route s b)[k]).2 d ≠ none) :
    d = inDir s b k ∨ d = outDir s b k ∨ (k = 4 ∧ d = enOther b) := by
  have hm : (route s b)[k] ∈ route s b := List.getElem_mem (Nat.lt_of_succ_lt hk)
  rcases station_support s b _ _ hm with ⟨hq, hu⟩ | ⟨hq, _⟩ | htwo
  · simp only [List.get_eq_getElem] at hq hu
    have h4 := en_index s b k (Nat.lt_of_succ_lt hk) hq
    subst h4
    rw [hu] at hd
    have hin : inDir s b 4 = xm := by
      change (outDir s b 3).opposite = xm
      rw [out_three s b (by omega)]; rfl
    have hout := out_four s b hk
    rcases en_faces s b d hd with rfl | rfl | rfl
    · exact Or.inl hin.symm
    · cases b
      · exact Or.inr (Or.inl (by rw [hout]; rfl))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases b
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (by rw [hout]; rfl))
  · exfalso
    simp only [List.get_eq_getElem] at hq
    have := fork_index s b k (Nat.lt_of_succ_lt hk) hq
    omega
  · obtain ⟨A, B, hAB⟩ := htwo
    have hi := hAB _ (in_face s b k (Nat.lt_of_succ_lt hk))
    have ho := hAB _ (out_face s b k hk)
    have hne := in_ne_out s b k hk
    rcases hAB d hd with rfl | rfl
    · rcases hi with hi | hi
      · exact Or.inl hi.symm
      · rcases ho with ho | ho
        · exact Or.inr (Or.inl ho.symm)
        · exact absurd (hi.trans ho.symm) hne
    · rcases hi with hi | hi
      · rcases ho with ho | ho
        · exact absurd (hi.trans ho.symm) hne
        · exact Or.inr (Or.inl ho.symm)
      · exact Or.inl hi.symm

/-- The other EN branch is the checked output of the other read bit's
station, at the same physical EN role. -/
theorem en_other (s : State) (b : Bool) (hk : 4 + 1 < (route s b).length)
    (hk' : 4 + 1 < (route s (!b)).length) :
    ((route s (!b))[4]).2 = ((route s b)[4]).2 ∧ outDir s (!b) 4 = enOther b ∧
      inDir s (!b) 4 = inDir s b 4 := by
  refine ⟨by rw [route_four, route_four]; rfl, ?_, ?_⟩
  · rw [out_four s (!b) hk']; cases b <;> rfl
  · change (outDir s (!b) 3).opposite = (outDir s b 3).opposite
    rw [out_three s (!b) (by omega), out_three s b (by omega)]

end Tile.Construction.Prefix.StationRoute

#check Tile.Construction.Prefix.StationRoute.out_fibre
#check Tile.Construction.Prefix.StationRoute.face_cases
#check Tile.Construction.Prefix.StationRoute.fork_input
#print axioms Tile.Construction.Prefix.StationRoute.out_fibre
#print axioms Tile.Construction.Prefix.StationRoute.face_cases
#print axioms Tile.Construction.Prefix.StationRoute.fork_input
#print axioms Tile.Construction.Prefix.StationRoute.en_other
