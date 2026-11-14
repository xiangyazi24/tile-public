/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpStationLinks
import Tile.Section4.Round3.R5StarOrientationSelectInput
import Tile.Section4.Round3.R5StarOddSlotReceiver
import Tile.Section4.Round3.R5StarOddCbpRegistration
import Tile.Section4.Round3.R5StarOrientationKeyed
import Tile.Section4.Round3.R5StarOrientationSelectOddExtras
import Tile.Section4.Round3.R5StarOrientationSelectKeyedTail
import Tile.Section4.Round3.R5StarOrientationSelectSeed

/-!
# Orientation cone: the original odd SELECT stations and elbow

Source: xiangyazi24/tile at 4f2f4d7538dfa2cafd870222cd12625e9b6204a3.

All actual rows and indexed slots are retained. The four nonblank odd
reset heads are also sources, and their child is an existing keyed source.
The original route checks identify numeric receivers. Exact station and
face transport carry their inputs through the elbow rewrite. The odd
whole-star fibre then gives the physical contact law.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationOddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect
open PassDriverSelect.Data (occList)
open R5NativeSelectClassifier (renderSelect)
open R5SelExhaustion (σk σk_opp)
open R5StarOrientationSelectOccurrence (Occurrence)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

noncomputable section

abbrev OddOccurrence (k : Fin 4) := Occurrence (FamilySelect.oddData k).elbow
abbrev OldOccurrence (k : Fin 4) := Occurrence (FamilySelect.oddData k)

namespace Transport

open R5StarOddCbpRegistration.Elbow
open R5StarCbpStationLinks

def tileMap (k : Fin 4) (u : PTile) : PTile :=
  if h : u ∈ (FamilySelect.oddData k).stock then
    Classical.choose (stock_image k u h) else u

def mapMove (k : Fin 4) (read : Bool) (m : Position 3 × PTile) :
    Position 3 × PTile := (cellMap read m.1, tileMap k m.2)

theorem tileMap_spec (k : Fin 4) (u : PTile)
    (hu : u ∈ (FamilySelect.oddData k).stock) :
    tileMap k u ∈ (FamilySelect.oddData k).elbow.stock ∧
      TileTransport u (tileMap k u) := by
  simp only [tileMap, dif_pos hu]
  exact Classical.choose_spec (stock_image k u hu)

theorem map_station (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) :
    (R5StarEvenCbpRegistration.station (FamilySelect.oddData k) r).map (mapMove k r.b) =
      R5StarEvenCbpRegistration.station (FamilySelect.oddData k).elbow r :=
  R5StarOddCbpRegistration.Elbow.map_station k r hr

theorem slot_length (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) :
    ((FamilySelect.oddData k).elbow.slots r.b r.bp).length =
      ((FamilySelect.oddData k).slots r.b r.bp).length := by
  have h := congrArg List.length (map_station k r hr)
  simpa only [R5StarEvenCbpRegistration.station, List.length_map] using h.symm

theorem map_at (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows)
    (i : Nat) (x y : Slot)
    (hx : ((FamilySelect.oddData k).slots r.b r.bp)[i]? = some x)
    (hy : ((FamilySelect.oddData k).elbow.slots r.b r.bp)[i]? = some y) :
    mapMove k r.b (x.1, (FamilySelect.oddData k).tile x.2.1 r) =
      (y.1, (FamilySelect.oddData k).elbow.tile y.2.1 r) := by
  have h := congrArg (fun l => l[i]?) (map_station k r hr)
  simp only [R5StarEvenCbpRegistration.station, List.getElem?_map,
    hx, hy, Option.map_some] at h
  exact Option.some.inj h

def mapOcc {k : Fin 4} (o : OldOccurrence k) : OddOccurrence k := by
  have hr : o.row ∈ (FamilySelect.oddData k).elbow.rows := by
    rw [CBPElbow.rows_elbow]
    exact o.row_mem
  have hi : o.index < ((FamilySelect.oddData k).elbow.slots o.row.b o.row.bp).length := by
    rw [slot_length k o.row o.row_mem]
    exact o.index_lt
  exact ⟨o.row, hr, o.index,
    ((FamilySelect.oddData k).elbow.slots o.row.b o.row.bp)[o.index]'hi,
    List.getElem?_eq_getElem hi⟩

theorem mapOcc_row {k : Fin 4} (o : OldOccurrence k) :
    (mapOcc o).row = o.row := rfl

theorem mapOcc_index {k : Fin 4} (o : OldOccurrence k) :
    (mapOcc o).index = o.index := rfl

theorem mapOcc_position {k : Fin 4} (o : OldOccurrence k) :
    cellMap o.row.b o.slot.1 = (mapOcc o).slot.1 := by
  have h := map_at k o.row o.row_mem o.index o.slot (mapOcc o).slot
    o.slot_at (mapOcc o).slot_at
  exact congrArg Prod.fst h

theorem mapOcc_tile {k : Fin 4} (o : OldOccurrence k) :
    tileMap k o.sourceTile = (mapOcc o).sourceTile := by
  have h := map_at k o.row o.row_mem o.index o.slot (mapOcc o).slot
    o.slot_at (mapOcc o).slot_at
  exact congrArg Prod.snd h

theorem mapOcc_transport {k : Fin 4} (o : OldOccurrence k) :
    TileTransport o.sourceTile (mapOcc o).sourceTile := by
  rw [← mapOcc_tile o]
  exact (tileMap_spec k o.sourceTile o.source_mem).2

private theorem chain_pair (l : List Slot) (hc : KChain l)
    (j : Nat) (x y : Slot) (hx : l[j]? = some x) (hy : l[j + 1]? = some y) :
    KLink x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hylt, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := kchain_get l hc j hylt
  simpa only [hxeq, hyeq] using hh

theorem preceding_link {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : KLink o.previous o.slot := by
  have hnext : (D.slots o.row.b o.row.bp)[o.index - 1 + 1]? = some o.slot := by
    have heq : o.index - 1 + 1 = o.index := by omega
    simpa only [heq] using o.slot_at
  exact chain_pair _ (G.chain o.row.b o.row.bp)
    (o.index - 1) o.previous o.slot (o.previous_at hi) hnext

theorem pred_neighbour {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : nbr o.slot.1 o.sourcePred = o.previous.1 := by
  obtain ⟨e, he, F, _, _⟩ := preceding_link G o hi
  have hd := R5StarOrientationSelectInput.routeDirection_eq_of_nbr
    o.previous.1 o.slot.1 e he
  have hp : o.sourcePred = e.opposite := by
    simp only [Occurrence.sourcePred, if_neg hi, hd]
  rw [hp, ← he]
  exact nbr_nbr_opposite o.previous.1 e

theorem input_zero {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index = 0) :
    o.sourceTile o.sourcePred = some (D.launchClass, [o.row.s]) := by
  obtain ⟨x, hx, _, hf⟩ := G.head o.row.b o.row.bp
  have ho : (D.slots o.row.b o.row.bp).head? = some o.slot := by
    rw [List.head?_eq_getElem?]
    simpa only [hi] using o.slot_at
  have hxs : x = o.slot := Option.some.inj (hx.symm.trans ho)
  subst x
  rw [o.sourcePred_zero hi]
  change (o.slot.2.1.face zm).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf o.row))) = _
  rw [hf]
  rfl

theorem input_exists {D : Data} (G : Good D) (o : Occurrence D) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l := by
  by_cases hi : o.index = 0
  · exact ⟨_, input_zero G o hi⟩
  · obtain ⟨e, he, F, _, hf⟩ := preceding_link G o hi
    have hd := R5StarOrientationSelectInput.routeDirection_eq_of_nbr
      o.previous.1 o.slot.1 e he
    have hp : o.sourcePred = e.opposite := by
      simp only [Occurrence.sourcePred, if_neg hi, hd]
    refine ⟨(F.1, F.2.map (evalSel D.keyOf o.row)), ?_⟩
    rw [hp]
    change (o.slot.2.1.face e.opposite).map _ = _
    rw [hf]
    rfl

theorem old_good (k : Fin 4) : Good (FamilySelect.oddData k) :=
  good_of_wf (odd_wf k)

theorem new_good (k : Fin 4) : Good (FamilySelect.oddData k).elbow :=
  good_elbow (odd_wf k)

theorem old_launch (k : Fin 4) : (FamilySelect.oddData k).launchClass = 5 := by
  fin_cases k <;> rfl

theorem mapOcc_pred {k : Fin 4} (o : OldOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    (mapOcc o).sourcePred = faceFor l o.sourcePred := by
  by_cases hi : o.index = 0
  · have heq : l = ((FamilySelect.oddData k).launchClass, [o.row.s]) :=
      Option.some.inj (hl.symm.trans (input_zero (old_good k) o hi))
    have hi' : (mapOcc o).index = 0 := hi
    rw [(mapOcc o).sourcePred_zero hi', o.sourcePred_zero hi, heq, old_launch]
    simp [faceFor, movedClass]
  · have hi' : (mapOcc o).index ≠ 0 := hi
    have hp := map_at k o.row o.row_mem (o.index - 1)
      o.previous (mapOcc o).previous (o.previous_at hi) ((mapOcc o).previous_at hi')
    have hprevious : cellMap o.row.b o.previous.1 = (mapOcc o).previous.1 :=
      congrArg Prod.fst hp
    have natural := neighbour_transport k o.row.b o.row.bp o.row o.slot o.slot_mem
      o.sourcePred l hl
    rw [pred_neighbour (old_good k) o hi, hprevious, mapOcc_position o] at natural
    have hleft := R5StarOrientationSelectInput.routeDirection_eq_of_nbr
      (mapOcc o).slot.1 (mapOcc o).previous.1 (mapOcc o).sourcePred
      (pred_neighbour (new_good k) (mapOcc o) hi')
    have hright := R5StarOrientationSelectInput.routeDirection_eq_of_nbr
      (mapOcc o).slot.1 (mapOcc o).previous.1 (faceFor l o.sourcePred) natural.symm
    exact hleft.symm.trans hright

def unmapOcc {k : Fin 4} (o : OddOccurrence k) : OldOccurrence k := by
  have hr : o.row ∈ (FamilySelect.oddData k).rows := by
    have h := o.row_mem
    rw [CBPElbow.rows_elbow] at h
    exact h
  have hi : o.index < ((FamilySelect.oddData k).slots o.row.b o.row.bp).length := by
    rw [← slot_length k o.row hr]
    exact o.index_lt
  exact ⟨o.row, hr, o.index,
    ((FamilySelect.oddData k).slots o.row.b o.row.bp)[o.index]'hi,
    List.getElem?_eq_getElem hi⟩

private theorem occurrence_ext {D : Data} (a b : Occurrence D)
    (hr : a.row = b.row) (hi : a.index = b.index) (hx : a.slot = b.slot) : a = b := by
  cases a
  cases b
  cases hr
  cases hi
  cases hx
  rfl

theorem mapOcc_unmapOcc {k : Fin 4} (o : OddOccurrence k) :
    mapOcc (unmapOcc o) = o := by
  refine occurrence_ext _ _ rfl rfl ?_
  have ha := (List.getElem?_eq_some_iff.mp (mapOcc (unmapOcc o)).slot_at).2
  have hb := (List.getElem?_eq_some_iff.mp o.slot_at).2
  exact ha.symm.trans hb

theorem mapOcc_surjective (k : Fin 4) : Function.Surjective (@mapOcc k) :=
  fun o => ⟨unmapOcc o, mapOcc_unmapOcc o⟩

end Transport

namespace OddOccurrence

variable {k : Fin 4}

def tile (o : OddOccurrence k) : PhysicalTile 3 String :=
  renderSelect k true o.sourceTile

def pred (o : OddOccurrence k) : Direction 3 :=
  σk k o.sourcePred

theorem input_face (o : OddOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (true, l))) := by
  unfold tile pred renderSelect
  rw [FrozenFrames.tile_apply, R5SelExhaustion.σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_of_source (o : OddOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
      (FamilySelectSpelling.spell k (true, l))) := by
  rw [o.input_face, hl]
  rfl

theorem source_input_zero (o : OddOccurrence k) (hi : o.index = 0) :
    o.sourceTile o.sourcePred =
      some ((FamilySelect.oddData k).elbow.launchClass, [o.row.s]) :=
  Transport.input_zero (Transport.new_good k) o hi

theorem source_input_exists (o : OddOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Transport.input_exists (Transport.new_good k) o

theorem input_exists (o : OddOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  exact ⟨_, o.input_of_source l hl⟩

theorem owning (o : OddOccurrence k) :
    o.tile ∈ (FamilySelect.physicalFamily k).stock := by
  have htag : GlueLift.liftTile (fun l : Label => (true, l)) o.sourceTile ∈
      (CBPElbow.cbp k).stock := by
    rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, o.source_mem, rfl⟩)
  rw [FamilySelect.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨GlueLift.liftTile (FamilySelectSpelling.spell k)
    (GlueLift.liftTile (fun l : Label => (true, l)) o.sourceTile), ?_, ?_⟩
  · change _ ∈ ((FamilySelect.stationStringFamily k).union
      (FamilySelectKeyedRouteStructural.stringFamily k)).stock
    rw [Family.stock_union]
    apply Finset.mem_union_left
    rw [FamilySelect.stationStringFamily, Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_, htag, rfl⟩
  · rw [R5SelExhaustion.liftTile_comp]
    rfl

theorem label_digit (o : OddOccurrence k) (d : Direction 3) (l : Label)
    (hl : o.sourceTile d = some l) :
    R5SelExhaustion.DigitBF k
      (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (true, l))) := by
  obtain ⟨⟨entry, ht⟩, v, hv⟩ :=
    R5StarOddSlotReceiver.stock_valid k o.sourceTile o.source_mem d l hl
  obtain ⟨rest, he⟩ := SelectStoreSpelling.spell_bf_of_some true k l entry ht v hv
  have hd : R5SelExhaustion.DigitBF k (FamilySelectSpelling.spell k (true, l)) :=
    ⟨rest, he⟩
  exact hd.append _

theorem member_star (o : OddOccurrence k) : o.tile ∈ starInventory.stock := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  have hf := o.input_of_source l hl
  have hb := (o.label_digit o.sourcePred l hl).BFNs
  have original : o.tile ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨.cbp k, o.owning⟩
  have retained : ¬ P5ForkReplacementDesign.Delete6 o.tile := by
    intro hdel
    obtain ⟨j, parity, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hdel
    rw [he] at hf
    exact P5SeamRepair.oldFork_face_not_BF j parity _ _ hf hb
  have seam : o.tile ∈ P5SeamRepair.r5InventorySeam.stock :=
    (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨original, retained⟩)
  exact DelayDepositRepairStock.old_mem_star _ seam
    (R5StarOrientationSelectHeader.cbp_not_E k o.tile o.owning)

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open PassDriverSelect

private def occupiedFaces (κ : Kind) : List (Direction 3) :=
  [xm, xp, ym, yp, zm, zp].filter fun d => (κ.face d).isSome

private theorem face_mem (κ : Kind) (d : Direction 3)
    (hd : κ.face d ≠ none) : d ∈ occupiedFaces κ := by
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rcases R5StarCbpStationLinks.dir_cases d with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · cases hf : κ.face d with
    | none => exact False.elim (hd hf)
    | some f => rfl

private theorem mem_pair {α : Type*} (xs : List α) (i o e : α)
    (hlen : xs.length ≤ 2) (hi : i ∈ xs) (ho : o ∈ xs)
    (hne : i ≠ o) (he : e ∈ xs) : e = i ∨ e = o := by
  cases xs with
  | nil => cases hi
  | cons a xs =>
    cases xs with
    | nil =>
      have hia : i = a := by simpa only [List.mem_singleton] using hi
      have hoa : o = a := by simpa only [List.mem_singleton] using ho
      exact False.elim (hne (hia.trans hoa.symm))
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ho he
        rcases hi with rfl | rfl <;> rcases ho with rfl | rfl
        · exact False.elim (hne rfl)
        · exact he
        · exact he.elim Or.inr Or.inl
        · exact False.elim (hne rfl)
      | cons c xs =>
        simp only [List.length_cons] at hlen
        omega

def readerSlot : Slot := (pos 2 1 0, BF0o.k4, Mode.plain)
def forkSlot : Slot := (pos 31 1 0, BF0o.k132, Mode.plain)

private theorem source_degree (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (FamilySelect.oddData side).slots read write) :
    (occupiedFaces x.2.1).length ≤ 2 ∨ x = readerSlot ∨ x = forkSlot := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots] at hx
  cases read <;> cases write
  all_goals
    simp only [BF0o.slots, BF0o.slots00, BF0o.slots01, BF0o.slots10,
      BF0o.slots11, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals first
    | exact Or.inl (by change 2 ≤ 2; exact Nat.le_refl 2)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

theorem old_ordinary_support (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (FamilySelect.oddData side).slots read write)
    (hr : x ≠ readerSlot) (hf : x ≠ forkSlot)
    (i o e : Direction 3) (hio : i ≠ o)
    (hi : x.2.1.face i ≠ none) (ho : x.2.1.face o ≠ none)
    (he : x.2.1.face e ≠ none) : e = i ∨ e = o := by
  rcases source_degree side read write x hx with htwo | hreader | hfork
  · exact mem_pair (occupiedFaces x.2.1) i o e htwo
      (face_mem _ _ hi) (face_mem _ _ ho) hio (face_mem _ _ he)
  · exact False.elim (hr hreader)
  · exact False.elim (hf hfork)

theorem reader_support (e : Direction 3)
    (he : readerSlot.2.1.face e ≠ none) : e = xm ∨ e = ym ∨ e = yp := by
  rcases R5StarCbpStationLinks.dir_cases e with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact False.elim (he rfl)

theorem fork_support (e : Direction 3)
    (he : forkSlot.2.1.face e ≠ none) : e = xm ∨ e = yp ∨ e = zp := by
  rcases R5StarCbpStationLinks.dir_cases e with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact False.elim (he rfl)

theorem reader_at (side : Fin 4) (read write : Bool) :
    ((FamilySelect.oddData side).slots read write)[4]? = some readerSlot := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem reader_previous (side : Fin 4) (read write : Bool) :
    ((FamilySelect.oddData side).slots read write)[3]? =
      some (pos 1 1 0, BF0o.k3, Mode.plain) := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem fork_last (side : Fin 4) (read write : Bool) :
    ((FamilySelect.oddData side).slots read write).getLast? = some forkSlot := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem fork_at (side : Fin 4) (read write : Bool) :
    ((FamilySelect.oddData side).slots read write)[
      ((FamilySelect.oddData side).slots read write).length - 1]? =
        some forkSlot := by
  simpa only [List.getLast?_eq_getElem?] using fork_last side read write

theorem old_positions_nodup (side : Fin 4) (read write : Bool) :
    (((FamilySelect.oddData side).slots read write).map Prod.fst).Nodup :=
  (List.nodup_append.mp
    ((R5StarCbpStationLinks.odd_wf side).nodup read write false)).1

theorem old_index_eq_of_position (side : Fin 4) (read write : Bool)
    (i j : Nat) (x y : Slot)
    (hx : ((FamilySelect.oddData side).slots read write)[i]? = some x)
    (hy : ((FamilySelect.oddData side).slots read write)[j]? = some y)
    (hpos : x.1 = y.1) : i = j := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  have hj := (List.getElem?_eq_some_iff.mp hy).1
  have ex := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
  have ey := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hy)
  apply (List.Nodup.getElem_inj_iff (old_positions_nodup side read write)
    (hi := by simpa only [List.length_map] using hi)
    (hj := by simpa only [List.length_map] using hj)).mp
  simpa only [List.getElem_map, ex, ey] using hpos

theorem reader_index (side : Fin 4) (read write : Bool) (j : Nat) (x : Slot)
    (hx : ((FamilySelect.oddData side).slots read write)[j]? = some x)
    (hp : x.1 = pos 2 1 0) : j = 4 :=
  old_index_eq_of_position side read write j 4 x readerSlot
    hx (reader_at side read write) hp

theorem fork_index (side : Fin 4) (read write : Bool) (j : Nat) (x : Slot)
    (hx : ((FamilySelect.oddData side).slots read write)[j]? = some x)
    (hp : x.1 = pos 31 1 0) :
    j = ((FamilySelect.oddData side).slots read write).length - 1 :=
  old_index_eq_of_position side read write j
    (((FamilySelect.oddData side).slots read write).length - 1) x forkSlot
      hx (fork_at side read write) hp

theorem shape_length (side : Fin 4) (read write : Bool) :
    ((FamilySelect.oddData side).slots read write).length =
      if read then 128 else 132 := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

end OddSupport

namespace OldReceiver

private def system (k : Fin 4) : System 3 Label :=
  R5SelExhaustion.srcSys (R5AlignChain.oddTable k)

private theorem system_stock (k : Fin 4) :
    (system k).tileSet = (FamilySelect.oddData k).stock := by
  have hD : FamilySelect.oddData k = (R5AlignChain.oddTable k).base.data := by
    fin_cases k <;> rfl
  rw [hD]
  rfl

private theorem system_foreign (k : Fin 4) :
    (FamilySelect.oddData k).Foreign (system k) := by
  intro v hv
  exact Or.inl ((system_stock k) ▸ hv)

private def nextCheck (D : Data) (b bp : Bool) (x y : Slot) : Bool :=
  match y.2.2 with
  | Mode.plain =>
      D.uniqueB (routeDirection x.1 y.1) x.2.1 y.2.1 ||
      D.uniqueRowB b bp (routeDirection x.1 y.1) x.2.1 y.2.1
  | Mode.choice => D.choiceB b (routeDirection x.1 y.1) x.2.1

private theorem route_pair (D : Data) (b bp final : Bool) :
    ∀ (xs : List Slot) (occ : List (Position 3)),
      D.routeB b bp final occ xs = true →
      ∀ (j : Nat) (x y : Slot), xs[j]? = some x →
        xs[j + 1]? = some y → nextCheck D b bp x y = true := by
  intro xs
  induction xs with
  | nil => intro occ hc j x y hx hy; cases hx
  | cons a rest ih =>
      intro occ hc j x y hx hy
      cases rest with
      | nil =>
          cases j with
          | zero => simp at hy
          | succ j => simp at hx
      | cons b' rest =>
          simp only [Data.routeB, Bool.and_eq_true] at hc
          cases j with
          | zero =>
              have hax : a = x := Option.some.inj hx
              have hby : b' = y := Option.some.inj hy
              subst a
              subst b'
              exact hc.1.1.2
          | succ j =>
              exact ih (a.1 :: occ) hc.2 j x y
                (by simpa using hx) (by simpa using hy)

private def choiceCut (b : Bool) : Nat := if b then 5 else 8
private def choicePos (b : Bool) : Position 3 :=
  if b then pos 2 2 0 else pos 0 (-1) 0
private def beforeChoice (b : Bool) : Slot :=
  if b then (pos 2 1 0, BF0o.k4, Mode.plain)
  else (pos 1 (-1) 0, BF0o.k7, Mode.plain)
private def choiceSlot (k : Fin 4) (b bp : Bool) : Slot :=
  (choicePos b, (FamilySelect.oddData k).choiceKind b bp, Mode.choice)

private theorem choice_at (k : Fin 4) (b bp : Bool) :
    ((FamilySelect.oddData k).slots b bp)[choiceCut b]? =
      some (choiceSlot k b bp) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

private theorem before_choice_at (k : Fin 4) (b bp : Bool) :
    ((FamilySelect.oddData k).slots b bp)[choiceCut b - 1]? =
      some (beforeChoice b) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

def choiceOccurrence (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) : OldOccurrence k where
  row := r
  row_mem := hr
  index := choiceCut r.b
  slot := choiceSlot k r.b r.bp
  slot_at := choice_at k r.b r.bp

theorem choiceOccurrence_tile (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) :
    (choiceOccurrence k r hr).sourceTile =
      (FamilySelect.oddData k).tile
        ((FamilySelect.oddData k).choiceKind r.b r.bp) r := rfl

theorem choiceOccurrence_pred (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) :
    (choiceOccurrence k r hr).sourcePred = if r.b then ym else xp := by
  have hp := (choiceOccurrence k r hr).sourcePred_succ
    (choiceCut r.b - 1) (beforeChoice r.b)
    (by change choiceCut r.b = choiceCut r.b - 1 + 1
        cases r.b <;> rfl)
    (before_choice_at k r.b r.bp)
  rw [hp]
  change (routeDirection (beforeChoice r.b).1
    (choiceSlot k r.b r.bp).1).opposite = _
  have hd : routeDirection (beforeChoice r.b).1
      (choiceSlot k r.b r.bp).1 = if r.b then yp else xm := by
    cases hb : r.b
    · change routeDirection (pos 1 (-1) 0) (pos 0 (-1) 0) = xm
      exact R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ (by decide)
    · change routeDirection (pos 2 1 0) (pos 2 2 0) = yp
      exact R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ (by decide)
  rw [hd]
  cases r.b <;> rfl

private theorem choice_kinds (k : Fin 4) (b bp : Bool) :
    (FamilySelect.oddData k).choiceKind b bp = BF0o.choiceKind b bp := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

private theorem shared_choice_face (k : Fin 4) (b : Bool)
    (q : Direction 3) (F : Nat × List Sel)
    (h0 : ((FamilySelect.oddData k).choiceKind b false).face q = some F)
    (h1 : ((FamilySelect.oddData k).choiceKind b true).face q = some F) :
    q = if b then ym else xp := by
  rw [choice_kinds] at h0 h1
  rcases R5StarCbpStationLinks.dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases b <;>
    simp_all [BF0o.choiceKind, BF0o.k8, BF0o.k9, BF0o.k191, BF0o.k192,
      Kind.face, xm, xp, ym, yp, zm, zp, Fin.ext_iff]
  all_goals
    exact absurd (h0.trans h1.symm) (by simp)

private theorem option_row_mem (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows)
    (p : Bool × Nat) (hp : p ∈ (FamilySelect.oddData k).opts r.s r.b) :
    (⟨r.s, r.b, p.1, p.2⟩ : Row) ∈ (FamilySelect.oddData k).rows :=
  ((FamilySelect.oddData k).mem_rows _).mpr
    ⟨(((FamilySelect.oddData k).mem_rows r).mp hr).1, hp⟩

theorem step_receiver {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[o.index + 1]? = some y)
    (l : Label)
    (hs : o.sourceTile (routeDirection o.slot.1 y.1) = some l)
    (v : PTile) (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v (routeDirection o.slot.1 y.1).opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧
      (routeDirection o.slot.1 y.1).opposite = z.sourcePred := by
  let D := FamilySelect.oddData k
  have hW := R5StarCbpStationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := route_pair D o.row.b o.row.bp false
    (D.slots o.row.b o.row.bp) (occList o.row.b false)
    (hW.routes o.row.b o.row.bp false) o.index o.slot y o.slot_at hy
  have hvin : v ∈ indexedIncoming (system k) (selIndex (system k))
      (D.tile o.slot.2.1 o.row) (routeDirection o.slot.1 y.1) :=
    (PassDriverSelect.mem_indexedIncoming (system k) rfl _ _ l hs v).mpr
      ⟨(system_stock k).symm ▸ hv, hr⟩
  let z : OldOccurrence k := ⟨o.row, o.row_mem, o.index + 1, y, hy⟩
  have hzmem : D.tile y.2.1 o.row ∈ (system k).tileSet := by
    rw [system_stock]
    exact z.source_mem
  have hzpred : (routeDirection o.slot.1 y.1).opposite = z.sourcePred :=
    (z.sourcePred_succ o.index o.slot rfl o.slot_at).symm
  cases hm : y.2.2 with
  | plain =>
      rw [nextCheck, hm, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · have he := D.uniqueB_sound (system k) rfl (system_foreign k) hC
          (routeDirection o.slot.1 y.1) o.slot.2.1 y.2.1 hc o.row hzmem
        rw [he] at hvin
        exact ⟨z, Finset.mem_singleton.mp hvin, hzpred⟩
      · have he := D.uniqueRowB_sound (system k) rfl (system_foreign k) hC
          hW.optsFun_prop o.row.b o.row.bp (routeDirection o.slot.1 y.1)
          o.slot.2.1 y.2.1 hc o.row o.row_mem rfl rfl hzmem
        rw [he] at hvin
        exact ⟨z, Finset.mem_singleton.mp hvin, hzpred⟩
  | choice =>
      rw [nextCheck, hm] at hc
      have hmem : ∀ p ∈ D.opts o.row.s o.row.b,
          D.tile (D.choiceKind o.row.b p.1) ⟨o.row.s, o.row.b, p.1, p.2⟩ ∈
            (system k).tileSet := by
        intro p hp
        rw [system_stock]
        exact (choiceOccurrence k _ (option_row_mem k o.row o.row_mem p hp)).source_mem
      have he := D.choiceB_sound (system k) rfl (system_foreign k) hC
        o.row.b (routeDirection o.slot.1 y.1) o.slot.2.1 hc o.row o.row_mem hmem
      rw [he] at hvin
      simp only [Data.choiceTiles, List.mem_toFinset, List.mem_map] at hvin
      obtain ⟨p, hp, hpv⟩ := hvin
      let r' : Row := ⟨o.row.s, o.row.b, p.1, p.2⟩
      have hr' : r' ∈ D.rows := option_row_mem k o.row o.row_mem p hp
      let z' := choiceOccurrence k r' hr'
      obtain ⟨F0, hF0, h0⟩ := R5StarCbpStationLinks.choiceB_face D hc false
      obtain ⟨F1, hF1, h1⟩ := R5StarCbpStationLinks.choiceB_face D hc true
      have hF : F0 = F1 := Option.some.inj (hF0.symm.trans hF1)
      rw [← hF] at h1
      have hd := shared_choice_face k o.row.b
        (routeDirection o.slot.1 y.1).opposite F0 h0 h1
      refine ⟨z', hpv.symm, ?_⟩
      exact hd.trans (choiceOccurrence_pred k r' hr').symm

end OldReceiver

namespace OldReceiver

private theorem fork_checks {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) :
    (FamilySelect.oddData k).exitLUB o.slot.2.1 = true ∧
      (FamilySelect.oddData k).exitHeadB o.slot.2.1 = true := by
  obtain ⟨x, hx, _, hL, hH⟩ := R5StarCbpStationLinks.wf_exits
    (R5StarCbpStationLinks.odd_wf k) o.row.b o.row.bp
  have hxF : x = OddSupport.forkSlot :=
    Option.some.inj (hx.symm.trans (OddSupport.fork_last k o.row.b o.row.bp))
  have hxO : x = o.slot := hxF.trans hfork.symm
  simpa only [hxO] using And.intro hL hH

theorem fork_zp_receiver {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) (l : Label)
    (hs : o.sourceTile zp = some l) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v zp.opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧ zp.opposite = z.sourcePred := by
  let D := FamilySelect.oddData k
  have hW := R5StarCbpStationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := (fork_checks o hfork).1
  unfold Data.exitLUB at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨⟨hf, hclass⟩, hsites⟩, hextra⟩, _⟩, _⟩ := hc
  have hu : o.sourceTile zp = some (D.launchClass, [o.row.t]) := by
    change D.tile o.slot.2.1 o.row zp = _
    rw [Data.tile_apply, hf] <;> rfl
  have hl : l = (D.launchClass, [o.row.t]) := Option.some.inj (hs.symm.trans hu)
  have hvo : v zm = some (D.launchClass, [o.row.t]) := by
    change v zm = some l at hr
    simpa only [hl] using hr
  have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  rcases D.fibre_cases (system k) (system_foreign k) hC v
      ((system_stock k).symm ▸ hv) zm D.launchClass [o.row.t] hvo hclass hnl with
    ⟨r', hr', x, hx, hvEq, hsite, A', hA', hvals⟩ | ⟨_, hdir⟩
  · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
    have hhead := hW.head r'.b r'.bp
    rw [List.head?_eq_getElem?] at hhead
    let z : OldOccurrence k :=
      ⟨r', hr', 0, (pos (-1) 1 1, D.luKind, Mode.plain), hhead⟩
    refine ⟨z, ?_, (z.sourcePred_zero rfl).symm⟩
    exact hvEq.trans (congrArg (fun κ => D.tile κ r') hk)
  · exact (hextra hdir).elim

theorem fork_yp_receiver {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) (l : Label)
    (hs : o.sourceTile yp = some l) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v yp.opposite = some l) :
    v ∈ (FamilySelect.oddData k).extras ∧ yp.opposite = ym ∧ v ym ≠ none := by
  let D := FamilySelect.oddData k
  have hW := R5StarCbpStationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := (fork_checks o hfork).2
  unfold Data.exitHeadB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨hf, hclass⟩, hsites⟩, _⟩ := hc
  have hu : o.sourceTile yp = some (D.resetClass, [D.keyOf o.row.t]) := by
    change D.tile o.slot.2.1 o.row yp = _
    rw [Data.tile_apply, hf] <;> rfl
  have hl : l = (D.resetClass, [D.keyOf o.row.t]) :=
    Option.some.inj (hs.symm.trans hu)
  have hvo : v ym = some (D.resetClass, [D.keyOf o.row.t]) := by
    change v ym = some l at hr
    simpa only [hl] using hr
  have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  rcases D.fibre_cases (system k) (system_foreign k) hC v
      ((system_stock k).symm ▸ hv) ym D.resetClass [D.keyOf o.row.t]
      hvo hclass hnl with
    ⟨r', hr', x, hx, hvEq, hsite, A', hA', hvals⟩ | ⟨hextra, hdir⟩
  · exact ((hsites _ hsite) rfl).elim
  · refine ⟨hextra, rfl, ?_⟩
    rw [hvo]
    exact Option.some_ne_none _

end OldReceiver

namespace OldReceiver

/-- Evaluating a symbolic face cannot create a face from a blank. -/
private theorem symbolic_nonblank {D : Data} {κ : Kind} {r : Row}
    {d : Direction 3} {l : Label} (h : D.tile κ r d = some l) :
    κ.face d ≠ none := by
  intro hf
  rw [Data.tile_apply, hf] at h
  cases h

/-- The unchanged initial pair is shared by all four original shapes. -/
private theorem first_pair (k : Fin 4) (b bp : Bool) :
    ((FamilySelect.oddData k).slots b bp)[0]? =
      some (pos (-1) 1 1, BF0o.k0, Mode.plain) ∧
    ((FamilySelect.oddData k).slots b bp)[1]? =
      some (pos 0 1 1, BF0o.k1, Mode.plain) := by
  simp only [R5StarOddCbpRegistration.Elbow.source_slots]
  cases b <;> cases bp <;> exact ⟨rfl, rfl⟩

private theorem next_link {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y) :
    R5StarCbpStationLinks.KLink o.slot y := by
  have hyl := (List.getElem?_eq_some_iff.mp hy).1
  have hlink := R5StarCbpStationLinks.kchain_get
    ((FamilySelect.oddData k).slots o.row.b o.row.bp)
    ((Transport.old_good k).chain o.row.b o.row.bp) o.index hyl
  have hx := Option.some.inj
    ((List.getElem?_eq_getElem o.index_lt).symm.trans o.slot_at)
  have hy' := Option.some.inj
    ((List.getElem?_eq_getElem hyl).symm.trans hy)
  simpa only [hx, hy'] using hlink

/-- An outgoing path edge cannot be the designated incoming edge. -/
private theorem next_ne_input {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y)
    (q : Direction 3) (hq : nbr o.slot.1 q = y.1) :
    o.sourcePred ≠ q := by
  intro heq
  by_cases hi : o.index = 0
  · obtain ⟨hx0, hy1⟩ := first_pair k o.row.b o.row.bp
    have ho0 : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[0]? =
        some o.slot := by
      simpa only [hi] using o.slot_at
    have hy1' : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[1]? =
        some y := by
      simpa only [hi, Nat.zero_add] using hy
    have hox : o.slot = (pos (-1) 1 1, BF0o.k0, Mode.plain) :=
      Option.some.inj (ho0.symm.trans hx0)
    have hyy : y = (pos 0 1 1, BF0o.k1, Mode.plain) :=
      Option.some.inj (hy1'.symm.trans hy1)
    rw [← heq, o.sourcePred_zero hi, hox, hyy] at hq
    have hx := congrFun hq 0
    simp [nbr, Position.translate, Direction.step, zm, pos,
      AxisSign.coefficient] at hx
  · have hp := Transport.pred_neighbour (Transport.old_good k) o hi
    have hxy : o.previous.1 = y.1 := by
      rw [← hp, heq]
      exact hq
    have hj := OddSupport.old_index_eq_of_position k o.row.b o.row.bp
      (o.index - 1) (o.index + 1) o.previous y
      (o.previous_at hi) hy hxy
    omega

private theorem ordinary_receiver {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot ≠ OddSupport.readerSlot)
    (hfork : o.slot ≠ OddSupport.forkSlot)
    (d : Direction 3) (l : Label)
    (hs : o.sourceTile d = some l) (hd : d ≠ o.sourcePred)
    (v : PTile) (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v d.opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred := by
  have hn : o.index + 1 <
      ((FamilySelect.oddData k).slots o.row.b o.row.bp).length := by
    by_contra hn
    have hj : o.index =
        ((FamilySelect.oddData k).slots o.row.b o.row.bp).length - 1 := by
      have := o.index_lt
      omega
    apply hfork
    have hat : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[
        o.index]? = some OddSupport.forkSlot := by
      rw [hj]
      exact OddSupport.fork_at k o.row.b o.row.bp
    exact Option.some.inj (o.slot_at.symm.trans hat)
  let y : Slot := ((FamilySelect.oddData k).slots o.row.b o.row.bp)[o.index + 1]'hn
  have hy : ((FamilySelect.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y :=
    List.getElem?_eq_getElem hn
  obtain ⟨q, hq, F, hF, _⟩ := next_link o y hy
  have heq : routeDirection o.slot.1 y.1 = q :=
    R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ q hq
  have hio := next_ne_input o y hy q hq
  obtain ⟨li, hli⟩ := Transport.input_exists (Transport.old_good k) o
  have hsi : o.slot.2.1.face o.sourcePred ≠ none := symbolic_nonblank hli
  have hso : o.slot.2.1.face q ≠ none := by
    rw [hF]
    intro h
    cases h
  have hsd : o.slot.2.1.face d ≠ none := symbolic_nonblank hs
  rcases OddSupport.old_ordinary_support k o.row.b o.row.bp o.slot
      o.slot_mem hreader hfork o.sourcePred q d hio hsi hso hsd with hdi | hdq
  · exact False.elim (hd hdi)
  · have hdir : d = routeDirection o.slot.1 y.1 := hdq.trans heq.symm
    rw [hdir] at hs hr ⊢
    exact step_receiver o y hy l hs v hv hr

private theorem reader_input {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot = OddSupport.readerSlot) :
    o.sourcePred = xm := by
  have hi : o.index = 4 := OddSupport.reader_index k o.row.b o.row.bp
    o.index o.slot o.slot_at (by rw [hreader]; rfl)
  have hp := o.sourcePred_succ 3 (pos 1 1 0, BF0o.k3, Mode.plain)
    (by omega) (OddSupport.reader_previous k o.row.b o.row.bp)
  rw [hreader] at hp
  change o.sourcePred = (routeDirection (pos 1 1 0) (pos 2 1 0)).opposite at hp
  have hq : routeDirection (pos 1 1 0) (pos 2 1 0) = xp := by
    apply R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ xp
    funext a
    fin_cases a <;>
      simp [nbr, Position.translate, Direction.step, xp, pos,
        AxisSign.coefficient, Pi.single_apply]
  rw [hq] at hp
  exact hp

/-- The shape never reaches `(31,y,0)` with `y > 1` nor `(31,1,z)` with `z > 0`. -/
private theorem geomB_hi {p : Position 3}
    (h : PassDriverSelect.Data.geomB p = true) (h0 : p 0 = 31) :
    p = pos 31 1 0 ∨ 6 ≤ p 2 := by
  simp only [PassDriverSelect.Data.geomB, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h.2 with (h1 | h2) | h3
  · exact absurd h0 h1
  · exact Or.inl h2
  · exact Or.inr h3

private theorem not_geom_pos (p : Position 3)
    (h : PassDriverSelect.Data.geomB p = true) (h0 : p 0 = 31)
    (hne : p ≠ pos 31 1 0) (h2 : p 2 < 6) : False := by
  rcases geomB_hi h h0 with heq | h6
  · exact hne heq
  · omega

/-- The fork slot only ever draws from `xm`: no walk step enters `(31,1,0)`
from the two positions the checked shape leaves vacant beside it. -/
private theorem fork_input {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) :
    o.sourcePred = xm := by
  have hn : 2 ≤ ((FamilySelect.oddData k).slots o.row.b o.row.bp).length := by
    rw [OddSupport.shape_length]
    split <;> omega
  have hi : o.index ≠ 0 := by
    have hpos := o.index_lt
    have hlast := OddSupport.fork_index k o.row.b o.row.bp o.index o.slot
      o.slot_at (by rw [hfork]; rfl)
    omega
  obtain ⟨q, hq, F, -, hforkface⟩ :=
    Transport.preceding_link (Transport.old_good k) o hi
  have hprevpos : o.previous.1 = nbr o.slot.1 q.opposite :=
    (nbr_eq_iff o.previous.1 o.slot.1 q).mp hq
  have hinj : o.sourcePred = q.opposite := by
    have h1 : nbr o.slot.1 o.sourcePred = nbr o.slot.1 q.opposite := by
      rw [Transport.pred_neighbour (Transport.old_good k) o hi, hprevpos]
    apply Direction.step_injective
    funext axis
    have h := congrFun h1 axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hmem : o.previous ∈ (FamilySelect.oddData k).slots o.row.b o.row.bp := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (o.previous_at hi)
    rw [← heq]
    exact List.getElem_mem hlt
  have hgeom : PassDriverSelect.Data.geomB o.previous.1 = true :=
    List.all_eq_true.mp
      ((R5StarCbpStationLinks.odd_wf k).geometry o.row.b o.row.bp) o.previous hmem
  rw [hfork] at hforkface
  change BF0o.k132.face q.opposite = some F at hforkface
  have hxp : BF0o.k132.face xp = none := by
    rw [R5StarCbpStationLinks.face_xp]; rfl
  have hym : BF0o.k132.face ym = none := by
    rw [R5StarCbpStationLinks.face_ym]; rfl
  have hzm : BF0o.k132.face zm = none := by
    rw [R5StarCbpStationLinks.face_zm]; rfl
  rcases R5StarCbpStationLinks.dir_cases q.opposite with h | h | h | h | h | h
  · rw [hinj, h]
  · rw [h, hxp] at hforkface
    cases hforkface
  · rw [h, hym] at hforkface
    cases hforkface
  · -- a predecessor at `(31,2,0)` is outside the checked shape
    have hpp : o.previous.1 = pos 31 2 0 := by
      rw [hprevpos, h, hfork]
      funext i
      fin_cases i <;>
        simp [OddSupport.forkSlot, nbr, Position.translate, Direction.step, yp, pos,
          AxisSign.coefficient]
    exact (not_geom_pos _ hgeom (by rw [hpp]; norm_num [pos]) (by
      rw [hpp]
      intro hh
      have h1 := congrFun hh 1
      simp only [pos] at h1
      norm_num at h1) (by rw [hpp]; norm_num [pos])).elim
  · rw [h, hzm] at hforkface
    cases hforkface
  · -- a predecessor at `(31,1,1)` is outside the checked shape
    have hpp : o.previous.1 = pos 31 1 1 := by
      rw [hprevpos, h, hfork]
      funext i
      fin_cases i <;>
        simp [OddSupport.forkSlot, nbr, Position.translate, Direction.step, zp, pos,
          AxisSign.coefficient]
    exact (not_geom_pos _ hgeom (by rw [hpp]; norm_num [pos]) (by
      rw [hpp]
      intro hh
      have h2 := congrFun hh 2
      simp only [pos] at h2
      norm_num at h2) (by rw [hpp]; norm_num [pos])).elim

/-- Both reader branches occur in the original read shapes. -/
private theorem reader_next (k : Fin 4) (b bp : Bool) :
    ∃ y : Slot, ((FamilySelect.oddData k).slots b bp)[5]? = some y ∧
      nbr OddSupport.readerSlot.1 (if b then yp else ym) = y.1 := by
  rw [R5StarOddCbpRegistration.Elbow.source_slots]
  cases b <;> cases bp
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals
    funext a
    fin_cases a <;>
      simp [OddSupport.readerSlot, nbr, Position.translate, Direction.step,
        ym, yp, pos, AxisSign.coefficient, Pi.single_apply]

/-- Re-row the reader, whose labels depend only on the source state. -/
private theorem reader_receiver {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot = OddSupport.readerSlot)
    (b : Bool) (l : Label)
    (hs : o.sourceTile (if b then yp else ym) = some l)
    (v : PTile) (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v (if b then yp else ym).opposite = some l) :
    ∃ z : OldOccurrence k,
      v = z.sourceTile ∧ (if b then yp else ym).opposite = z.sourcePred := by
  let r : Row := (FamilySelect.oddData k).rowOf o.row.s b false
  have hrmem : r ∈ (FamilySelect.oddData k).rows :=
    (R5StarCbpStationLinks.odd_wf k).rowOf_mem o.row.s o.state.isLt b false
  let o' : OldOccurrence k :=
    { row := r
      row_mem := hrmem
      index := 4
      slot := OddSupport.readerSlot
      slot_at := OddSupport.reader_at k r.b r.bp }
  have htile : o'.sourceTile = o.sourceTile := by
    change (FamilySelect.oddData k).tile OddSupport.readerSlot.2.1 r =
      (FamilySelect.oddData k).tile o.slot.2.1 o.row
    rw [hreader]
    exact (FamilySelect.oddData k).closedB_sound BF0o.k4 [Sel.s]
      rfl o.row r rfl
  have hb : r.b = b := rfl
  obtain ⟨y, hy, hnext⟩ := reader_next k r.b r.bp
  have hy' : ((FamilySelect.oddData k).slots o'.row.b o'.row.bp)[
      o'.index + 1]? = some y := hy
  have hdir : routeDirection o'.slot.1 y.1 = (if b then yp else ym) := by
    apply R5StarOrientationSelectInput.routeDirection_eq_of_nbr
      _ _ (if b then yp else ym)
    simpa only [hb] using hnext
  have hs' : o'.sourceTile (routeDirection o'.slot.1 y.1) = some l := by
    rw [hdir, htile]
    exact hs
  have hr' : v (routeDirection o'.slot.1 y.1).opposite = some l := by
    rw [hdir]
    exact hr
  obtain ⟨z, hz, hzin⟩ := step_receiver o' y hy' l hs' v hv hr'
  exact ⟨z, hz, by simpa only [hdir] using hzin⟩

/-- The original odd outgoing law retains all rows, shapes and choices. -/
theorem orientation {k : Fin 4} (o : OldOccurrence k)
    (d : Direction 3) (l : Label)
    (hs : o.sourceTile d = some l) (hd : d ≠ o.sourcePred)
    (v : PTile) (hv : v ∈ (FamilySelect.oddData k).stock)
    (hr : v d.opposite = some l) :
    (∃ z : OldOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred) ∨
      (v ∈ (FamilySelect.oddData k).extras ∧ d.opposite = ym ∧ v ym ≠ none) := by
  have hsym : o.slot.2.1.face d ≠ none := symbolic_nonblank hs
  by_cases hreader : o.slot = OddSupport.readerSlot
  · have hi := reader_input o hreader
    have hfaces := OddSupport.reader_support d
      (by simpa only [hreader] using hsym)
    rcases hfaces with rfl | rfl | rfl
    · exact False.elim (hd hi.symm)
    · exact Or.inl (reader_receiver o hreader false l hs v hv hr)
    · exact Or.inl (reader_receiver o hreader true l hs v hv hr)
  · by_cases hfork : o.slot = OddSupport.forkSlot
    · have hi := fork_input o hfork
      have hfaces := OddSupport.fork_support d
        (by simpa only [hfork] using hsym)
      rcases hfaces with rfl | rfl | rfl
      · exact False.elim (hd hi.symm)
      · exact Or.inr (fork_yp_receiver o hfork l hs v hv hr)
      · exact Or.inl (fork_zp_receiver o hfork l hs v hv hr)
    · exact Or.inl (ordinary_receiver o hreader hfork d l hs hd v hv hr)

end OldReceiver

private theorem elbow_faceFor_ym (l : Label) :
    R5StarOddCbpRegistration.Elbow.faceFor l PassDriverSelect.ym =
      PassDriverSelect.ym := by
  unfold R5StarOddCbpRegistration.Elbow.faceFor
  split_ifs <;> rfl

/-- A numeric receiver of a noninput elbow face receives on its actual input. -/
theorem source_receiver_orientation {k : Fin 4} (o : OddOccurrence k)
    (d : Direction 3) (l : Label) (hs : o.sourceTile d = some l)
    (hd : d ≠ o.sourcePred) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).elbow.stock)
    (hr : v d.opposite = some l) :
    (∃ z : OddOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred) ∨
      (v ∈ (FamilySelect.oddData k).elbow.extras ∧
        d.opposite = PassDriverSelect.ym ∧ v PassDriverSelect.ym ≠ none) := by
  obtain ⟨a, rfl⟩ := Transport.mapOcc_surjective k o
  let oldd := R5StarOddCbpRegistration.Elbow.faceFor l d
  have hinv : R5StarOddCbpRegistration.Elbow.faceFor l oldd = d :=
    R5StarOddCbpRegistration.Elbow.faceFor_involutive l d
  have hsend : a.sourceTile oldd = some l :=
    (Transport.mapOcc_transport a d l).mp hs
  have hnoninput : oldd ≠ a.sourcePred := by
    intro equal
    have hinput : a.sourceTile a.sourcePred = some l := by
      simpa only [equal] using hsend
    have mapped := Transport.mapOcc_pred a l hinput
    rw [← equal, hinv] at mapped
    exact hd mapped.symm
  obtain ⟨w, hw, transport⟩ :=
    R5StarOddCbpRegistration.Elbow.stock_preimage k v hv
  have hrecv : w oldd.opposite = some l := by
    have h := (transport d.opposite l).mp hr
    simpa only [R5StarOddCbpRegistration.Elbow.faceFor_opposite] using h
  rcases OldReceiver.orientation (k := k) a oldd l hsend hnoninput w hw hrecv with
    ⟨z, hz, hinput⟩ | ⟨hextra, hinput, hblank⟩
  · subst w
    have hzin : z.sourceTile z.sourcePred = some l := by
      simpa only [hinput] using hrecv
    have mapped := Transport.mapOcc_pred z l hzin
    rw [← hinput, R5StarOddCbpRegistration.Elbow.faceFor_opposite, hinv] at mapped
    exact Or.inl ⟨Transport.mapOcc z,
      transport.unique (Transport.mapOcc_transport z), mapped.symm⟩
  · have hvw : v = w :=
      transport.unique (R5StarOddCbpRegistration.Elbow.extras_transport k w hextra)
    subst v
    have direction := congrArg (R5StarOddCbpRegistration.Elbow.faceFor l) hinput
    rw [R5StarOddCbpRegistration.Elbow.faceFor_opposite, hinv, elbow_faceFor_ym] at direction
    exact Or.inr ⟨hextra, direction, hblank⟩

namespace OddHead

open R5StarOrientationSelectOddExtras
  (sourceHead sourceBlank source_input source_output source_support source_coverage)
open FamilySelectKeyedRouteStructural (Key)
open R5NativeSelectClassifier (renderSelect)
open R5SelExhaustion (σk σk_opp σk_symm)
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationProjection
open DelayDepositRepairStock (PortCover not_cover_of_three oldFork_three)
open R5StarOrientationSelectHeader (cbp_not_E)

def tile (k : Fin 4) (key : Key) : PhysicalTile 3 String :=
  renderSelect k true (sourceHead key)

def pred (k : Fin 4) : Direction 3 := σk k PassDriverSelect.ym
def output (k : Fin 4) : Direction 3 := σk k PassDriverSelect.zp

def inputLabel (k : Fin 4) (key : Key) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex k)
    (FamilySelectSpelling.spell k
      (true, (42, [R5StarOrientationSelectExtras.keyCode key])))

def outputLabel (k : Fin 4) (key : Key) : String :=
  R5StarKeyedFibre.keyedLabel k true key (.tailEdge 0)

private theorem rendered_face (k : Fin 4) (v : PassDriverSelect.PTile)
    (d : Direction 3) :
    renderSelect k true v (σk k d) =
      (v d).map (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (true, l))) := by
  unfold renderSelect
  rw [FrozenFrames.tile_apply, σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, rendered_face, source_input] <;> rfl

theorem output_face (k : Fin 4) (key : Key) :
    tile k key (output k) = some (outputLabel k key) := by
  rw [tile, output, rendered_face, source_output, Option.map_some,
    R5StarOrientationSelectOddExtras.output_spelling] <;> rfl

theorem support (k : Fin 4) (key : Key) (e : Direction 3)
    (hne : tile k key e ≠ none) : e = pred k ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := Equiv.apply_symm_apply perm e
  have hs : sourceHead key d ≠ none := by
    intro hblank
    apply hne
    rw [← he, tile, rendered_face, hblank] <;> rfl
  rcases source_support key d hs with hi | ho
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · exact Or.inr (he.symm.trans (congrArg (σk k) ho))

theorem source_mem (k : Fin 4) (key : Key) :
    sourceHead key ∈ (FamilySelect.oddData k).elbow.stock := by
  apply ((FamilySelect.oddData k).elbow.mem_stock _).mpr
  apply Or.inr
  change sourceHead key ∈ (FamilySelect.oddData k).extras
  rw [R5StarOrientationSelectOddExtras.extras_eq]
  cases key <;> simp

theorem owning (k : Fin 4) (key : Key) :
    tile k key ∈ (FamilySelect.physicalFamily k).stock := by
  have htag : GlueLift.liftTile (fun l => (true, l)) (sourceHead key) ∈
      (CBPElbow.cbp k).stock := by
    rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨sourceHead key, source_mem k key, rfl⟩)
  rw [FamilySelect.stock_physicalFamily]
  refine Finset.mem_image.mpr
    ⟨GlueLift.liftTile (FamilySelectSpelling.spell k)
      (GlueLift.liftTile (fun l => (true, l)) (sourceHead key)), ?_, ?_⟩
  · change _ ∈ ((FamilySelect.stationStringFamily k).union
      (FamilySelectKeyedRouteStructural.stringFamily k)).stock
    rw [Family.stock_union]
    apply Finset.mem_union_left
    rw [FamilySelect.stationStringFamily, Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_, htag, rfl⟩
  · rw [R5SelExhaustion.liftTile_comp]
    rfl

theorem member_star (k : Fin 4) (key : Key) :
    tile k key ∈ DelayDepositRepairStock.starInventory.stock := by
  have h0 : tile k key ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨.cbp k, owning k key⟩
  have hkeep : ¬ P5ForkReplacementDesign.Delete6 (tile k key) := by
    intro hd
    obtain ⟨j, p, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hd
    have hc : PortCover (tile k key) := ⟨pred k, output k, support k key⟩
    rw [he] at hc
    exact not_cover_of_three _ (oldFork_three j p) hc
  have h5 : tile k key ∈ P5SeamRepair.r5InventorySeam.stock :=
    (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨h0, hkeep⟩)
  exact DelayDepositRepairStock.old_mem_star _ h5 (cbp_not_E k _ (owning k key))

theorem pred_ne_zp (k : Fin 4) : pred k ≠ PassDriverSelect.zp := by
  fin_cases k <;> intro h <;> cases h

theorem receiver (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hm : u (output k).opposite = some (outputLabel k key)) :
    u = renderKeyed k ⟨true, key, .tailRest 0⟩ := by
  have hf : u (σk k PassDriverSelect.zm) =
      some (R5StarKeyedFibre.keyedLabel k true key (.tailEdge 0)) := by
    rw [output, σk_opp] at hm
    exact hm
  have h := R5StarKeyedFibre.star_fibre k true key (.tailEdge 0)
    (by intro h; cases h) u hu (σk k PassDriverSelect.zm) hf
  have hi : (R5StarKeyedFibre.σ k).symm
      (σk k PassDriverSelect.zm) = PassDriverSelect.zm :=
    Equiv.symm_apply_apply _ _
  simp only [R5StarKeyedFibre.Concl, hi] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨_, hbad⟩
  · have he : r = .tailRest 0 :=
      R5StarOrientationSelectKeyedTail.tail_zero_role r hr
    subst r
    exact ht
  · cases hbad

theorem keyed_input (k : Fin 4) (key : Key) :
    (output k).opposite =
      R5StarOrientationKeyed.input (.keyed k ⟨true, key, .tailRest 0⟩) := by
  change (σk k PassDriverSelect.zp).opposite = σk k PassDriverSelect.zm
  exact σk_opp k PassDriverSelect.zp

theorem positive_contact (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw (tile k key) u e) :
    e = pred k ∨ ∃ child : R5StarOrientationKeyed.Src,
      R5StarOrientationKeyed.tileRaw child = u ∧
        e.opposite = R5StarOrientationKeyed.input child := by
  obtain ⟨label, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have hn : tile k key e ≠ none := by
    rw [hs]
    exact Option.some_ne_none label
  rcases support k key e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = outputLabel k key :=
      Option.some.inj (hs.symm.trans (output_face k key))
    have ht := receiver k key u hu (by simpa only [hl] using hr)
    exact Or.inr ⟨.keyed k ⟨true, key, .tailRest 0⟩,
      ht.symm, keyed_input k key⟩

end OddHead

theorem station_contact {k : Fin 4} (o : OddOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ DelayDepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength R5Platform.glue.interactionLaw o.tile other e) :
    e = o.pred ∨
      (∃ z : OddOccurrence k, other = z.tile ∧ e.opposite = z.pred) ∨
      (∃ key : FamilySelectKeyedRouteStructural.Key,
        other = OddHead.tile k key ∧ e.opposite = OddHead.pred k) := by
  let perm := FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : R5SelExhaustion.σk k d = e := Equiv.apply_symm_apply perm e
  by_cases hd : d = o.sourcePred
  · exact Or.inl (he.symm.trans (congrArg (R5SelExhaustion.σk k) hd))
  obtain ⟨label, hface, hother⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ bond
  change R5NativeSelectClassifier.renderSelect k true o.sourceTile e =
    some label at hface
  rw [← he] at hface
  unfold R5NativeSelectClassifier.renderSelect at hface
  rw [FrozenFrames.tile_apply, R5SelExhaustion.σk_symm] at hface
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def] at hface
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hface
  have hnot : ¬ (o.index = 0 ∧ d = zm) := by
    rintro ⟨hj, hz⟩
    exact hd (hz.trans (o.sourcePred_zero hj).symm)
  have fibre := R5StarOddSlotReceiver.slot_star_fibre k o.row o.row_mem
    o.index o.slot o.slot_at d l hl hnot
  have hm : other ∈ DelayDepositRepairStock.starInventory.fibre
      (R5SelExhaustion.σk k d).opposite
      (some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (true, l)))) := by
    apply Inventory.mem_fibre.mpr
    refine ⟨stock, ?_⟩
    simpa only [he, ← hlabel] using hother
  rw [fibre] at hm
  obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hm
  obtain ⟨hvstock, hvface⟩ := Finset.mem_filter.mp hv
  rcases source_receiver_orientation o d l hl hd v hvstock hvface with
    ⟨z, hz, hpred⟩ | ⟨hextra, hpred, hnonblank⟩
  · refine Or.inr (Or.inl ⟨z, ?_, ?_⟩)
    · exact hvEq.symm.trans (congrArg (R5NativeSelectClassifier.renderSelect k true) hz)
    · calc
        e.opposite = (R5SelExhaustion.σk k d).opposite :=
          congrArg Direction.opposite he.symm
        _ = R5SelExhaustion.σk k d.opposite := R5SelExhaustion.σk_opp k d
        _ = z.pred := congrArg (R5SelExhaustion.σk k) hpred
  · obtain ⟨key, hk⟩ := R5StarOrientationSelectOddExtras.source_coverage k v
      hextra ym hnonblank
    refine Or.inr (Or.inr ⟨key, ?_, ?_⟩)
    · exact hvEq.symm.trans (congrArg (R5NativeSelectClassifier.renderSelect k true) hk)
    · calc
        e.opposite = (R5SelExhaustion.σk k d).opposite :=
          congrArg Direction.opposite he.symm
        _ = R5SelExhaustion.σk k d.opposite := R5SelExhaustion.σk_opp k d
        _ = OddHead.pred k := congrArg (R5SelExhaustion.σk k) hpred

/-- Every original odd occurrence and every nonblank original odd extra. -/
inductive Src where
  | station (k : Fin 4) (o : OddOccurrence k)
  | head (k : Fin 4) (key : FamilySelectKeyedRouteStructural.Key)

def tileRaw : Src → PhysicalTile 3 String
  | .station _ o => o.tile
  | .head k key => OddHead.tile k key

def input : Src → Direction 3
  | .station _ o => o.pred
  | .head k _ => OddHead.pred k

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station _ o => Option.isSome_iff_exists.mpr o.input_exists
  | .head k key => by
      change (OddHead.tile k key (OddHead.pred k)).isSome = true
      rw [OddHead.input_face]
      rfl

theorem hinOK : ∀ s : Src,
    ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .station _ o => by
      rintro ⟨hz, L, hL, hport⟩
      rw [← hz] at hL
      change o.tile o.pred = some L at hL
      obtain ⟨l, hl⟩ := o.source_input_exists
      have hf := o.input_of_source l hl
      have he := Option.some.inj (hf.symm.trans hL)
      rw [← he] at hport
      exact R5StarOrientationSelectSeed.digitBF_not_port
        (o.label_digit o.sourcePred l hl) hport
  | .head k _ => by
      rintro ⟨hz, _⟩
      exact OddHead.pred_ne_zp k hz

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ o => o.member_star
  | .head k key => OddHead.member_star k key

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- Every actual row and every post-elbow slot, at its installed frame. -/
theorem station_coverage (k : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.oddData k).rows) (x : Slot)
    (hx : x ∈ (FamilySelect.oddData k).elbow.slots r.b r.bp) :
    ∃ s : Src, tileRaw s =
      renderSelect k true ((FamilySelect.oddData k).elbow.tile x.2.1 r) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  have hr' : r ∈ (FamilySelect.oddData k).elbow.rows := by
    rw [CBPElbow.rows_elbow]
    exact hr
  exact ⟨.station k ⟨r, hr', j, x, hj⟩, rfl⟩

/-- The only original numeric stock element outside the carrier is the blank guard. -/
theorem stock_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).elbow.stock) :
    (∃ s : Src, tileRaw s = renderSelect k true v) ∨
      v = R5StarOrientationSelectOddExtras.sourceBlank := by
  rcases (R5StarOrientationSelectOccurrence.stock_coverage
    (FamilySelect.oddData k).elbow v).mp hv with ⟨o, rfl⟩ | hextra
  · exact Or.inl ⟨.station k o, rfl⟩
  · change v ∈ (FamilySelect.oddData k).extras at hextra
    rw [R5StarOrientationSelectOddExtras.extras_eq] at hextra
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hextra
    rcases hextra with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨.head k .align, rfl⟩
    · exact Or.inl ⟨.head k .pace, rfl⟩
    · exact Or.inl ⟨.head k .fup, rfl⟩
    · exact Or.inl ⟨.head k .bterm, rfl⟩

/-- The sole external child is an actual source of the installed keyed block. -/
def KeyedChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ child : R5StarOrientationKeyed.Src,
    R5StarOrientationKeyed.tileRaw child = u ∧
      e.opposite = R5StarOrientationKeyed.input child

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
        (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        KeyedChild u e

theorem station_case (k : Fin 4) (o : OddOccurrence k) : Case (.station k o) := by
  intro u e hu hp
  rcases station_contact o u e hu hp with hi | ⟨z, ht, hd⟩ | ⟨key, ht, hd⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl ⟨.station k z, ht.symm, hd⟩)
  · exact Or.inr (Or.inl ⟨.head k key, ht.symm, hd⟩)

theorem head_case (k : Fin 4) (key : FamilySelectKeyedRouteStructural.Key) :
    Case (.head k key) := by
  intro u e hu hp
  rcases OddHead.positive_contact k key u e hu hp with hi | child
  · exact Or.inl hi
  · exact Or.inr (Or.inr child)

theorem case : ∀ s : Src, Case s
  | .station k o => station_case k o
  | .head k key => head_case k key

end

end Tile.Section4.Round3.R5StarOrientationOddsel

#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.case
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.hin
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.station_contact
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.station_coverage
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.stock_coverage
#print axioms Tile.Section4.Round3.R5StarOrientationOddsel.OddHead.positive_contact

-- Omit this namespace only from Lean 4.33's optional theorem-suggestion index;
-- its exporter exceeds the default recursion depth. All proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "R5StarOrientationOddsel"
