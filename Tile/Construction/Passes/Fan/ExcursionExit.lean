/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionJoint

@[expose] public section


/-! The excursion exit receiver is the first native return tile.
All other native constructors are excluded before assembling the sentinel step. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station

def NoExit (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) , t e ≠
      some (.excursion q st bit .exit)

private theorem noExit_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit, g₁ ≠ .excursion q st bit .exit) (h₂ : ∀ q st bit,
        g₂ ≠ .excursion q st bit .exit) :
    NoExit (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit (Option.some.inj h)
  · exact fun h => h₂ q st bit (Option.some.inj h)
  · simp

theorem noExit_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExit (readerTile p s b r) := by
  intro e q st bit
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExit_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExit x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExit_readerTile p s b r

private theorem noExit_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExit (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExit_tile2
  · intro q st bit; simp
  · intro q st bit; simp

private theorem noExit_startTile (p : Parity) (s : State) (b : Bool) :
    NoExit (startTile p s b) := by
  cases p <;> exact noExit_north_tile2 _ _ _ _

private theorem noExit_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExit (startSecondTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

private theorem noExit_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExit (bridgeStartTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

private theorem noExit_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExit (northCornerTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

private theorem noExit_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExit (northRunTile p s b i) := by
  exact noExit_north_tile2 _ _ _ _

private theorem noExit_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExit x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

private theorem noExit_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExit x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

theorem noExit_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExit x.2 := by
  cases p
  · simp [rawStorePiece, noExit_startTile, noExit_bridgeStartTile,
      noExit_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExit_northRunTile false s b i
    · exact noExit_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExit_startTile, noExit_startSecondTile,
      noExit_bridgeStartTile, noExit_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExit_northRunTile true s b i
    · exact noExit_oddTerminal true s b (a, t) h

private theorem noExit_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExit (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> simp

private theorem noExit_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExit t) :
    NoExit (changedStoreTile p s b q t) := by
  intro e r st bit
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion exit label on every face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExit_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExit x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExit t := noExit_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExit_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExit_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExit_changedStoreTile p s b q t ht

private theorem noExit_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExit t) :
    NoExit (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit

private theorem noExit_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExit x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

private theorem noExit_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExit x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExit_north_tile2 _ _ _ _

theorem noExit_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExit (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExit (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExit (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit .exit)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .exit)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .exit)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      simp only [roleTile, headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
              (.route p .upperStart) (fun j => .route p (.headEdge j))
              none i (.excursion q st bit .exit) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.excursion q st bit .exit) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExit (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExit x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp


/-- Every native return path contains its source entry vertex. -/
theorem return_length_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

def firstReturnIndex (p : Parity) (s : State) (b : Bool) :
    Fin (returnPoints p (output s b).1).length := ⟨0,return_length_pos p _⟩

/-- The exit label occurs in a patched return tile precisely at its entry.
The label itself recovers the entire parity/control/read key. -/
theorem changedReturn_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length)
    (hf : changedReturnTile q u c j zm = some (.excursion p s b .exit)) :
    changedReturnTile q u c j = changedReturnTile p s b (firstReturnIndex p s b) := by
  by_cases hz : j.val = 0
  · have hf' : some (Label.excursion q u c .exit) = some (.excursion p s b .exit) := by
      simpa [changedReturnTile,hz,zm,xm] using hf
    obtain ⟨hq,hu,hc,_⟩ := Label.excursion.inj (Option.some.inj hf')
    subst q
    subst u
    subst c
    have hj : j = firstReturnIndex p s b := Fin.ext hz
    subst j
    rfl
  · apply False.elim
    apply noExit_returnTile q u c j zm p s b
    simpa [changedReturnTile,hz,zm,xm,ym,yp] using hf

/-- Return bridges use north ports, so a return-path receiver comes from
one of its source-indexed patched vertices. -/
theorem returnPath_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeReturnPath q u c)
    (hf : x.2 zm = some (.excursion p s b .exit)) :
    x.2 = changedReturnTile p s b (firstReturnIndex p s b) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown q (output u c).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact changedReturn_exit_receiver p q s u b c j hf
    · have hn : NoExit (returnBridge q u c).2 := by
        apply noExit_north_tile2
      exact False.elim (hn zm p s b hf)
  · simp [hc] at hj
    subst x
    exact changedReturn_exit_receiver p q s u b c j hf

/-- The LO tail carries only north/guide ports, so it cannot add a second
excursion exit receiver. -/
theorem returnPiece_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeReturnPiece q u c)
    (hf : x.2 zm = some (.excursion p s b .exit)) :
    x.2 = changedReturnTile p s b (firstReturnIndex p s b) := by
  rcases List.mem_append.mp hx with hp | ht
  · exact returnPath_exit_receiver p q s u b c x hp hf
  · obtain ⟨⟨a,t⟩,ha,rfl⟩ := List.mem_map.mp ht
    have hn : NoExit t := by
      cases q
      · exact noExit_evenLoTail false u c (a,t) (by simpa using ha)
      · exact noExit_oddLoTail true u c (a,t) (by simpa using ha)
    exact False.elim (noExit_changedLoTile q u c a t hn zm p s b hf)

/-- The last excursion edge rises into the native return entry. -/
theorem last_up (w : Output) (i : Fin (excursionPoints w).length)
    (hlast : i.val + 1 = (excursionPoints w).length) :
    toward (excursionPoint w i) (Tile.Construction.Passes.Fan.StructuralExcursion.successor w i) =
        zp := by
  decide +revert

/-- An excursion tile cannot receive an exit on its downward face: only
its last outgoing face owns that port, and that face points upward. -/
theorem excursion_noExitZm (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i zm ≠ some (.excursion q u c .exit) := by
  intro hf
  simp only [excursionTile] at hf
  split_ifs at hf with hin hout
  · have hg := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    simp only [Tile.Construction.Passes.Fan.StructuralExcursion.incoming] at hg
    split_ifs at hg <;> contradiction
  · have hg := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hlast : i.val + 1 = (excursionPoints (output s b)).length := by
      by_cases hn : i.val + 1 < (excursionPoints (output s b)).length
      · simp [Tile.Construction.Passes.Fan.StructuralExcursion.outgoing,hn] at hg
      · omega
    rw [last_up _ _ hlast] at hout
    simp [zm,zp] at hout

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The sole station exit receiver is the first native return tile. -/
theorem station_exit_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.excursion p s b .exit)) :
    t = changedReturnTile p s b (firstReturnIndex p s b) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | hexc
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noExit_readerPiece q u c (x,t) hreader zm p s b hf)
          · exact False.elim (noExit_nativeStorePiece q u c (x,t) hstore zm p s b hf)
        · obtain ⟨j,_,he⟩ := List.mem_map.mp hexc
          have ht := congrArg Prod.snd he
          change excursionTile q u c j = t at ht
          rw [← ht] at hf
          exact False.elim (excursion_noExitZm q p u s c b j hf)
      · exact returnPiece_exit_receiver p q s u b c (x,t) hr hf
    · exact False.elim (guide_noExit q (nextState u c) (x,t) hg zm p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noExit_forkTile q u c zm p s b hf)

/-- The source entry is present even when a later return vertex inserts a bridge. -/
theorem firstReturn_mem_station (p : Parity) (s : State) (b : Bool) :
    changedReturnTile p s b (firstReturnIndex p s b) ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  let i := firstReturnIndex p s b
  let a := returnPoint p (output s b).1 i
  refine ⟨p,s,b,northShift (sourceStoreY (output s b).1) (pos a.1 a.2.1 a.2.2),?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  split_ifs <;> simp [a,i]

theorem firstReturn_face (p : Parity) (s : State) (b : Bool) :
    changedReturnTile p s b (firstReturnIndex p s b) zm = some (.excursion p s b .exit) := by
  simp [changedReturnTile,firstReturnIndex,zm,xm]

/-- Exact station-level exit handoff fibre. -/
theorem station_exit_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.excursion p s b .exit)) =
      {changedReturnTile p s b (firstReturnIndex p s b)} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_exit_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨firstReturn_mem_station p s b,firstReturn_face p s b⟩

/-- No release or BF launcher role adds an excursion-exit receiver. -/
theorem canonical_exit_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.excursion p s b .exit)) =
      {changedReturnTile p s b (firstReturnIndex p s b)} := by
  let g : Option Label := some (.excursion p s b .exit)
  have hr : routeRoleFamily.fibre zm g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noExit q r zm p s b hf
  have hb : bfLauncherFamily.fibre zm g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,g,zm] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre zm g ∪ routeRoleFamily.fibre zm g) ∪
    bfLauncherFamily.fibre zm g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_exit_fibre p s b

open Tile.ATAM
open Tile.Construction.Passes.Fan.ExcursionReceivers

/-- The final excursion step hands off to the patched return entry; earlier
steps continue to the next private excursion index. -/
def nextTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) : PhysicalTile 3 Label :=
  if h : i.val + 1 < (excursionPoints (output s b)).length then
    excursionTile p s b ⟨i.val + 1,h⟩
  else changedReturnTile p s b (firstReturnIndex p s b)

/-- Every excursion outgoing face, including its exit sentinel, has the
specified unique receiver in the FAN-local canonical union. -/
theorem outgoing_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    canonicalFanFamily.fibre
      (toward (excursionPoint (output s b) i)
        (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)).opposite
      (some (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing
          (output s b) i))) =
      {nextTile p s b i} := by
  by_cases hi : i.val + 1 < (excursionPoints (output s b)).length
  · simpa [nextTile,hi] using Tile.Construction.Passes.Fan.ExcursionJoint.canonical_fibre p s b i hi
  · have hl : i.val + 1 = (excursionPoints (output s b)).length := by omega
    rw [last_up _ _ hl]
    simpa [nextTile,hi,Tile.Construction.Passes.Fan.StructuralExcursion.outgoing,
      zp,zm,Direction.opposite,AxisSign.opposite] using canonical_exit_fibre p s b

/-- Convert a proved canonical fibre into the executable index query used
by LocalStepOK. Blank producer faces are deliberately outside this adapter. -/
theorem indexedIncoming_of_fibre (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (t target : PhysicalTile 3 Label) (d : Direction 3) (g : Label)
    (hface : t d = some g)
    (hfibre : canonicalFanFamily.fibre d.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) t d = {target} := by
  rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
  ext u
  rw [mem_incomingTiles,hface]
  constructor
  · rintro ⟨hu,hbond⟩
    obtain ⟨g',hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hf : u d.opposite = some g := by rw [hg,Option.some.inj he]
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using hu,hf⟩
    rw [hfibre] at hm
    exact hm
  · intro hu
    have hm : u ∈ canonicalFanFamily.fibre d.opposite (some g) := by
      rw [hfibre]; exact hu
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    exact ⟨by simpa only [hstock] using hs,
      (GluePhysics.bond_pos_iff S.glue _ _).mpr ⟨g,hf,rfl,hpos g⟩⟩

/-- A local excursion step includes the final native-return handoff. The
only non-route glue faces its placed predecessor. -/
theorem localStep_all (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)) ∉ occupied)
    (hprev : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,excursionTile p s b i),
        toward (excursionPoint (output s b) i)
            (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i),
        (nbr q (toward (excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)),
              nextTile p s b i)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · exact indexedIncoming_of_fibre S hstock hpos _ _ _ _
      (outgoing_face p s b i) (outgoing_fibre p s b i)
  · intro e he
    by_cases hp : e = toward (excursionPoint (output s b) i)
        (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [excursionTile,hp,he])

#print axioms changedReturn_exit_receiver
#print axioms returnPiece_exit_receiver
#print axioms canonical_exit_fibre
#print axioms outgoing_fibre
#print axioms localStep_all
end Tile.Construction.Passes.Fan.ExcursionExit
