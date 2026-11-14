/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralDriverRoute
public import Tile.Checker.RouteExposedIndexedReceiverTransport

@[expose] public section


/-! Source-side open-face facts for the FAN station. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralOpenFaces

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralDriver

/-- Source constructors shared with the FUP entry or BF release interface.
All other source station labels belong to FAN's private semantic alphabet. -/
def SharedStationLabel : Label → Prop
  | .north (.lo _ .header 3) => True
  | .bfLaunch _ => True
  | .bfReaderStart _ => True
  | _ => False

def FanStationPrivate (g : Label) : Prop := ¬ SharedStationLabel g

/-- LU's back neighbour is the driver's parent blocker at the first move. -/
theorem first_lu_back_mem_parent
    (p : Parity) (s : State) (b final : Bool) :
    nbr ((fanDriver p).first s b).1 zm ∈
      (fanDriver p).carried s b final ∪
        (fanDriver p).parent s b final := by
  refine Finset.mem_union_right _ ?_
  change nbr (pos (-1) 1 1) zm ∈
    ({pos (-1) 1 0} : Finset (Position 3))
  have hpos : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by decide
  simpa [hpos]

/-- Every route cut starting at the structural FAN blockers occupies the
first LU back neighbour; that face is therefore not an exposed query. -/
theorem first_lu_back_occupied_of_cut
    (S : System 3 Label) (st : S.State)
    (p : Parity) (s : State) (b final : Bool)
    (hcut : RouteCut S st
      ((fanDriver p).carried s b final ∪
        (fanDriver p).parent s b final)
      ((fanDriver p).template s b ++
        [(fanDriver p).exit s b final])) :
    ¬ Configuration.Vacant st.1
      (nbr ((fanDriver p).first s b).1 zm) :=
  hcut.1 _ (first_lu_back_mem_parent p s b final)

/-- The first LU tile can expose a shared source label only on its occupied
back face, and then only in the header state. -/
theorem first_lu_shared_only_back
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : ((fanDriver p).first s b).2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ e = zm := by
  by_cases he : e = zm
  · subst e
    simp [fanDriver, readerTile, zm, xp] at hface
    subst g
    cases s <;> simp [SharedStationLabel] at hshared ⊢
  · by_cases hx : e = xp
    · subst e
      simp [fanDriver, readerTile, zm, xp] at hface
      subst g
      simp [SharedStationLabel] at hshared
    · simp [fanDriver, readerTile, he, hx] at hface

/-- Across all eight reader roles, the only shared-label occurrence is the
header LU's back face. -/
theorem reader_shared_only_header_lu
    (p : Parity) (s : State) (b : Bool)
    (r : Role) (e : Direction 3) (g : Label)
    (hface : readerTile p s b r e = some g)
    (hshared : SharedStationLabel g) :
    r = .lu ∧ s = .header ∧ e = zm := by
  cases r with
  | lu =>
      have hfirst : ((fanDriver p).first s b).2 e = some g := by
        cases b <;> simpa [fanDriver, readerTile] using hface
      have h := first_lu_shared_only_back p s b e g hfirst hshared
      exact ⟨rfl,h.1,h.2⟩
  | ln => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | pb => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | bl => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | en => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branch => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchBack => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchLow => simp [readerTile] at hface; split_ifs at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]

/-- The reader prefix has a unique shared-label occurrence: its first LU
move in the header state, queried from the back. -/
theorem readerPiece_shared_only_first
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ readerPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ m = (fanDriver p).first s b ∧ e = zm := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  have ht : readerTile p s b r e = some g := by
    rw [← congrArg Prod.snd hr] at hface
    exact hface
  obtain ⟨hrlu, hs, he⟩ := reader_shared_only_header_lu p s b r e g ht hshared
  subst r
  refine ⟨hs, ?_, he⟩
  rw [← hr]
  cases b <;> rfl

/-- The source FAN transition never returns to the header control state. -/
theorem nextState_ne_header (s : State) (b : Bool) :
    nextState s b ≠ .header := by
  cases s <;> cases b <;>
    simp [nextState, step] <;>
    split_ifs <;> simp_all

theorem guideTile_private
    (p : Parity) (s : State) (i : Fin 63)
    (e : Direction 3) (g : Label)
    (hface : guideTile p s i e = some g) : FanStationPrivate g := by
  intro hs
  simp [guideTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem excursionTile_private
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (e : Direction 3) (g : Label)
    (hface : excursionTile p s b i e = some g) : FanStationPrivate g := by
  intro hs
  simp [excursionTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem forkTile_private
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : forkTile p s b e = some g) : FanStationPrivate g := by
  intro hs
  simp [forkTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel, nextState_ne_header]

theorem guidePiece_private
    (p : Parity) (s : State) (m : PhysicalMove 3 Label)
    (hm : m ∈ guidePiece p s)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : guideTile p s i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact guideTile_private p s i e g ht

theorem excursionPiece_private
    (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label)
    (hm : m ∈ excursionPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : excursionTile p s b i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact excursionTile_private p s b i e g ht

def PrivateTile (t : PhysicalTile 3 Label) : Prop :=
  ∀ e g, t e = some g → FanStationPrivate g

private theorem tile2_private (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : FanStationPrivate g₁) (h₂ : FanStationPrivate g₂) :
    PrivateTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hface
  simp [tile2] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    assumption

private theorem startTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startTile p s b) := by
  cases p <;> exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem startSecondTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startSecondTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem bridgeStartTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (bridgeStartTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem northCornerTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (northCornerTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem northRunTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    PrivateTile (northRunTile p s b i) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem evenTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

private theorem oddTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

private theorem rawStorePiece_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece p s b, PrivateTile m.2 := by
  cases p
  · simp [rawStorePiece, startTile_private, bridgeStartTile_private,
      northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private false s b i
    · exact evenTerminal_private false s b (a, t) h
  · simp [rawStorePiece, startTile_private, startSecondTile_private,
      bridgeStartTile_private, northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private true s b i
    · exact oddTerminal_private true s b (a, t) h

private theorem storeBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (storeBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem changedStoreTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedStoreTile p s b q t) := by
  intro e g hface
  simp only [changedStoreTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeStorePiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeStorePiece] at hm
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hm
  have ht : PrivateTile t := rawStorePiece_private p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact storeBridge_private p s b e g hface
    · have hf : changedStoreTile p s b q t e = some g := by
        simpa only [hbridge] using hface
      exact changedStoreTile_private p s b q t ht e g hf
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact changedStoreTile_private p s b q t ht e g hface

private theorem returnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (returnTile p s b i) := by
  intro e g hface
  simp [returnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [FanStationPrivate, SharedStationLabel]

private theorem changedReturnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (changedReturnTile p s b i) := by
  intro e g hface
  simp only [changedReturnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact returnTile_private p s b i e g hface

private theorem returnBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (returnBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

private theorem nativeReturnPath_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPath p s b, PrivateTile m.2 := by
  intro m hm
  simp only [nativeReturnPath] at hm
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hm
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact changedReturnTile_private p s b i
    · exact returnBridge_private p s b
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact changedReturnTile_private p s b i

private theorem next_lo_private (p : Parity) (s : State) (b : Bool)
    (level : Nat) :
    FanStationPrivate (.north (.lo p (nextState s b) level)) := by
  intro hs
  have hn := nextState_ne_header s b
  cases hq : nextState s b <;>
    simp [SharedStationLabel, hq] at hs <;>
    exact hn hq

private theorem evenLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals exact tile2_private _ _ _ _ (next_lo_private p s b _) (next_lo_private p s b _)

private theorem oddLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact tile2_private _ _ _ _
    (next_lo_private p s b _) (next_lo_private p s b _)

private theorem changedLoTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedLoTile p s b q t) := by
  intro e g hface
  simp only [changedLoTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeReturnPiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeReturnPiece, List.mem_append] at hm
  rcases hm with hpath | htail
  · exact nativeReturnPath_private p s b m hpath e g hface
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : PrivateTile t := by
      cases p
      · exact evenLoTail_private false s b (q, t) (by simpa using hraw)
      · exact oddLoTail_private true s b (q, t) (by simpa using hraw)
    exact changedLoTile_private p s b q t ht e g hface

/-- Every nonblank source station face is FAN-private, except the header LU
back face carrying the shared FUP entry label. -/
theorem station_face_private_or_entry
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g ∨
      (s = .header ∧ m = (fanDriver p).first s b ∧ e = zm ∧
        g = .north (.lo p .header 3)) := by
  unfold stationPiece at hm
  rcases List.mem_append.mp hm with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hfront | hexcursion
        · rcases List.mem_append.mp hfront with hreader | hstore
          · by_cases hp : FanStationPrivate g
            · exact Or.inl hp
            · have hs : SharedStationLabel g := not_not.mp hp
              obtain ⟨hstate, hfirst, hback⟩ :=
                readerPiece_shared_only_first p s b m hreader e g hface hs
              right
              refine ⟨hstate, hfirst, hback, ?_⟩
              rw [hfirst, hstate, hback] at hface
              simpa [fanDriver, readerTile, zm, xp] using hface.symm
          · exact Or.inl (nativeStorePiece_private p s b m hstore e g hface)
        · exact Or.inl (excursionPiece_private p s b m hexcursion e g hface)
      · exact Or.inl (nativeReturnPiece_private p s b m hreturn e g hface)
    · exact Or.inl (guidePiece_private p (nextState s b) m hguide e g hface)
  · have hm' : m = (pos 31 1 0, forkTile p s b) :=
      List.mem_singleton.mp hfork
    subst m
    exact Or.inl (forkTile_private p s b e g hface)

/-- The FAN route's open nonblank station faces all have FAN-private source
labels. The only shared source face is already in the initial parent cut. -/
theorem station_open_nonblank_private
    (p : Parity) (s : State) (b final : Bool)
    (occupied : Finset (Position 3))
    (hbase :
      (fanDriver p).carried s b final ∪
          (fanDriver p).parent s b final ⊆ occupied)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ (fanDriver p).template s b)
    (e : Direction 3) (g : Label)
    (hopen : nbr m.1 e ∉ occupied)
    (hface : m.2 e = some g) :
    FanStationPrivate g := by
  change m ∈ stationPiece p s b at hm
  rcases station_face_private_or_entry p s b m hm e g hface with
    hprivate | ⟨_, hmfirst, he, _⟩
  · exact hprivate
  · rw [hmfirst, he] at hopen
    exact False.elim (hopen (hbase (first_lu_back_mem_parent p s b final)))

#print axioms first_lu_back_mem_parent
#print axioms first_lu_back_occupied_of_cut
#print axioms first_lu_shared_only_back
#print axioms reader_shared_only_header_lu
#print axioms readerPiece_shared_only_first
#print axioms nextState_ne_header
#print axioms guideTile_private
#print axioms excursionTile_private
#print axioms forkTile_private
#print axioms guidePiece_private
#print axioms excursionPiece_private
#print axioms nativeStorePiece_private
#print axioms nativeReturnPiece_private
#print axioms station_face_private_or_entry
#print axioms station_open_nonblank_private

end Tile.Section4.U4.FanStructuralOpenFaces
