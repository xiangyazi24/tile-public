/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralRoute
public import Tile.Section4.U4.FanStructuralCore
public import Tile.Section4.U4.FanStructuralStation
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
The native FAN store and return roles carry no BF0 launch label.  The north17
bridge and FAN excursion patches only replace faces by north or excursion
ports; they preserve this property without enumerating a station stock.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralLaunchStoreReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralLaunchFibre

private theorem noLaunch_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoLaunch (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noLaunch_tile2
  · intro q; simp
  · intro q; simp

private theorem noLaunch_startTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (startTile p s b) := by
  cases p <;> exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (startSecondTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (bridgeStartTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (northCornerTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLaunch (northRunTile p s b i) := by
  exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLaunch x.2 := by
  cases p
  · simp [rawStorePiece, noLaunch_startTile, noLaunch_bridgeStartTile,
      noLaunch_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLaunch_northRunTile false s b i
    · exact noLaunch_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noLaunch_startTile, noLaunch_startSecondTile,
      noLaunch_bridgeStartTile, noLaunch_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLaunch_northRunTile true s b i
    · exact noLaunch_oddTerminal true s b (a, t) h

private theorem noLaunch_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLaunch (returnTile p s b i) := by
  intro e q
  simp only [returnTile]
  split_ifs <;> simp

private theorem noLaunch_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLaunch t) :
    NoLaunch (changedStoreTile p s b q t) := by
  intro e r
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the BF0 launch label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noLaunch_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLaunch t := noLaunch_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLaunch_north_tile2 _ _ _ _
    · simpa only [hbridge] using noLaunch_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLaunch_changedStoreTile p s b q t ht

private theorem noLaunch_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoLaunch (changedReturnTile p s b i) := by
  intro e q
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noLaunch_returnTile p s b i e q

private theorem noLaunch_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLaunch t) :
    NoLaunch (changedLoTile p s b q t) := by
  intro e r
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r

private theorem noLaunch_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

private theorem noLaunch_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoLaunch x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noLaunch_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the BF0 launch label on every face. -/
theorem noLaunch_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLaunch_changedReturnTile p s b i
    · exact noLaunch_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noLaunch_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude BF0 launch on every face. -/
theorem noLaunch_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noLaunch_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoLaunch t := by
      cases p
      · exact noLaunch_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noLaunch_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noLaunch_changedLoTile p s b q t ht

end Tile.Section4.U4.FanStructuralLaunchStoreReturn

#check @Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_rawStorePiece
#check @Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeStorePiece
#check @Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeReturnPath
#check @Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeReturnPiece
#print axioms Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_rawStorePiece
#print axioms Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeStorePiece
#print axioms Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeReturnPath
#print axioms Tile.Section4.U4.FanStructuralLaunchStoreReturn.noLaunch_nativeReturnPiece

/-! Source edge numbers identify west-corridor receivers. This is a local
family theorem; exclusion of the other FAN families remains separate. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 Tile.Section4.U4.FanStructuralCore

def incomingCode : WestPort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .arrive => 30

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (westIncoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [westIncoming, incomingCode, hi]
  · simp [westIncoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective westIncoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

theorem west_fibre_xp (p : Parity) (i : Fin 30) :
    westFamily.fibre xp (some (.west p (westIncoming i))) =
      {westTile p i} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨⟨q,j⟩, hj⟩ := Family.mem_stock.mp ht
    change westTile q j = t at hj
    rw [← hj] at hface ⊢
    have hlabel : Label.west q (westIncoming j) = .west p (westIncoming i) := by
      simpa [westTile] using hface
    have hp : q = p := (Label.west.inj hlabel).1
    have hi : j = i := incoming_injective (Label.west.inj hlabel).2
    subst q; subst j
    simp
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Family.gen_mem_stock westFamily (p,i), by simp [westTile]⟩

theorem west_next_fibre (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30) :
    westFamily.fibre xp (westTile p i xm) = {westTile p ⟨i.val + 1,hi⟩} := by
  rw [west_edge p i hi]
  simpa [westTile] using west_fibre_xp p ⟨i.val + 1,hi⟩

#print axioms west_fibre_xp
#print axioms west_next_fibre

end Tile.Section4.U4.FanStructuralWestReceivers

/-! Native stations never expose release-route west ports. The proof follows
source components and face patches; it supplies the station exclusion for
the joint FAN west receiver law. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation

def NoWest (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (w : WestPort), t e ≠ some (.west q w)

private theorem noWest_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .west q w) (h₂ : ∀ q w, g₂ ≠ .west q w) :
    NoWest (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noWest_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoWest (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noWest_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoWest (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noWest_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoWest (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noWest_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoWest x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noWest_readerTile p s b r

theorem noWest_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_guideTile p s i

theorem noWest_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_excursionTile p s b i


private theorem noWest_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoWest (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noWest_tile2
  · intro q w; simp
  · intro q w; simp

private theorem noWest_startTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startTile p s b) := by
  cases p <;> exact noWest_north_tile2 _ _ _ _

private theorem noWest_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startSecondTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

private theorem noWest_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoWest (bridgeStartTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

private theorem noWest_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoWest (northCornerTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

private theorem noWest_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoWest (northRunTile p s b i) := by
  exact noWest_north_tile2 _ _ _ _

private theorem noWest_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

private theorem noWest_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoWest x.2 := by
  cases p
  · simp [rawStorePiece, noWest_startTile, noWest_bridgeStartTile,
      noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile false s b i
    · exact noWest_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noWest_startTile, noWest_startSecondTile,
      noWest_bridgeStartTile, noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile true s b i
    · exact noWest_oddTerminal true s b (a, t) h

private theorem noWest_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

private theorem noWest_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noWest_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoWest t := noWest_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_north_tile2 _ _ _ _
    · simpa only [hbridge] using noWest_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noWest_changedStoreTile p s b q t ht

private theorem noWest_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noWest_returnTile p s b i e q w

private theorem noWest_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

private theorem noWest_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

private theorem noWest_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noWest_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noWest_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_changedReturnTile p s b i
    · exact noWest_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noWest_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noWest_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noWest_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoWest t := by
      cases p
      · exact noWest_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noWest_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noWest_changedLoTile p s b q t ht


theorem noWest_forkTile (p : Parity) (s : State) (b : Bool) :
    NoWest (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noWest_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoWest x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noWest_readerPiece p s b x hreader
  · exact noWest_nativeStorePiece p s b x hstore
  · exact noWest_excursionPiece p s b x hexcursion
  · exact noWest_nativeReturnPiece p s b x hreturn

theorem noWest_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoWest x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noWest_nativeStationPiece p s b x hnative
  · exact noWest_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noWest_forkTile p s b

theorem stationFamily_noWest (e : Direction 3) (q : Parity) (w : WestPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.west q w) := by
  obtain ⟨i, hi⟩ := Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noWest_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

#print axioms stationFamily_noWest

end Tile.Section4.U4.FanStructuralWestExclusion

/-! Native FAN station components never expose the guide's indexed internal
edge labels. The entrance handoff is distinct from `.edge k`; guide tiles
itself are intentionally outside `nativeStationPiece`. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralGuideEdgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation

def NoGuideEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (k : Fin 62), t e ≠ some (.guide q st (.edge k))

private theorem noGuideEdge_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st k, g₁ ≠ .guide q st (.edge k)) (h₂ : ∀ q st k, g₂ ≠ .guide q st (.edge k)) :
    NoGuideEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st k
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noGuideEdge_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoGuideEdge (readerTile p s b r) := by
  intro e q st k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noGuideEdge_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideEdge (excursionTile p s b i) := by
  intro e q st k
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noGuideEdge_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoGuideEdge x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noGuideEdge_readerTile p s b r

theorem noGuideEdge_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoGuideEdge x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGuideEdge_excursionTile p s b i


private theorem noGuideEdge_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoGuideEdge (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noGuideEdge_tile2
  · intro q st k; simp
  · intro q st k; simp

private theorem noGuideEdge_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (startTile p s b) := by
  cases p <;> exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (startSecondTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (bridgeStartTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (northCornerTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideEdge (northRunTile p s b i) := by
  exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideEdge x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_bridgeStartTile,
      noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile false s b i
    · exact noGuideEdge_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_startSecondTile,
      noGuideEdge_bridgeStartTile, noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile true s b i
    · exact noGuideEdge_oddTerminal true s b (a, t) h

private theorem noGuideEdge_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEdge (returnTile p s b i) := by
  intro e q st k
  simp only [returnTile]
  split_ifs <;> simp

private theorem noGuideEdge_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedStoreTile p s b q t) := by
  intro e r st k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st k

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the guide internal-edge label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noGuideEdge_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEdge t := noGuideEdge_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_north_tile2 _ _ _ _
    · simpa only [hbridge] using noGuideEdge_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedStoreTile p s b q t ht

private theorem noGuideEdge_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEdge (changedReturnTile p s b i) := by
  intro e q st k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noGuideEdge_returnTile p s b i e q st k

private theorem noGuideEdge_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedLoTile p s b q t) := by
  intro e r st k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st k

private theorem noGuideEdge_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

private theorem noGuideEdge_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noGuideEdge_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the guide internal-edge label on every face. -/
theorem noGuideEdge_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_changedReturnTile p s b i
    · exact noGuideEdge_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude guide internal-edge on every face. -/
theorem noGuideEdge_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGuideEdge_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEdge t := by
      cases p
      · exact noGuideEdge_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noGuideEdge_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noGuideEdge_changedLoTile p s b q t ht


theorem noGuideEdge_forkTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (forkTile p s b) := by
  intro e q st k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

/-- Reader, native store, excursion, and return patches can hand off through
`guide.entrance`, but none owns an indexed interior guide edge. The guide
tiles are outside this native piece and are treated by the joint receiver. -/
theorem nativeStationPiece_noGuideEdge (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoGuideEdge x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noGuideEdge_readerPiece p s b x hreader
  · exact noGuideEdge_nativeStorePiece p s b x hstore
  · exact noGuideEdge_excursionPiece p s b x hexcursion
  · exact noGuideEdge_nativeReturnPiece p s b x hreturn


/-- The fork uses the guide exit label, never an indexed interior edge. -/
theorem forkTile_noGuideEdge (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (forkTile p s b) :=
  noGuideEdge_forkTile p s b

#check nativeStationPiece_noGuideEdge
#check forkTile_noGuideEdge
#print axioms nativeStationPiece_noGuideEdge
#print axioms forkTile_noGuideEdge

end Tile.Section4.U4.FanStructuralGuideEdgeExclusion

/-! Singleton receivers in the native reader component. These local facts
are inputs to the joint station proof, not full-stock exclusions. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReaderReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralReader

theorem reader_launch_fibre (p : Parity) (s : State) (b : Bool) :
    (readerFamily p s b).fibre zm (some (.north (.lo p s 3))) =
      {readerTile p s b .lu} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨role, htile⟩ := Family.mem_stock.mp ht
    change readerTile p s b role = t at htile
    rw [← htile] at hface ⊢
    cases role <;> cases b <;> simp [readerTile, zm, xp, xm, ym, yp, zp] at hface ⊢
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Family.gen_mem_stock (readerFamily p s b) .lu,
      by simp [readerTile, zm, xp]⟩

theorem reader_ln_fibre (p : Parity) (s : State) (b : Bool) :
    (readerFamily p s b).fibre xm (some (.north (.ln p s 0))) =
      {readerTile p s b .ln} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨role, htile⟩ := Family.mem_stock.mp ht
    change readerTile p s b role = t at htile
    rw [← htile] at hface ⊢
    cases role <;> cases b <;> simp [readerTile, zm, xp, xm, ym, yp, zp] at hface ⊢
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Family.gen_mem_stock (readerFamily p s b) .ln,
      by simp [readerTile, xm, xp]⟩

#print axioms reader_launch_fibre
#print axioms reader_ln_fibre

end Tile.Section4.U4.FanStructuralReaderReceivers

/-! Private guide edges decode the next semantic role. The argument uses
source edge numbering and opposite faces, not a finite stock certificate.
This family-local law is an input to the station's joint receiver proof. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide

def portCode : GuidePort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .fork => 63

theorem portCode_incoming (i : Fin 63) : portCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming,portCode,hi]
  · simp [incoming,portCode,hi]
    omega

theorem portCode_outgoing (i : Fin 63) : portCode (outgoing i) = i.val + 1 := by
  by_cases hi : i.val + 1 < 63
  · simp [outgoing,portCode,hi]
  · simp [outgoing,portCode,hi]
    omega

/-- Every nonblank guide face retains its parity and semantic next state.
This is the decoder needed when stations contribute duplicate guide roles
to their joint stock. -/
theorem guide_receiver_label (q p : Parity) (u s : State)
    (j : Fin 63) (e : Direction 3) (g : GuidePort)
    (hf : guideTile q u j e = some (.guide p s g)) : q = p ∧ u = s := by
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩

/-- An edge receiver's incoming index is the producer index plus one. A
tile carrying the same label on its outgoing face cannot receive itself
across the opposite face. -/
theorem guide_receiver_index (p : Parity) (s : State)
    (i j : Fin 63) (hi : i.val + 1 < 63)
    (hf : guideTile p s j (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide p s (outgoing i))) : j.val = i.val + 1 := by
  let d := toward (thisPoint i) (nextPoint i)
  change guideTile p s j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (thisPoint j) (prevPoint j)
  · rw [hin,guide_incoming_face] at hf
    have h := (Label.guide.inj (Option.some.inj hf)).2.2
    have hc := congrArg portCode h
    simpa only [portCode_incoming,portCode_outgoing] using hc
  · by_cases hout : d.opposite = toward (thisPoint j) (nextPoint j)
    · rw [hout,guide_outgoing_face] at hf
      have h := (Label.guide.inj (Option.some.inj hf)).2.2
      have hc := congrArg portCode h
      have hj : j = i := by
        apply Fin.ext
        simp only [portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · simp [guideTile,hin,hout] at hf

theorem guide_edge_fibre (p : Parity) (s : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (guideFamily p s).fibre (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide p s (outgoing i))) = {guideTile p s ⟨i.val + 1,hi⟩} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨j,hj⟩ := Family.mem_stock.mp ht
    change guideTile p s j = t at hj
    rw [← hj] at hf ⊢
    have hv := guide_receiver_index p s i j hi hf
    have he : j = ⟨i.val + 1,hi⟩ := Fin.ext hv
    subst j
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨Family.gen_mem_stock (guideFamily p s) ⟨i.val + 1,hi⟩,?_⟩
    rw [guide_successor_face p s i hi,guide_outgoing_face]

#print axioms guide_edge_fibre
#print axioms guide_receiver_label

end Tile.Section4.U4.FanStructuralGuideReceivers

/-!
No native FAN station tile shows a BF0 launch label.  The proof follows the
actual reader, store, excursion, return, guide and fork source components;
duplicate physical tiles across transitions remain allowed.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralLaunchStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralLaunchFibre
open Tile.Section4.U4.FanStructuralLaunchPrimitive
open Tile.Section4.U4.FanStructuralLaunchStoreReturn

theorem noLaunch_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (forkTile p s b) := by
  intro e q
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoLaunch x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noLaunch_readerPiece p s b x hreader
  · exact noLaunch_nativeStorePiece p s b x hstore
  · exact noLaunch_excursionPiece p s b x hexcursion
  · exact noLaunch_nativeReturnPiece p s b x hreturn

theorem noLaunch_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoLaunch x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noLaunch_nativeStationPiece p s b x hnative
  · exact noLaunch_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noLaunch_forkTile p s b

theorem stationFamily_noLaunch (q : Parity)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  obtain ⟨i, hi⟩ := Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noLaunch_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno zm q

end Tile.Section4.U4.FanStructuralLaunchStation

/-!
Source FAN release-route roles use reset, route, west, gate, and BF launch
ports. Indexed guide edges belong only to the separate guide segment. This
component exclusion is consumed by the joint guide receiver classification.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralRouteGuideExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralGuideEdgeExclusion

/-- Every semantic release-route role excludes the guide's indexed interior
edge on every physical face. Serial roles inherit this from their three
source label constructors; the connector roles have only explicit ports. -/
theorem roleTile_noGuideEdge (p : Parity) (r : Role) :
    NoGuideEdge (roleTile p r) := by
  intro e q st k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.guide q st (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.guide q st (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.guide q st (.edge k))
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
              none i (.guide q st (.edge k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.guide q st (.edge k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

#check roleTile_noGuideEdge
#print axioms roleTile_noGuideEdge

end Tile.Section4.U4.FanStructuralRouteGuideExclusion

/-!
The semantic-role FAN inventory uses the native station family, the fixed
release-route roles, and the two shared BF0 launchers.  This family has not
yet been identified with the entire external stock in the kernel; the
source comparison and arbitrary-length route coverage are separate gates.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralCanonicalInventory

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralInventory
open Tile.Section4.U4.FanStructuralLaunchStation

/-- The physical stock generated by native stations, local release-route
roles, and the two shared BF0 launchers. Repeated source types are merged by
the family image, rather than distinguished by placement coordinates. -/
def canonicalFanFamily : Family Label :=
  (stationFamily.union routeRoleFamily).union bfLauncherFamily

theorem stationPiece_mem (p : Parity) (s : State) (b : Bool)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ stationPiece p s b) : a.2 ∈ canonicalFanFamily.stock := by
  have hs : a.2 ∈ stationFamily.stock :=
    (mem_stationFamily_stock_iff a.2).2 ⟨p,s,b,a.1, by simpa using ha⟩
  simp only [canonicalFanFamily, Family.stock_union, Finset.mem_union]
  exact Or.inl (Or.inl hs)

theorem routePiece_mem (p : Parity) (length : Nat)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ FanStructuralRoute.routePiece p length) :
    a.2 ∈ canonicalFanFamily.stock := by
  have hr := FanStructuralRouteCoverage.routePiece_mem p length a ha
  simp only [canonicalFanFamily, Family.stock_union, Finset.mem_union]
  exact Or.inl (Or.inr hr)

/-- A BF launch glue has exactly its matching launcher as a receiver on
`zm` in the entire FAN stock. Station roles never expose this glue; release
gates expose it only on `zp`. The two launchers supply the remaining fibre. -/
theorem canonicalFanFamily_bfLaunch_zm (q : Parity) :
    canonicalFanFamily.fibre zm (some (.bfLaunch q)) =
      {bfLauncherTile q} := by
  simp only [canonicalFanFamily, Family.fibre_union]
  have hs : stationFamily.fibre zm (some (.bfLaunch q)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨htstock, htface⟩ := Family.mem_fibre.mp ht
    exact stationFamily_noLaunch q t htstock htface
  have hr : routeRoleFamily.fibre zm (some (.bfLaunch q)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨htstock, htface⟩ := Family.mem_fibre.mp ht
    exact routeRoleFamily_noLaunch_zm q t htstock htface
  rw [hs, hr, bfLauncher_fibre_zm]
  simp

/-- Each release gate selects the opposite-parity BF0 launcher uniquely in
the complete stock. This is the receiver fact needed at the FAN/OUT seam. -/
theorem canonicalFanFamily_gate_receiver (p : Parity) (k : Bay) :
    canonicalFanFamily.fibre zm (gateTile p k zp) =
      {bfLauncherTile (!p)} := by
  rw [gate_launcher_bond]
  exact canonicalFanFamily_bfLaunch_zm (!p)

#print axioms canonicalFanFamily_bfLaunch_zm
#print axioms canonicalFanFamily_gate_receiver
#print axioms stationPiece_mem
#print axioms routePiece_mem

end Tile.Section4.U4.FanStructuralCanonicalInventory

/-! The west receiver law in the joint native FAN stock. Native stations
have no west ports; other release roles cannot receive a west entrance or
edge on xp. The actual west source rule supplies the remaining singleton. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.ATAM
open Tile.Section4.U4 Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralWestReceivers
open Tile.Section4.U4.FanStructuralWestExclusion
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralCanonicalInventory

theorem incoming_ne_arrive (i : Fin 30) : westIncoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (westIncoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west (q p : Parity) (i : Fin 30) (r : Role)
    (hface : roleTile q r xp = some (.west p (westIncoming i))) :
    ∃ j : Fin 30, r = .west j := by
  cases r with
  | west j => exact ⟨j,rfl⟩
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p (westIncoming i))
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork =>
    have hbad := incoming_ne_arrive i
    simp [roleTile, middleForkTile, xp, xm, zm, zp] at hface
    exact False.elim (hbad hface.2.symm)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p (westIncoming i)) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

/-- The final west edge enters the actual middle fork; no other route role
receives its arrival port on the east face. -/
theorem role_receiver_arrive (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.west p .arrive)) :
    r = .middleFork := by
  cases r with
  | west j =>
    have hb := incoming_ne_arrive j
    have hh : westIncoming j = .arrive := by
      have hh' : Label.west q (westIncoming j) = .west p .arrive := by
        simpa [roleTile,westTile] using hface
      exact (Label.west.inj hh').2
    exact False.elim (hb hh)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p .arrive)
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork => rfl
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p .arrive) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

theorem routeRoleFamily_west_fibre (p : Parity) (i : Fin 30) :
    routeRoleFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨j,rfl⟩ := role_receiver_west q p i r hface
    have hm : westTile q j ∈ westFamily.fibre xp (some (.west p (westIncoming i))) :=
      Family.mem_fibre.mpr ⟨Family.gen_mem_stock westFamily (q,j),hface⟩
    rw [west_fibre_xp] at hm
    exact hm
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Family.gen_mem_stock routeRoleFamily (p,.west i), by simp [westTile]⟩

/-- Native station and BF launcher faces do not receive west ports. -/
theorem canonical_west_port_fibre (p : Parity) (w : WestPort) :
    canonicalFanFamily.fibre xp (some (.west p w)) = routeRoleFamily.fibre xp (some (.west p w)) := by
  have hs : FanStructuralStation.stationFamily.fibre xp
      (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    rintro ht
    obtain ⟨ht,hface⟩ := Family.mem_fibre.mp ht
    exact stationFamily_noWest xp p w t ht hface
  have hb : bfLauncherFamily.fibre xp (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨ht,hface⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,rfl⟩ := Family.mem_stock.mp ht
    simp [bfLauncherFamily, bfLauncherTile, xp, zm] at hface
  simp only [canonicalFanFamily, Family.fibre_union]
  rw [hs,hb]
  simp


theorem canonical_west_fibre (p : Parity) (i : Fin 30) :
    canonicalFanFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  rw [canonical_west_port_fibre,routeRoleFamily_west_fibre]

/-- The final west tile hands off to the source middle fork in the joint
stock. The fork's later two-way release is handled separately. -/
theorem canonical_arrive_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.west p .arrive)) = {middleForkTile p} := by
  rw [canonical_west_port_fibre]
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    have hrole := role_receiver_arrive q p r hface
    subst r
    have hpar : q = p := by
      simpa [roleTile,middleForkTile] using hface
    subst q
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨Family.gen_mem_stock routeRoleFamily (p,.middleFork),
      by simp [roleTile,middleForkTile]⟩

/-- Receiver law used by the pass frontier, in a system programmed with the
same joint-local generator. Full-U4 transport is a separate fibre equality. -/
theorem mem_west_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p i) xm ↔ t = westTile p ⟨i.val + 1,hi⟩ := by
  let j : Fin 30 := ⟨i.val + 1,hi⟩
  have hu : westTile p i xm = some (.west p (westIncoming j)) := by
    rw [west_edge p i hi]
    simp [westTile,j]
  have hf := canonical_west_fibre p j
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p (westIncoming j)))) ↔ t = westTile p j
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p (westIncoming j)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p (westIncoming j),hface,rfl,hpos _⟩

/-- The final west phase enters the actual middle-fork role. -/
theorem mem_arrive_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p 29) xm ↔ t = middleForkTile p := by
  have hu : westTile p 29 xm = some (.west p .arrive) := by
    simp [westTile,westOutgoing,xm,xp]
  have hf := canonical_arrive_fibre p
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .arrive))) ↔ t = middleForkTile p
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .arrive) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .arrive,hface,rfl,hpos _⟩

/-- A west phase advertises its source role at the translated corridor cell. -/
def westFrontier (p : Parity) (x : Int) (i : Fin 30) :
    Finset (Position 3 × PhysicalTile 3 Label) :=
  {(pos (x - 2 - (i.val : Int)) 8 5, roleTile p (.west i))}

/-- The source west corridor has distinct cells, independently of its
station's horizontal translation. -/
theorem west_position_injective (x : Int) :
    Function.Injective (fun i : Fin 30 => pos (x - 2 - (i.val : Int)) 8 5) := by
  intro i j h
  have hx := congrFun h 0
  simp only [pos, Matrix.cons_val_zero] at hx
  apply Fin.ext
  omega

/-- Consecutive source roles occupy adjacent cells in the west direction. -/
theorem west_position_next (x : Int) (i : Fin 30) (hi : i.val + 1 < 30) :
    nbr (pos (x - 2 - (i.val : Int)) 8 5) xm =
      pos (x - 2 - ((i.val + 1 : Nat) : Int)) 8 5 := by
  funext a
  fin_cases a <;>
    simp [nbr,Position.translate,Direction.step,AxisSign.coefficient,xm,pos] <;>
    omega

/-- No west-route position is repeated. This is the geometric freshness
fact consumed by the route cut, rather than a finite-coordinate scan. -/
theorem westRoutePiece_positions_nodup (p : Parity) (x : Int) :
    ((westRoutePiece p x).map Prod.fst).Nodup := by
  simpa only [westRoutePiece,List.map_map,Function.comp_def] using
    List.Nodup.map (west_position_injective x)
      (by
        change (List.ofFn (fun i : Fin 30 => i)).Nodup
        rw [List.nodup_ofFn]
        exact Function.injective_id)

/-- Horizontal extent follows from the source's thirty-role index. -/
theorem west_position_bounds (x : Int) (i : Fin 30) :
    x - 31 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 2 := by
  have hi := i.isLt
  omega

theorem westFrontier_stock (p : Parity) (x : Int) (i : Fin 30)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ westFrontier p x i) :
    a.2 ∈ canonicalFanFamily.stock := by
  have ha' : a = (pos (x - 2 - (i.val : Int)) 8 5,roleTile p (.west i)) :=
    Finset.mem_singleton.mp ha
  subst a
  simp only [canonicalFanFamily, Family.stock_union, Finset.mem_union]
  exact Or.inl (Or.inr (Family.gen_mem_stock routeRoleFamily (p,.west i)))

/-- An interior west step needs only a vacant successor and its occupied
predecessor. Its receiver is derived from the joint semantic stock, and the
remaining four faces are blank. This supplies the local route obligation
without a generated port-index certificate. -/
theorem west_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q xm ∉ occupied) (hprev : nbr q xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,westTile p i),xm,(nbr q xm,westTile p ⟨i.val + 1,hi⟩)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_west_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro e he
    by_cases hp : e = xp
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [westTile,hp,he])

#print axioms mem_arrive_receivers_iff
#print axioms canonical_arrive_fibre
#print axioms canonical_west_fibre
#print axioms mem_west_receivers_iff
#print axioms westFrontier_stock
#print axioms west_localStep
#print axioms west_position_injective
#print axioms west_position_next
#print axioms westRoutePiece_positions_nodup
#print axioms west_position_bounds

end Tile.Section4.U4.FanStructuralWestJoint

/-! A private guide edge has one physical receiver in the native station
stock. Duplicate guide occurrences from different source transitions are
identified by their parity, next state, and semantic edge index. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralGuideJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralGuideReceivers
open Tile.Section4.U4.FanStructuralGuideEdgeExclusion
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralRouteGuideExclusion
open Tile.ATAM

/-- A station receiver of an interior guide edge must be the next guide
role; its reader/store/return and fork components carry no private edge. -/
theorem station_guide_receiver (p : Parity) (s : State) (i : Fin 63)
    (hi : i.val + 1 < 63) (t : PhysicalTile 3 Label)
    (ht : t ∈ stationFamily.stock)
    (hf : t (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide p s (outgoing i))) :
    t = guideTile p s ⟨i.val + 1,hi⟩ := by
  let e := (toward (thisPoint i) (nextPoint i)).opposite
  have hf' : t e = some (.guide p s (.edge ⟨i.val,by omega⟩)) := by
    simpa [e,outgoing,hi] using hf
  obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim
        (nativeStationPiece_noGuideEdge q u b (x,t) hnative e p s _ hf')
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have htile : guideTile q (nextState u b) j = t := congrArg Prod.snd hj
      rw [← htile] at hf ⊢
      obtain ⟨hq,hs⟩ := guide_receiver_label q p (nextState u b) s j _ _ hf
      subst q
      rw [hs] at hf ⊢
      have hv := guide_receiver_index p s i j hi hf
      have he : j = ⟨i.val + 1,hi⟩ := Fin.ext hv
      subst j
      rfl
  · have htile : t = forkTile q u b := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [htile] at hf'
    exact False.elim (forkTile_noGuideEdge q u b e p s _ hf')

/-- The next-state witness comes from the actual source transition. It
prevents adding guides for controls which no station can produce. -/
theorem station_guide_fibre (p : Parity) (s : State)
    (hstate : ∃ u b, nextState u b = s) (i : Fin 63) (hi : i.val + 1 < 63) :
    stationFamily.fibre (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide p s (outgoing i))) = {guideTile p s ⟨i.val + 1,hi⟩} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_guide_receiver p s i hi t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨u,b,hs⟩ := hstate
    have hmem : guideTile p s ⟨i.val + 1,hi⟩ ∈ stationFamily.stock := by
      apply (mem_stationFamily_stock_iff _).mpr
      let j : Fin 63 := ⟨i.val + 1,hi⟩
      let a := thisPoint j
      refine ⟨p,u,b,pos a.1 a.2.1 a.2.2,?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      rw [← hs]
      exact List.mem_map.mpr ⟨j,by simp,rfl⟩
    refine ⟨hmem,?_⟩
    rw [guide_successor_face p s i hi,guide_outgoing_face]

/-- Release roles and shared BF launchers cannot receive a private guide
edge, so the station singleton is the joint native FAN singleton. -/
theorem canonical_guide_fibre (p : Parity) (s : State)
    (hstate : ∃ u b, nextState u b = s) (i : Fin 63) (hi : i.val + 1 < 63) :
    canonicalFanFamily.fibre (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide p s (outgoing i))) = {guideTile p s ⟨i.val + 1,hi⟩} := by
  let e := (toward (thisPoint i) (nextPoint i)).opposite
  have hr : routeRoleFamily.fibre e (some (.guide p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    have hf' : roleTile q r e = some (.guide p s (.edge ⟨i.val,by omega⟩)) := by
      simpa [outgoing,hi] using hf
    exact roleTile_noGuideEdge q r e p s _ hf'
  have hb : bfLauncherFamily.fibre e (some (.guide p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Family.fibre_union]
  change (stationFamily.fibre e (some (.guide p s (outgoing i))) ∪
    routeRoleFamily.fibre e (some (.guide p s (outgoing i)))) ∪
    bfLauncherFamily.fibre e (some (.guide p s (outgoing i))) = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_guide_fibre p s hstate i hi

/-- The per-phase guide receiver law uses the joint stock generated by the
same station and release grammar. Full-U4 and spelling transport remain
separate boundaries. -/
theorem mem_guide_receivers_iff (S : Tile.ATAM.System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (guideTile p s i)
      (toward (thisPoint i) (nextPoint i)) ↔ t = guideTile p s ⟨i.val + 1,hi⟩ := by
  have hf := canonical_guide_fibre p s hstate i hi
  rw [Tile.ATAM.mem_incomingTiles,guide_outgoing_face]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (toward (thisPoint i) (nextPoint i)).opposite =
        some (.guide p s (outgoing i)) := by
      rw [hg,Option.some.inj he]
    have hm := Family.mem_fibre.mpr
      ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre
        (toward (thisPoint i) (nextPoint i)).opposite
        (some (.guide p s (outgoing i))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p s (outgoing i),hface,rfl,hpos _⟩

/-- An interior guide phase has one outgoing receiver; its incoming face
meets the placed predecessor, and all remaining faces are blank. Actual
source positions are handled by the route geometry. -/
theorem guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (thisPoint i) (nextPoint i)) ∉ occupied)
    (hprev : nbr q (toward (thisPoint i) (prevPoint i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,guideTile p s i),toward (thisPoint i) (nextPoint i),
        (nbr q (toward (thisPoint i) (nextPoint i)),guideTile p s ⟨i.val + 1,hi⟩)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_guide_receivers_iff S hstock hpos p s hstate i hi t).trans
      Finset.mem_singleton.symm
  · intro e he
    by_cases hp : e = toward (thisPoint i) (prevPoint i)
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [guideTile,hp,he])

#print axioms station_guide_receiver
#print axioms station_guide_fibre
#print axioms canonical_guide_fibre
#print axioms mem_guide_receivers_iff
#print axioms guide_localStep

end Tile.Section4.U4.FanStructuralGuideJoint
