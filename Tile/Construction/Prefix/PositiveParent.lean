/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.GuideFork
public import Tile.Gadgets.CertifiedRouteFromRouteOK
public import Tile.ATAM.SingletonRoot
public import Tile.Checker.FiniteSingletonRouteNodup

@[expose] public section


/-! Positive parents for the source odd-station constructor order. The existing
reader/store/return/guide composition proves a stronger property than arbitrary
earlier-parent support: consecutive occurrences have matching nonblank faces.
The auxiliary singleton system is used only to extract this static fact; no
production in that auxiliary system is used for the installed R5 result. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.PositiveParent
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Gadgets.Competition Tile.Gadgets.CertifiedRouteFromRouteOK
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Station

/-- The preceding source occurrence is adjacent and shares a nonblank label
with its child. The direction points from child to parent. -/
def Parent (parent child : PhysicalMove 3 Label) : Prop :=
  ∃ e : Direction 3, Position.translate e.step child.1 = parent.1 ∧
    ∃ l : Label, child.2 e = some l ∧ parent.2 e.opposite = some l

private def rootTile : PhysicalTile 3 Label := readerTile true .head false .lu
private theorem root_mem : rootTile ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece, rootTile]

/-- Unit-strength source family used to project the already structural edge
certificates. Its seed has no role in the extracted parent relation. -/
private noncomputable def sourceSystem : System 3 Label where
  glue := ⟨fun _ => 1⟩
  tileSet := Tile.Construction.Prefix.OddFamily.stationFamily.stock
  seed := System.SingletonRoot.raw 0 rootTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ root_mem
    · rw [System.SingletonRoot.raw_of_ne rootTile hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- Every edge of an odd source station is supported by its preceding source
occurrence, uniformly in state and bit. This is extracted from component
constructors, including the double-store, marker and BACKWRITE branches. -/
theorem station_parent_chain (s : State) (b : Bool) :
    List.IsChain Parent (stationPiece true s b) := by
  have hr := Tile.Construction.Prefix.GuideFork.stationPiece_routeOK sourceSystem rfl s b true
    (fun _ => Nat.one_pos)
  have hc := routeOK_positiveChain sourceSystem (canonicalIndex sourceSystem.tileSet)
    (canonicalIndex_checkB _) _ _ hr
  have hc' := (List.isChain_map _).mp hc
  apply hc'.imp
  intro a c h
  obtain ⟨e, hp, hb⟩ := h
  obtain ⟨l, hl, hr, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  exact ⟨e, hp, l, hl, hr⟩

/-- Source station positions are distinct for every odd state and read bit.
This is extracted from the same constructor-level freshness checks as the
parent chain, without any occurrence enumeration. -/
theorem station_positions_nodup (s : State) (b : Bool) :
    ((stationPiece true s b).map Prod.fst).Nodup := by
  exact routeOK_positions_nodup sourceSystem (canonicalIndex sourceSystem.tileSet)
    _ _ (Tile.Construction.Prefix.GuideFork.stationPiece_routeOK sourceSystem rfl s b true
      (fun _ => Nat.one_pos))

/-- Label spelling preserves a positive parent edge in any positive-strength
String system. Injectivity is unnecessary: equal source labels stay equal. -/
theorem parent_installed {T : System 3 String}
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (f : Position 3 → Position 3)
    (hf : ∀ (p : Position 3) (e : Direction 3),
      f (Position.translate e.step p) = Position.translate e.step (f p))
    {a c : PhysicalMove 3 Label} (h : Parent a c) :
    PositiveBond T
      ⟨f a.1, Tile.Construction.Prefix.Spelling.physicalSpell a.2⟩
      ⟨f c.1, Tile.Construction.Prefix.Spelling.physicalSpell c.2⟩ := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨e, ?_, ?_⟩
  · change Position.translate e.step (f c.1) = f a.1
    rw [← hf, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    exact ⟨Tile.Construction.Prefix.Spelling.labelSpell l,
      by simp [Tile.Construction.Prefix.Spelling.physicalSpell, hl],
      by simp [Tile.Construction.Prefix.Spelling.physicalSpell, hr], hstrength _⟩

/-- The complete odd station retains its parent chain after any translation
and label spelling into a positive-strength installed String system. -/
theorem installed_station_chain {T : System 3 String}
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (f : Position 3 → Position 3)
    (hf : ∀ (p : Position 3) (e : Direction 3),
      f (Position.translate e.step p) = Position.translate e.step (f p))
    (s : State) (b : Bool) :
    List.IsChain (PositiveBond T) ((stationPiece true s b).map
      (fun m => (⟨f m.1, Tile.Construction.Prefix.Spelling.physicalSpell m.2⟩ : T.Placement))) := by
  apply (List.isChain_map _).mpr
  exact (station_parent_chain s b).imp (fun _ _ h => parent_installed hstrength f hf h)

#print axioms station_parent_chain
#print axioms station_positions_nodup
#print axioms parent_installed
#print axioms installed_station_chain
end Tile.Construction.Prefix.PositiveParent
