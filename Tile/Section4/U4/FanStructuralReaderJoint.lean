/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReaderExclusion

@[expose] public section


/-! Joint canonical FAN receiver fibres for every internal reader edge.
The proof decodes a source role and excludes other native constructors; it
never evaluates the complete station inventory. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralReaderJoint
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralReaderRoute Tile.Section4.U4.FanStructuralReaderExclusion
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory

/-- A reader port in a station decodes its unique receiving reader tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Edge)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (out b k).opposite = some (.north (port p s b k))) :
    t = readerTile p s b (target k) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · obtain ⟨r,_,he⟩ := List.mem_map.mp hreader
            have ht := congrArg Prod.snd he
            change readerTile q u c r = t at ht
            rw [← ht] at hf ⊢
            exact receiver_unique p q s u b c k r hf
          · exact False.elim (noReader_nativeStorePiece q u c (x,t) hstore _ p s b k hf)
        · exact False.elim (excursion_noReader q u c (x,t) he _ p s b k hf)
      · exact False.elim (noReader_nativeReturnPiece q u c (x,t) hr _ p s b k hf)
    · exact False.elim (guide_noReader q (nextState u c) (x,t) hg _ p s b k hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noReader_forkTile q u c _ p s b k hf)

/-- All reader roles occur in their source station. -/
theorem reader_mem_station (p : Parity) (s : State) (b : Bool)
    (r : Tile.Section4.U4.FanStructuralReader.Role) :
    readerTile p s b r ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,readerPos b r,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨r,?_,rfl⟩
  cases r <;> simp

/-- The global station stock has exactly the selected reader receiver. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (k : Edge) :
    stationFamily.fibre (out b k).opposite (some (.north (port p s b k))) =
      {readerTile p s b (target k)} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b k t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨reader_mem_station p s b (target k),target_face p s b k⟩

/-- Shared launchers and release routes cannot receive reader-internal ports. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Edge) :
    canonicalFanFamily.fibre (out b k).opposite (some (.north (port p s b k))) =
      {readerTile p s b (target k)} := by
  let e := (out b k).opposite
  let g : Option Label := some (.north (port p s b k))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noReader q r e p s b k hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b k)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b k

/-- Incoming direction at the source role; this face meets placed material. -/
def back (b : Bool) : Edge → Direction 3
  | .ln0 => zm | .ln1 | .bi | .branch => xm | .cp => zp
  | .q => if b then ym else yp | .d => xp

/-- Every extra reader face is blank except its predecessor and the
unselected branch of the decision role. -/
theorem other_blank (p : Parity) (s : State) (b : Bool) (k : Edge)
    (e : Direction 3) (ho : e ≠ out b k) (hb : e ≠ back b k)
    (ha : k = .branch → e ≠ (if b then ym else yp)) :
    readerTile p s b (source k) e = none := by
  cases k <;> cases b <;>
    simp_all [readerTile, source, out, back]

/-- One reader step in the joint canonical stock.  Its incoming face and
only possible extra branch are blocked by explicit occupied neighbours. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Edge)
    (occupied : Finset (Position 3))
    (hfresh : readerPos b (target k) ∉ occupied)
    (hback : nbr (readerPos b (source k)) (back b k) ∈ occupied)
    (hguard : k = .branch →
      nbr (readerPos b (source k)) (if b then ym else yp) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b (source k),readerTile p s b (source k)), out b k,
        (readerPos b (target k),readerTile p s b (target k))⟩ := by
  refine ⟨adjacent b k,hfresh,?_,?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile p s b (source k)) (out b k) = {readerTile p s b (target k)}
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    rw [mem_incomingTiles,source_face]
    constructor
    · rintro ⟨ht,hbond⟩
      obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
      have hface : t (out b k).opposite = some (.north (port p s b k)) := by
        rw [hg,Option.some.inj he]
      have hm := Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
      rw [canonical_fibre] at hm
      exact hm
    · intro ht
      have hm : t ∈ canonicalFanFamily.fibre (out b k).opposite
          (some (.north (port p s b k))) := by
        rw [canonical_fibre]
        exact ht
      obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
      refine ⟨by simpa only [hstock] using hs,?_⟩
      exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
        ⟨.north (port p s b k),hface,rfl,hpos _⟩
  · intro e he
    by_cases hb : e = back b k
    · subst e
      exact Or.inl hback
    · by_cases ha : k = .branch ∧ e = (if b then ym else yp)
      · exact Or.inl (ha.2.symm ▸ hguard ha.1)
      · right
        rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
        exact incomingTiles_of_blank (other_blank p s b k e he hb (by
          intro hk heq
          exact ha ⟨hk,heq⟩))

/-- Initial local blockers for the reader: LU predecessor and the
unselected read guard. -/
def readerInitial (b : Bool) : Finset (Position 3) :=
  {pos (-1) 1 0, if b then pos 2 0 0 else pos 2 2 0}

/-- The eight-reader prefix is a route in the joint FAN stock. The store
handoff is intentionally a separate edge, absent from this prefix theorem. -/
theorem readerPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b) (readerPiece p s b) := by
  simp only [readerPiece,List.map_cons,List.map_nil,RouteOK]
  refine ⟨⟨out b .ln0, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln0
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .ln1, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln1
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .bi, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .bi
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .cp, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .cp
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .branch, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .branch
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .q, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .q
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .d, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .d
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  trivial

#print axioms station_receiver
#print axioms station_fibre
#print axioms canonical_fibre
#print axioms localStep
#print axioms readerPiece_route
end Tile.Section4.U4.FanStructuralReaderJoint
