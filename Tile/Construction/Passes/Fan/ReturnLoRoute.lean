/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnLo
public import Tile.Construction.Passes.Fan.ReturnLoExclusion

@[expose] public section


/-! Canonical native Lo receivers and the horizontal suffix route. The
receiver identity retains intentional physical aliases at equal nextState. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnLoRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.ReturnLo Tile.Construction.Passes.Fan.ReturnLoExclusion
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The shifted return path and its inserted bridge have no Lo input on xm. -/
theorem path_no_lo (p : Parity) (s : State) (b : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath p s b)
    (q : Parity) (u : State) (k : Nat) : x.2 xm ≠ some (.north (.lo q u k)) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (output s b).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact changed_no_lo_xm p s b j q u k
    · simp [returnBridge,tile2,xm,ym,yp]
  · simp [hc] at hj
    subst x
    exact changed_no_lo_xm p s b j q u k

/-- Native Lo source occurrences are classified by their normalized next-state tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool) (k : Nat)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ ((if q then oddLoTail q u c else evenLoTail q u c).map fun (a,t) =>
      (a,changedLoTile q u c a t)))
    (hf : x.2 xm = some (.north (.lo p (nextState s b) k))) :
    x.2 = loTile p (nextState s b) k := by
  rw [nativeLo_decomposition] at hx
  obtain ⟨j,_,he⟩ := List.mem_map.mp hx
  rw [← he] at hf ⊢
  obtain ⟨hq,hs,hj⟩ := lo_receiver p q (nextState s b) (nextState u c) k j hf
  subst q; subst j
  change loTile p (nextState u c) k = _
  rw [hs]

/-- Source station classification excludes all families except the native Lo tail. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.north (.lo p (nextState s b) k))) :
    t = loTile p (nextState s b) k := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hn | hfork
  · rcases List.mem_append.mp hn with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noLoXm_readerPiece q u c (x,t) hreader p (nextState s b) k hf)
          · exact False.elim (noLoXm_nativeStorePiece q u c (x,t) hstore p (nextState s b) k hf)
        · exact False.elim (noLoXm_excursionPiece q u c (x,t) he p (nextState s b) k hf)
      · rcases List.mem_append.mp hr with hp | hl
        · exact False.elim (path_no_lo q u c (x,t) hp p (nextState s b) k hf)
        · exact native_receiver p q s u b c k (x,t) hl hf
    · exact False.elim (guide_noLoXm q (nextState u c) (x,t) hg p (nextState s b) k hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noLoXm_forkTile q u c p (nextState s b) k hf)

/-- A valid suffix index is present in the source transition's actual native tail. -/
theorem lo_mem_station (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    loTile p (nextState s b) k ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(loMove p (nextState s b) k).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_right
  rw [nativeLo_decomposition]
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

/-- Exact canonical Lo receiving fibre for a source-reachable next state. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    canonicalFanFamily.fibre xm (some (.north (.lo p (nextState s b) k))) =
      {loTile p (nextState s b) k} := by
  have hs : stationFamily.fibre xm (some (.north (.lo p (nextState s b) k))) =
      {loTile p (nextState s b) k} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b k t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      exact ⟨lo_mem_station p s b k hk,by simp [loTile,tile2]⟩
  have hr : routeRoleFamily.fibre xm (some (.north (.lo p (nextState s b) k))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noLoXm q r p (nextState s b) k hf
  have hb : bfLauncherFamily.fibre xm (some (.north (.lo p (nextState s b) k))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zp,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- A horizontal internal Lo edge retains its canonical private receiver. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k+1 < count p)
    (occupied : Finset (Position 3)) (hfresh : (loMove p (nextState s b) (k+1)).1 ∉ occupied)
    (hback : nbr (loMove p (nextState s b) k).1 xm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨loMove p (nextState s b) k,xp,loMove p (nextState s b) (k+1)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    fin_cases a <;> simp [loMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,
                        pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xp (.north (.lo p (nextState s b) (k+1)))
    · simp [loMove,loTile,tile2,hk,xp,xm]
    · exact canonical_fibre p s b (k+1) hk
  · intro e he
    by_cases hb : e = xm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [loMove,loTile,tile2,hb,he]

/-- The normalized Lo suffix runs from its actual last-return predecessor.
The odd suffix is a single sentinel; the even suffix checks both internal edges. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos (if p then 6 else 4) 1 0}
      ((List.range (count p)).map (loMove p (nextState s b))) := by
  cases p
  · change RouteOK S (canonicalIndex S.tileSet) {pos 4 1 0}
      [loMove false (nextState s b) 0,loMove false (nextState s b) 1,loMove false (nextState s b) 2]
    refine ⟨⟨xp,localStep S hstock hpos false s b 0 (by decide) _ ?_ ?_⟩,
      ⟨⟨xp,localStep S hstock hpos false s b 1 (by decide) _ ?_ ?_⟩,trivial⟩⟩
    all_goals dsimp only [loMove]
    all_goals decide
  · trivial

#print axioms suffix_route
#print axioms canonical_fibre
#print axioms localStep
end Tile.Construction.Passes.Fan.ReturnLoRoute
