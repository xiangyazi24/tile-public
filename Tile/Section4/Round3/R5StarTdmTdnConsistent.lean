/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmStationParents
import Tile.Section4.Round3.R5StarArmParents
import Tile.Section4.Round3.R5StarLiftCopyConsistent
import Tile.Section4.Round3.R5TdnRouteJ
import Tile.Section4.Round3.R5StarColoredOneStep

/-! Distinct positions and internal consistency of each complete original
TDN or TDM pass. The two families share only their position projection;
the actual full station and route tiles remain source-specific.
the source analysis supplied the candidate, verified here against the installed shape,
routeBody and station-route separation interfaces.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmTdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Section4.U4
open R5StarOutgoingSource (SourcePiece WordVersion NativeFrame)
open R5OutBtermLiftJ (P P_injective)
open R5ChainLiftOutBox (sx)
open R5Lift1J (Pt Ent LL)
open R5StarDeliveryMoves (placed)

noncomputable section

private theorem sx_injective (d : Int) :
    Function.Injective (sx d) := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    simp only [sx] at hx
    omega
  · simpa only [sx] using congrArg (fun q : Pt => q.2) h

/-- The same full local station geometry is used in both families.
    Only position is projected; there is NO identification of tiles. -/
private theorem relabelled_shape_positions (p b : Bool) (g : LL → String) :
    (((R5TdnStructJ.stationN p b).map
      (R5Lift1J.relabelMove g)).map Prod.fst) =
      (R5TdnStructJ.entsN p b).map (fun en => P en.c) := by
  rw [← R5TdnStructJ.entsN_map]
  simp only [List.map_map, Function.comp_def, R5Lift1J.relabelMove]

/-- The exact column shift, arbitrary source spelling and unchanged
    renderer yield the common shape positions. -/
private theorem shifted_shape_positions (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (g : LL → String) (turn : Fin 4) :
    (((R5StarOutgoingSource.shiftMoves
      (R5StarOutgoingSource.columnOrigin w.bits.length c.val)
      ((R5TdnStructJ.stationN p (w.bits[c.val]'c.isLt)).map
        (R5Lift1J.relabelMove g))).map
      (fun m => (m.1,R5StarOutgoingSource.plainTile turn m.2))).map Prod.fst) =
    (R5TdnStructJ.entsN p (w.bits[c.val]'c.isLt)).map
      (fun en => P (sx (32 * (c.val : Int)) en.c)) := by
  simp only [R5StarOutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  have hp := congrArg (List.map
      (Position.translate (R5StarOutgoingSource.columnOrigin w.bits.length c.val)))
    (relabelled_shape_positions p (w.bits[c.val]'c.isLt) g)
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp]
  apply List.map_congr_left
  intro en hen
  rw [R5StarDispatchCube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

private def stationSites (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) : List (Position 3) :=
  (R5TdnStructJ.entsN p (w.bits[c.val]'c.isLt)).map
    (fun en => P (sx (32 * (c.val : Int)) en.c))

private def allStationSites (w : WordVersion) (p : Bool) :
    List (Position 3) :=
  (List.finRange w.bits.length).flatMap (stationSites w p)

/-- TDN's original source, including bridges and full source spelling. -/
theorem tdnStation_positions (w : WordVersion) (j : TdnStructuralCore.Pass)
    (p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdnStation w j p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,R5TdnStructJ.srcStation_eq,
    stationSites] using
    shifted_shape_positions w p c
      (R5TdnStructJ.spellN j p (w.bits[c.val]'c.isLt)) turn

/-- TDM's different real source tile at *exactly* the same shape sites. -/
theorem tdmStation_positions (w : WordVersion) (j : TdmStructuralCore.Pass)
    (mu p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdmStation w j mu p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,
    R5StarTdmStationParents.actual_tdmStation_eq,stationSites] using
    shifted_shape_positions w p c
      (R5StarTdmStationParents.tdmSpell j mu p (w.bits[c.val]'c.isLt)) turn

/-- Slab separation for any two of the four source shapes.
    The only possible x overlap for i<j is 31 against -1. -/
private theorem shape_columns_disjoint (p b b' : Bool)
    (a z : Ent) (ha : a ∈ R5TdnStructJ.entsN p b)
    (hz : z ∈ R5TdnStructJ.entsN p b')
    (i j : Nat) (hij : i < j) :
    sx (32 * (i : Int)) a.c ≠ sx (32 * (j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (R5TdnStructJ.allShapesN p b).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (R5TdnStructJ.allShapesN p b').slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1 = 31 := by omega
  have hleft : z.c.1 = -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 :=
        congrArg (fun q : Pt => q.2.1) haend
      simp only [R5Lift1J.parentC]
      omega
    · have heq : a.c.2.2 = 0 :=
        congrArg (fun q : Pt => q.2.2) haend
      simp only [R5Lift1J.parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega

private theorem stationSites_nodup (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) :
    (stationSites w p c).Nodup := by
  unfold stationSites
  have h := ((R5TdnStructJ.allShapesN p (w.bits[c.val]'c.isLt)).cells).map
    (sx_injective (32 * (c.val : Int)))
  simpa only [List.map_map,Function.comp_def] using h.map P_injective

private theorem stationSites_disjoint (w : WordVersion) (p : Bool)
    (c d : Fin w.bits.length) (hcd : c ≠ d) :
    List.Disjoint (stationSites w p c) (stationSites w p d) := by
  intro q hqc hqd
  unfold stationSites at hqc hqd
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,he'⟩ := List.mem_map.mp hqd
  have hh := P_injective (he.trans he'.symm)
  rcases lt_or_gt_of_ne
    (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact shape_columns_disjoint p _ _ a z ha hz c.val d.val hlt hh
  · exact shape_columns_disjoint p _ _ z a hz ha d.val c.val hgt hh.symm

/-- Any word's entire station row, arbitrary bits, has no repeated site. -/
private theorem allStationSites_nodup (w : WordVersion) (p : Bool) :
    (allStationSites w p).Nodup := by
  unfold allStationSites
  rw [List.nodup_flatMap]
  refine ⟨fun c hc => stationSites_nodup w p c,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => stationSites_disjoint w p c d hcd)

/-- Every route *body* position belongs to the original routeM's full
    cellsR set; the nonemitted LU is the only deleted source move. -/
private theorem routeBody_cells (n : Nat)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L')
    {q : Position 3}
    (hq : q ∈ ((R5TdnRouteJ.routeBody M n).map Prod.fst)) :
    q ∈ (R5TdnRouteJ.cellsR n).map P := by
  have hf := R5TdnRouteJ.routeM_fst M n
  rw [R5TdnRouteJ.routeM_split,List.map_append] at hf
  rw [←hf]
  exact List.mem_append_left _ hq

private theorem routeBody_nodup (n : Nat) (hn : 1 ≤ n)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L') :
    ((R5TdnRouteJ.routeBody M n).map Prod.fst).Nodup := by
  have hfull : ((R5TdnRouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [R5TdnRouteJ.routeM_fst]
    exact (R5TdnRouteJ.cellsR_nodup n hn).map P_injective
  rw [R5TdnRouteJ.routeM_split,List.map_append] at hfull
  exact (List.nodup_append.mp hfull).1

private theorem site_route_disjoint (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L')
    {q : Position 3}
    (hs : q ∈ stationSites w p c)
    (hr : q ∈ ((R5TdnRouteJ.routeBody M w.bits.length).map Prod.fst)) :
    False := by
  unfold stationSites at hs
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,her⟩ := List.mem_map.mp (routeBody_cells _ M hr)
  have hp : sx (32 * (c.val : Int)) en.c = r :=
    P_injective (he.trans her.symm)
  have hshift : en.c + R5TdnRouteJ.sh32 (c.val : Int) =
      sx (32 * (c.val : Int)) en.c := by
    rcases en.c with ⟨x,y,z⟩
    simp [R5TdnRouteJ.sh32,sx]
  have hbad := R5TdnRouteJ.station_route_disjoint p
    (w.bits[c.val]'c.isLt) en hen w.bits.length c.val c.isLt r hr
  exact hbad (hshift.trans hp)

private theorem shape_pass_nodup (w : WordVersion) (p : Bool)
    (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 String)
    (hn : 1 ≤ w.bits.length) :
    (allStationSites w p ++
      (R5TdnRouteJ.routeBody M w.bits.length).map Prod.fst).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨allStationSites_nodup w p,
    routeBody_nodup w.bits.length hn M,?_⟩
  intro a ha b hb he
  unfold allStationSites at ha
  obtain ⟨c,hc,has⟩ := List.mem_flatMap.mp ha
  exact site_route_disjoint w p c M has (he.symm ▸ hb)

/-- The real TDN pass, with every station and the *emitted* original
    route including its actual final gate, has distinct source sites. -/
theorem tdn_positions_nodup (w : WordVersion)
    (j : TdnStructuralCore.Pass) (p : Bool) (turn : Fin 4)
    (hn : 1 ≤ w.bits.length) :
    (((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun Q => Q.moves turn)).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 String := GlueLift.liftTile (R5TdnRouteJ.spellT j p)
  have hs :
      (((List.finRange w.bits.length).flatMap
        (fun c => (SourcePiece.tdnStation w j p c).moves turn)).map Prod.fst) =
      allStationSites w p := by
    simp only [List.map_flatMap]
    unfold allStationSites
    apply congrArg (fun g : Fin w.bits.length → List (Position 3) =>
      (List.finRange w.bits.length).flatMap g)
    funext c
    exact tdnStation_positions w j p c turn
  have hr :
      (((SourcePiece.tdnRoute w j p).moves turn).map Prod.fst) =
      ((R5TdnRouteJ.routeBody M w.bits.length).map Prod.fst) := by
    simp only [SourcePiece.moves,List.map_map,Function.comp_def]
    rfl
  simp only [R5StarArmPasses.passPieces,List.flatMap_append,
    List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append]
  rw [hs,hr]
  exact shape_pass_nodup w p M hn

/-- TDM uses the *same checked sites*, but distinct original mode-specific
    tiles and its own original route spelling. -/
theorem tdm_positions_nodup (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (turn : Fin 4)
    (hn : 1 ≤ w.bits.length) :
    (((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun Q => Q.moves turn)).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 String := GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell j mu p)
  have hs :
      (((List.finRange w.bits.length).flatMap
        (fun c => (SourcePiece.tdmStation w j mu p c).moves turn)).map Prod.fst) =
      allStationSites w p := by
    simp only [List.map_flatMap]
    unfold allStationSites
    apply congrArg (fun g : Fin w.bits.length → List (Position 3) =>
      (List.finRange w.bits.length).flatMap g)
    funext c
    exact tdmStation_positions w j mu p c turn
  have hr :
      (((SourcePiece.tdmRoute w j mu p).moves turn).map Prod.fst) =
      ((R5TdnRouteJ.routeBody M w.bits.length).map Prod.fst) := by
    simp only [SourcePiece.moves,List.map_map,Function.comp_def]
    rfl
  simp only [R5StarArmPasses.passPieces,List.flatMap_append,
    List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append]
  rw [hs,hr]
  exact shape_pass_nodup w p M hn

/-- Moving and rendering *all* full source moves preserves their positions,
    including the original order and the route's final gate. -/
private theorem placed_flatMap_positions (f : NativeFrame)
    (ps : List SourcePiece) :
    ((ps.flatMap fun P => placed f (P.moves f.turn)).map Prod.fst) =
      ((placed f (ps.flatMap fun P => P.moves f.turn)).map Prod.fst) := by
  simp only [placed,List.map_flatMap,List.map_map,Function.comp_def]

theorem tdn_placed_positions_nodup (w : WordVersion)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : NativeFrame)
    (hn : 1 ≤ w.bits.length) :
    (((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  rw [placed_flatMap_positions]
  exact R5StarLiftCopyConsistent.placed_positions_nodup f _
    (tdn_positions_nodup w j p f.turn hn)

theorem tdm_placed_positions_nodup (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (f : NativeFrame)
    (hn : 1 ≤ w.bits.length) :
    (((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  rw [placed_flatMap_positions]
  exact R5StarLiftCopyConsistent.placed_positions_nodup f _
    (tdm_positions_nodup w j mu p f.turn hn)

/-- Uniqueness of sites implies functional tile identity at repeated sites.
    This proves SiteConsistent without identifying TDN and TDM tiles. -/
private theorem siteConsistent_of_nodup :
    ∀ (l : List R5StarDeliveryLinks.Move),
      (l.map Prod.fst).Nodup →
        R5StarColoredOneStep.SiteConsistent l
  | [], _ => by
      intro a ha
      cases ha
  | x :: xs, h => by
      have hh := List.nodup_cons.mp h
      intro a ha b hb he
      rcases List.mem_cons.mp ha with hax | hax
      · subst a
        rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          rfl
        · exfalso
          apply hh.1
          have hm : b.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hbx
          simpa only [←he] using hm
      · rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          exfalso
          apply hh.1
          have hm : a.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hax
          simpa only [he] using hm
        · exact siteConsistent_of_nodup xs hh.2 a hax b hbx he

/-- The exact scheduled contexts; word positivity is from At, not a
    newly postulated header/shape/route property. -/
theorem tdn_at_positions_nodup
    {n : Nat} {root : R5StarOutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : TdnStructuralCore.Pass) (p : Bool)
    (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdn j p⟩ f) :
    (((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  have hw : w.bits ≠ [] := R5StarArmParents.at_bits_nonempty hA
  exact tdn_placed_positions_nodup w j p f
    (List.length_pos_of_ne_nil hw)

theorem tdm_at_positions_nodup
    {n : Nat} {root : R5StarOutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : TdmStructuralCore.Pass) (mu p : Bool)
    (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm j mu p⟩ f) :
    (((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  have hw : w.bits ≠ [] := R5StarArmParents.at_bits_nonempty hA
  exact tdm_placed_positions_nodup w j mu p f
    (List.length_pos_of_ne_nil hw)

/-- Same literal scheduled lists, now including full-tile SiteConsistent. -/
theorem tdn_at_siteConsistent
    {n : Nat} {root : R5StarOutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : TdnStructuralCore.Pass) (p : Bool)
    (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdn j p⟩ f) :
    R5StarColoredOneStep.SiteConsistent
      ((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
        (fun P => placed f (P.moves f.turn))) :=
  siteConsistent_of_nodup _ (tdn_at_positions_nodup w j p f hA)

theorem tdm_at_siteConsistent
    {n : Nat} {root : R5StarOutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : TdmStructuralCore.Pass) (mu p : Bool)
    (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm j mu p⟩ f) :
    R5StarColoredOneStep.SiteConsistent
      ((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
        (fun P => placed f (P.moves f.turn))) :=
  siteConsistent_of_nodup _ (tdm_at_positions_nodup w j mu p f hA)

end
end Tile.Section4.Round3.R5StarTdmTdnConsistent
#check @Tile.Section4.Round3.R5StarTdmTdnConsistent.tdn_at_positions_nodup
#print axioms Tile.Section4.Round3.R5StarTdmTdnConsistent.tdn_at_positions_nodup

#check @Tile.Section4.Round3.R5StarTdmTdnConsistent.tdm_at_positions_nodup
#print axioms Tile.Section4.Round3.R5StarTdmTdnConsistent.tdm_at_positions_nodup

#check @Tile.Section4.Round3.R5StarTdmTdnConsistent.tdn_at_siteConsistent
#print axioms Tile.Section4.Round3.R5StarTdmTdnConsistent.tdn_at_siteConsistent

#check @Tile.Section4.Round3.R5StarTdmTdnConsistent.tdm_at_siteConsistent
#print axioms Tile.Section4.Round3.R5StarTdmTdnConsistent.tdm_at_siteConsistent

