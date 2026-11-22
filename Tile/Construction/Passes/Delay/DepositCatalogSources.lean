/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositCatalogForeign
public import Tile.Construction.Passes.Delay.DepositPrefixForeign
public import Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
public import Tile.Construction.Labels.LabelOwnershipR1Seed
public import Tile.Construction.Return.DescriptorFacts
public import Tile.Construction.Labels.LabelOwnershipR1DRP
public import Tile.Construction.Passes.Fan.String

@[expose] public section


/-! Descriptor and repaired-source grammars for DRP, FAN, RET, SEED,
Q6D and STITCH. The finite stock is never unfolded. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositCatalogSources
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

theorem foreign_head (F : Tile.Construction.Family.Family String) (hF : FaceHead F) : Foreign F :=
  foreign_zero F (fun i e s h => head_separated s (hF i e s h))

theorem q6d_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d k)) := by
  apply foreign_framed
  intro i e s h
  obtain ⟨a,ha,hs⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound k
      i e s h
  obtain ⟨p,hp⟩ := ha
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨_,k,head_separated _ (q6_label_head _),hs.symm⟩
  · exact ⟨_,k,head_separated _ (q6_label_head _),hs.symm⟩

theorem stitch_namespace_head (s : String) :
    Head (Tile.Construction.Prefix.Stitch.namespaceReset s) := by
  dsimp only [Tile.Construction.Prefix.Stitch.namespaceReset]
  q6foreign_head_tac

theorem stitch_first_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.Stitch.firstLabel p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Stitch.firstLabel,
    Tile.Construction.Prefix.Stitch.resetEntry,
        Tile.Construction.Prefix.Stitch.namespaceReset] <;> q6foreign_head_tac

theorem stitch_final_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.Stitch.finalLabel p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Stitch.finalLabel,
    Tile.Construction.Prefix.Stitch.returnEntry,
        Tile.Construction.Prefix.Stitch.namespaceReset] <;> q6foreign_head_tac

theorem stitch_edge_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) (n : Nat) :
    Head (Tile.Construction.Prefix.Stitch.edge p n) := by
  dsimp only [Tile.Construction.Prefix.Stitch.edge,Tile.Construction.Prefix.Stitch.namespaceReset]
  q6foreign_head_tac

theorem return_even_head (p : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spellEven p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spellEven] <;> q6foreign_head_tac

theorem stitch_role_head (r : Tile.Construction.Prefix.Stitch.StitchRole) (e : Direction 3)
    (s : String) (h : Tile.Construction.Prefix.Stitch.faces r e = some s) : Head s := by
  cases r with
  | workingReset p i =>
    simp only [Tile.Construction.Prefix.Stitch.faces,Tile.Construction.Prefix.Stitch.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact stitch_first_head _
      | with_reducible exact stitch_final_head _
      | with_reducible exact stitch_edge_head _ _
  | resetFork b =>
    cases b <;> simp only [Tile.Construction.Prefix.Stitch.faces,
        Tile.Construction.Prefix.Stitch.resetFork,
      Bool.false_eq_true,↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact stitch_first_head _
      | with_reducible exact stitch_namespace_head _
  | periodicReturn r =>
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_even_head p
  | capReentry =>
    simp only [Tile.Construction.Prefix.Stitch.faces,Tile.Construction.Prefix.Stitch.capReentry]
        at h
    split_ifs at h <;> cases h
    · dsimp only [Tile.Construction.Prefix.Stitch.returnExit]
      q6foreign_head_tac
    · q6foreign_head_tac

theorem stitch_source_head : FaceHead Tile.Construction.Prefix.Stitch.family := by
  intro i e s h
  obtain ⟨r,hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some s at h
  rw [← hr] at h
  exact stitch_role_head r e s h

theorem stitch_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch k)) := by
  change Foreign (if k.val = 0 then Tile.Construction.Prefix.Stitch.family else
    Tile.Construction.Frames.FrozenFamilies.frame .q6estitch k)
  split_ifs
  · exact foreign_head _ stitch_source_head
  · exact foreign_frozen _ (fun i e s h => head_separated s (stitch_source_head i e s h)) k

theorem seed_bond_head (n : Nat) : Head ("SEED:" ++
    Tile.Construction.Family.Seed.directionName n) := by
  q6foreign_head_tac

theorem seed_launch_head (tail : String) : Head (Tile.Construction.Family.Seed.launch ++ tail) := by
  dsimp only [Tile.Construction.Family.Seed.launch]
  q6foreign_head_tac

theorem seed_normalize_head (s : String) (h : Head s) :
    Head (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · simpa only [String.append_empty] using seed_launch_head ""
  · exact seed_launch_head _
  · exact seed_launch_head _
  · exact seed_launch_head _
  · exact h

theorem seed_tile_face {f : Fin 6 → Option String} (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.tile f e = some s) : ∃ k, f k = some s := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h <;> exact ⟨_,h⟩

theorem seed_node_head (p : Fin 6) (m : Fin 32) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.node p m e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals exact seed_bond_head _

theorem seed_root_head (p : Fin 5) (m : Fin 16) (tag : Fin 5)
    (e : Direction 3) (s : String) (h : Tile.Construction.Family.Seed.root p m tag e = some s) :
        Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals first | exact seed_bond_head _ | exact seed_launch_head _

theorem seed_centre_head (m : Fin 63) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.centre m e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals exact seed_bond_head _

theorem seed_tdn_launch_head (tail : String) : Head
    (Tile.Construction.Family.SeedFrozenRoots.tdnLaunch ++ tail) := by
  dsimp only [Tile.Construction.Family.SeedFrozenRoots.tdnLaunch]
  q6foreign_head_tac

theorem seed_rootAtLaunch_head (p : Fin 5) (m : Fin 16) (launch : String)
    (hl : Head launch) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m launch e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals first | exact hl | exact seed_bond_head _

theorem seed_tdn_head (i : Fin 2) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.tdnRoot i e = some s) : Head s := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
  split_ifs at h
  · exact seed_rootAtLaunch_head _ _ _
      (by simpa only [String.append_empty] using seed_tdn_launch_head "") e s h
  · exact seed_rootAtLaunch_head _ _ _ (seed_tdn_launch_head _) e s h

theorem seed_odd_head (i : Fin 2) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.oddRoot i e = some s) : Head s := by
  unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
  split_ifs at h <;> exact seed_rootAtLaunch_head _ _ _ (seed_tdn_launch_head _) e s h

theorem seed_source_head :
    FaceHead (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) := by
  intro i e s h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e s h with
    ⟨p,m,h⟩ | ⟨p,m,t,h⟩ | ⟨m,h⟩ | ⟨k,h⟩ | ⟨k,h⟩
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_node_head p m e a ha)
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_root_head p m t e a ha)
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_centre_head m e a ha)
  · exact seed_tdn_head k e s h
  · exact seed_odd_head k e s h

theorem seed_foreign : Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) :=
  foreign_head _ seed_source_head

theorem return_native_spell_head (l : Tile.Construction.Return.Source.SourceLabel) :
    Head l.spell := by
  cases l <;> dsimp only [Tile.Construction.Return.Source.SourceLabel.spell] <;> q6foreign_head_tac

/-- Strip the source driver once, retaining a fixed prefix that the later
side replacement cannot change. The unknown wire body remains symbolic. -/
theorem return_stripped_prefix (l : Tile.Construction.Return.Source.SourceLabel) :
    ∃ head tail, Tile.Construction.Return.SourceDecomposition.stripDriver l.spell = head ++ tail ∧
      PrefixHead head ∧ Tile.Construction.Select.StoreSpelling.NoStartIn head "#side0" := by
  cases l with
  | prbClimb =>
    refine ⟨"c43-r1-win-climb[in]","",?_,?_,by decide⟩
    · decide
    · q6foreign_prefix_tac
  | retWire body =>
    have hne : (Tile.Construction.Return.Source.SourceLabel.retWire body).spell ≠
        "c43-r1-PRB:win-climb[in]" := by
      intro he
      have hp : ("c43-r1-RET:" : String).toList <+:
          (Tile.Construction.Return.Source.SourceLabel.retWire body).spell.toList := by
        change ("c43-r1-RET:" : String).toList <+:
          ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
        rw [String.toList_append]
        exact List.prefix_append _ _
      rw [he] at hp
      exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-PRB:win-climb[in]" : String).toList) hp
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-ret[",tail,?_,?_,by decide⟩
    · unfold Tile.Construction.Return.SourceDecomposition.stripDriver
      rw [if_neg hne]
      simpa only [Tile.Construction.Return.Source.SourceLabel.spell,← String.append_assoc,
          String.reduceAppend] using ht
    · q6foreign_prefix_tac
  | seedLink =>
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-seed-link",tail,?_,?_,by decide⟩
    · change (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace
        "c43-r1-RET:" "c43-r1-") = _
      simpa only [← String.append_assoc,String.reduceAppend] using ht
    · q6foreign_prefix_tac
  | centre =>
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-R5-centre-port[]",tail,?_,?_,by decide⟩
    · change (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace
        "c43-r1-RET:" "c43-r1-") = _
      simpa only [← String.append_assoc,String.reduceAppend] using ht
    · q6foreign_prefix_tac

theorem return_repair_name_head (g : Tile.Construction.Return.Generated.Label) :
    Head (Tile.Construction.Return.SourceDecomposition.repairName g) := by
  obtain ⟨head,tail,ht,hh,_⟩ := return_stripped_prefix (Tile.Construction.Return.RoleData.decode g)
  unfold Tile.Construction.Return.SourceDecomposition.repairName
      Tile.Construction.Return.SourceDecomposition.sourceName
      Tile.Construction.Return.RoleData.labelName
  rw [ht]
  exact Head.of_prefix ((hh.append tail).append "#side0")

theorem return_side_name_head (side : Fin 4)
    (g : Tile.Construction.Return.Generated.Label) :
    Head (Tile.Construction.Return.Side.sideLabel side
        (Tile.Construction.Return.SourceDecomposition.repairName g)) := by
  obtain ⟨head,tail,ht,hh,hn⟩ := return_stripped_prefix (Tile.Construction.Return.RoleData.decode g)
  unfold Tile.Construction.Return.Side.sideLabel
      Tile.Construction.Return.SourceDecomposition.repairName
    Tile.Construction.Return.SourceDecomposition.sourceName
        Tile.Construction.Return.RoleData.labelName
  rw [ht,String.append_assoc]
  obtain ⟨tail',hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep head (tail ++ "#side0")
    "#side0" ("#side" ++ toString side.val) (by decide) hn
  rw [hr]
  exact Head.of_prefix (hh.append tail')

/-- A source-row list contributes only mapped source label names. The list
and optional source-tile lookup are arbitrary and never evaluated. -/
theorem return_repair_list_labels (rows : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (rows.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ s => ∃ g, Tile.Construction.Return.SourceDecomposition.repairName g = s) := by
  intro i e s h
  have hi := i.property
  change i.val ∈ (rows.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?).toFinset
      at hi
  obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
  unfold Tile.Construction.Return.SourceDecomposition.repairTile? at hr
  obtain ⟨a,_,ha⟩ := Option.map_eq_some_iff.mp hr
  change i.val e = some s at h
  rw [← ha] at h
  obtain ⟨g,_,hg⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g,hg⟩

theorem return_repair_labels : Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
    (fun _ s => ∃ g, Tile.Construction.Return.SourceDecomposition.repairName g = s) := by
  intro i e s h
  rcases i with (i | i) | i
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.walk11Continuation i.val e s h
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.realC i e s h
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.realD i e s h

theorem return_native_head : FaceHead Tile.Construction.Return.SourceDecomposition.native255 := by
  intro i e s h
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_native_spell_head (Tile.Construction.Return.RoleData.decode g)

theorem return_repair_head : FaceHead Tile.Construction.Return.SourceDecomposition.repair194 := by
  intro i e s h
  obtain ⟨g,rfl⟩ := return_repair_labels i e s h
  exact return_repair_name_head g

theorem return_base_head : FaceHead Tile.Construction.Return.SourceDecomposition.base :=
  faceHead_union return_native_head return_repair_head

theorem return_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret k)) :=
  foreign_frozen _ (fun i e s h => head_separated s (return_base_head i e s h)) k

theorem return_side_head (side : Fin 4) : FaceHead
    (Tile.Construction.Return.Side.sideBase side) := by
  intro i e s h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,rfl⟩ := return_repair_labels i _ a ha
  exact return_side_name_head side g

theorem return_side_foreign (side : Fin 3) (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.retSide side k)) :=
  foreign_frozen _ (fun i e s h => head_separated s
    (return_side_head (Tile.Construction.Return.Side.sideOfId side) i e s h)) k

/-- Source list combinators preserve a face grammar without rendering their
paths or traversing the generated inventory. -/
def ListHead (ts : List (PhysicalTile 3 String)) : Prop :=
  ∀ t ∈ ts, ∀ (e : Direction 3) (s : String), t e = some s → Head s

theorem listHead_append {xs ys : List (PhysicalTile 3 String)}
    (hx : ListHead xs) (hy : ListHead ys) : ListHead (xs ++ ys) := by
  intro t ht e s h
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht e s h
  · exact hy t ht e s h

theorem listHead_singleton (t : PhysicalTile 3 String)
    (ht : ∀ (e : Direction 3) (s : String), t e = some s → Head s) : ListHead [t] := by
  intro u hu
  have he : u = t := by simpa only [List.mem_singleton] using hu
  subst u
  exact ht

theorem listHead_flatMap {α : Type} (xs : List α)
    (f : α → List (PhysicalTile 3 String))
    (hf : ∀ a, ListHead (f a)) : ListHead (xs.flatMap f) := by
  intro t ht e s h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
  exact hf a t ha e s h

theorem drp_label_head (s : String) : Head (Tile.Construction.Labels.DRPString.drp s) := by
  dsimp only [Tile.Construction.Labels.DRPString.drp]
  q6foreign_head_tac

theorem drp_route_edge_head (p : Bool) (key phase : String) (n : Nat) :
    Head (Tile.Construction.Labels.DRPString.routeEdge p key phase n) := drp_label_head _

theorem drp_lower_edge_head (p : Bool) (key : String) (first : Bool) (n : Nat) :
    Head (Tile.Construction.Labels.DRPString.lowerEdge p key first n) := drp_label_head _

theorem drp_route_port_head (p : Bool) (key name : String) :
    Head (Tile.Construction.Labels.DRPString.routePort p key name) := drp_label_head _

theorem drp_lower_port_head (p : Bool) (key : String) (first : Bool) :
    Head (Tile.Construction.Labels.DRPString.lowerPort p key first) := drp_label_head _

theorem drp_old_launch_head (p : Bool) : Head (Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases p <;> dsimp only [Tile.Construction.Labels.DRPString.oldLaunch] <;> q6foreign_head_tac

theorem drp_cont_launch_head (p : Bool) : Head (Tile.Construction.Labels.DRPString.contLaunch p) :=
    drp_label_head _

theorem drp_launch_head (p cont : Bool) :
    Head (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                        Tile.Construction.Labels.DRPString.oldLaunch p) := by
  split_ifs
  · exact drp_cont_launch_head p
  · exact drp_old_launch_head p

theorem drp_serial_head (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Head incoming) (hedge : ∀ n, Head (edge n)) (hfinal : Head finalFace.2)
    (i : Fin points.length) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace i e =
        some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.serialTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hin | exact hedge _ | exact hfinal

theorem drp_serials_head (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Head incoming) (hedge : ∀ n, Head (edge n)) (hfinal : Head finalFace.2) :
    ListHead (Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) := by
  intro t ht e s h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact drp_serial_head points producer incoming edge finalFace hin hedge hfinal i e s h

theorem drp_tail_head (p : Bool) (key : String) (x : Int) :
    ListHead (Tile.Construction.Labels.DRPString.tailTiles p key x) :=
  drp_serials_head _ _ _ _ _ (drp_label_head _) (drp_route_edge_head p key "tail")
    (drp_route_port_head p key "reset-tail-fork")

theorem drp_lower_head (p : Bool) (key : String) (x : Int) (first : Bool) :
    ListHead (Tile.Construction.Labels.DRPString.lowerTiles p key x first) :=
  drp_serials_head _ _ _ _ _ (drp_lower_port_head p key first)
    (drp_lower_edge_head p key first) (drp_route_port_head p key "reset-west-in")

theorem drp_west_head (p : Bool) (key : String) (x : Int) :
    ListHead (Tile.Construction.Labels.DRPString.westTiles p key x) :=
  drp_serials_head _ _ _ _ _ (drp_route_port_head p key "reset-west-in")
    (drp_route_edge_head p key "west") (drp_route_port_head p key "reset-arrive")

theorem drp_head_tiles_head (p : Bool) (key launch : String) (hl : Head launch) :
    ListHead (Tile.Construction.Labels.DRPString.headTiles p key launch) :=
  drp_serials_head _ _ _ _ _ (drp_route_port_head p key "reset-upper")
    (drp_route_edge_head p key "head") hl

theorem drp_tail_fork_head (p : Bool) (key : String) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.tailFork p key e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.tailFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_middle_fork_head (p : Bool) (key : String) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.middleFork p key e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.middleFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_route_tiles_head (p cont : Bool) (n : Fin 5) :
    ListHead (Tile.Construction.Labels.DRPString.routeTiles p cont n) := by
  dsimp only [Tile.Construction.Labels.DRPString.routeTiles]
  apply listHead_append
  · apply listHead_append
    · exact listHead_append (drp_tail_head _ _ _)
        (listHead_singleton _ (drp_tail_fork_head _ _))
    · apply listHead_flatMap
      intro a
      exact listHead_append (listHead_append (drp_lower_head _ _ _ _) (drp_west_head _ _ _))
        (listHead_singleton _ (drp_middle_fork_head _ _))
  · exact drp_head_tiles_head _ _ _ (drp_launch_head _ _)

theorem drp_route_body_head (p cont : Bool) (n : Fin 5) :
    ListHead (Tile.Construction.Labels.DRPString.routeBodyTiles p cont n) := by
  intro t ht e s h
  exact drp_route_tiles_head p cont n t (List.mem_of_mem_dropLast ht) e s h

theorem drp_head_tile_head (p : Bool) (key launch : String) (hl : Head launch)
    (e : Direction 3) (s : String) (h : Tile.Construction.Labels.DRPString.headTile p key launch e =
        some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.headTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hl | exact drp_label_head _

def SourcePrefix (pre s : String) : Prop := pre.toList <+: s.toList

instance sourcePrefixDecidable (pre s : String) : Decidable (SourcePrefix pre s) := by
  unfold SourcePrefix
  infer_instance

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

macro "source_prefix_tac" : tactic =>
  `(tactic| repeat (first | apply sourcePrefix_append | decide))

set_option maxHeartbeats 800000 in
theorem fan_spell_prefix (g : Tile.Construction.Passes.Fan.Core.Label) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.spell g) ∨
      SourcePrefix "c43-r1-BF0:" (Tile.Construction.Passes.Fan.Spelling.spell g) := by
  cases g with
  | north port =>
    apply Or.inl
    cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,
      Tile.Construction.Passes.Fan.Spelling.northPortSpell,Tile.Construction.Passes.Fan.Spelling.northBase] <;> source_prefix_tac
  | guide p s port =>
    apply Or.inl
    cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,
      Tile.Construction.Passes.Fan.Spelling.guidePortSpell] <;> source_prefix_tac
  | excursion p s b port =>
    apply Or.inl
    cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,
      Tile.Construction.Passes.Fan.Spelling.excursionPortSpell] <;> source_prefix_tac
  | resetStart p key =>
    apply Or.inl
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    source_prefix_tac
  | west p port =>
    apply Or.inl
    cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,
      Tile.Construction.Passes.Fan.Core.westPortSpell] <;> source_prefix_tac
  | route p port =>
    apply Or.inl
    cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,
      Tile.Construction.Passes.Fan.Spelling.routePortSpell] <;> source_prefix_tac
  | gateWire p bay =>
    apply Or.inl
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell,Tile.Construction.Passes.Fan.Core.gateWireSpell]
    source_prefix_tac
  | bfLaunch p =>
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    source_prefix_tac
  | bfReaderStart p =>
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    source_prefix_tac

theorem fan_side_F (side : Fin 4) (tail : String) :
    ∃ rest, Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-FAN0:" ++ tail) =
        "c43-r1-F" ++ rest := by
  obtain ⟨r,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "c43-r1-" "FAN0" "" (":" ++ tail) ("FAN" ++ toString side.val)
    (by decide) (by decide) (by decide)
  have hfirst : ("c43-r1-FAN0:" ++ tail).replace "FAN0" ("FAN" ++ toString side.val) =
      "c43-r1-F" ++ ("AN" ++ toString side.val ++ r) := by
    simpa only [String.empty_append,← String.append_assoc,String.reduceAppend] using hr
  obtain ⟨rest,hrest⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-F"
    ("AN" ++ toString side.val ++ r) "BF0" ("BF" ++ toString side.val)
    (by decide) (by decide)
  exact ⟨rest,by simpa only [Tile.Construction.Passes.Fan.String.sideSpell,hfirst] using hrest⟩

theorem fan_side_B (side : Fin 4) (tail : String) :
    ∃ rest, Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-BF0:" ++ tail) =
        "c43-r1-B" ++ rest := by
  obtain ⟨r,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-BF0"
    (":" ++ tail) "FAN0" ("FAN" ++ toString side.val) (by decide) (by decide)
  obtain ⟨rest,hrest⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "c43-r1-" "BF0" "" r ("BF" ++ toString side.val)
    (by decide) (by decide) (by decide)
  have hfirst : ("c43-r1-BF0:" ++ tail).replace "FAN0" ("FAN" ++ toString side.val) =
      "c43-r1-BF0" ++ r := by
    simpa only [← String.append_assoc,String.reduceAppend] using hr
  refine ⟨"F" ++ toString side.val ++ rest,?_⟩
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [hfirst]
  simpa only [String.empty_append,← String.append_assoc,String.reduceAppend] using hrest

theorem fan_label_separated (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    Separated (Tile.Construction.Passes.Fan.String.labelName side g) := by
  rcases fan_spell_prefix g with h | h
  · obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ h
    obtain ⟨rest,hr⟩ := fan_side_F side tail
    change Separated (Tile.Construction.Passes.Fan.String.sideSpell side
        (Tile.Construction.Passes.Fan.Spelling.spell g))
    rw [ht,hr]
    exact separated_namespace _ 'F' (char_append _ _ 7 'F' (by decide))
      (by decide) (by decide) (by decide)
  · obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ h
    obtain ⟨rest,hr⟩ := fan_side_B side tail
    change Separated (Tile.Construction.Passes.Fan.String.sideSpell side
        (Tile.Construction.Passes.Fan.Spelling.spell g))
    rw [ht,hr]
    exact separated_namespace _ 'B' (char_append _ _ 7 'B' (by decide))
      (by decide) (by decide) (by decide)

theorem fan_foreign (side : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan side)) := by
  apply foreign_frozen
  intro i e s h
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact fan_label_separated side g

theorem drp_probe_prefix (g : Tile.Construction.Prefix.ProbeReader.Label) :
    SourcePrefix "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase] <;> source_prefix_tac
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> source_prefix_tac
  | resetStart p key =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
    source_prefix_tac

theorem drp_native_label_head (g : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (drp_probe_prefix g)
  obtain ⟨rest,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-" tail
    "PROBE6.BAD" "DRP.c" (by decide) (by decide)
  obtain ⟨rest',hr'⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep "" "c43-r1-" "" rest
    "c43-r1-DRP:" (by decide) (by decide) (by decide)
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [ht,hr]
  simp only [String.empty_append] at hr'
  rw [hr']
  q6foreign_head_tac

theorem drp_native_tiles_head (p b : Bool) : ListHead
    (Tile.Construction.Labels.DRPSourceNative.nativeTiles p b) := by
  intro t ht e s h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact drp_native_label_head g

theorem drp_guide_head (p : Bool) : ListHead
    ((Tile.Construction.Prefix.ProbeGuide.guidePiece p .bad).map
      (fun qt => GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel qt.2)) := by
  intro t ht e s h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact drp_native_label_head g

theorem drp_station_fork_head (p : Bool) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.stationFork p e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.stationFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_station_tiles_head (p b : Bool) : ListHead
    (Tile.Construction.Labels.DRPString.stationTiles p b) :=
  listHead_append (listHead_append (drp_native_tiles_head p b) (drp_guide_head p))
    (listHead_singleton _ (drp_station_fork_head p))

theorem drp_raw_head (r : Tile.Construction.Labels.DRPString.SourceRole) (e : Direction 3)
    (s : String)
    (h : Tile.Construction.Labels.DRPString.rawGen r e = some s) : Head s := by
  rcases r with (⟨p,i⟩ | ⟨p,i⟩) | ⟨p,cont⟩
  · exact drp_station_tiles_head p.1 p.2 _ (List.getElem_mem i.isLt) e s h
  · exact drp_route_body_head p.1 p.2.1 p.2.2 _ (List.getElem_mem i.isLt) e s h
  · exact drp_head_tile_head _ _ _ (drp_launch_head p cont) e s h

theorem drp_source_head : FaceHead Tile.Construction.Labels.DRPString.base := by
  intro i e s h
  rcases Tile.Construction.Labels.LabelOwnershipR1DRP.base_sound i e s h with ⟨r,_,hr⟩ | hr
  · exact drp_raw_head r e s hr
  · exact drp_head_tile_head _ _ _ portLabel_head e s hr

theorem drp_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp k)) :=
  foreign_frozen _ (fun i e s h => head_separated s (drp_source_head i e s h)) k

/-- Exactly the descriptor/repaired-source constructor groups proved here. -/
def SourceForeign : Tile.Construction.Labels.Inventory.Fam → Prop
  | .drp _ | .fan _ | .ret _ | .retSide _ _ | .seed | .q6d _ | .q6eStitch _ => True
  | _ => False

theorem source_foreign (f : Tile.Construction.Labels.Inventory.Fam) (hf : SourceForeign f) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family f) := by
  cases f with
  | drp k => exact drp_foreign k
  | fan side => exact fan_foreign side
  | ret k => exact return_foreign k
  | retSide side k => exact return_side_foreign side k
  | seed => exact seed_foreign
  | q6d k => exact q6d_foreign k
  | q6eStitch k => exact stitch_foreign k
  | _ => exact False.elim hf

#print axioms query_stem
#print axioms query_rendered_stem
#print axioms gate_rendered_stem
#print axioms head_separated
#print axioms foreign_head
#print axioms q6d_foreign
#print axioms stitch_namespace_head
#print axioms stitch_first_head
#print axioms stitch_final_head
#print axioms stitch_edge_head
#print axioms return_even_head
#print axioms stitch_role_head
#print axioms stitch_source_head
#print axioms stitch_foreign
#print axioms seed_bond_head
#print axioms seed_launch_head
#print axioms seed_normalize_head
#print axioms seed_tile_face
#print axioms seed_node_head
#print axioms seed_root_head
#print axioms seed_centre_head
#print axioms seed_tdn_launch_head
#print axioms seed_rootAtLaunch_head
#print axioms seed_tdn_head
#print axioms seed_odd_head
#print axioms seed_source_head
#print axioms seed_foreign
#print axioms return_native_spell_head
#print axioms return_stripped_prefix
#print axioms return_repair_name_head
#print axioms return_side_name_head
#print axioms return_repair_list_labels
#print axioms return_repair_labels
#print axioms return_native_head
#print axioms return_repair_head
#print axioms return_base_head
#print axioms return_foreign
#print axioms return_side_head
#print axioms return_side_foreign
#print axioms ListHead
#print axioms listHead_append
#print axioms listHead_singleton
#print axioms listHead_flatMap
#print axioms drp_label_head
#print axioms drp_route_edge_head
#print axioms drp_lower_edge_head
#print axioms drp_route_port_head
#print axioms drp_lower_port_head
#print axioms drp_old_launch_head
#print axioms drp_cont_launch_head
#print axioms drp_launch_head
#print axioms drp_serial_head
#print axioms drp_serials_head
#print axioms drp_tail_head
#print axioms drp_lower_head
#print axioms drp_west_head
#print axioms drp_head_tiles_head
#print axioms drp_tail_fork_head
#print axioms drp_middle_fork_head
#print axioms drp_route_tiles_head
#print axioms drp_route_body_head
#print axioms drp_head_tile_head
#print axioms SourcePrefix
#print axioms sourcePrefixDecidable
#print axioms sourcePrefix_append
#print axioms sourcePrefix_factor
#print axioms fan_spell_prefix
#print axioms fan_side_F
#print axioms fan_side_B
#print axioms fan_label_separated
#print axioms fan_foreign
#print axioms drp_probe_prefix
#print axioms drp_native_label_head
#print axioms drp_native_tiles_head
#print axioms drp_guide_head
#print axioms drp_station_fork_head
#print axioms drp_station_tiles_head
#print axioms drp_raw_head
#print axioms drp_source_head
#print axioms drp_foreign
#print axioms SourceForeign
#print axioms source_foreign
#check source_foreign
#check return_repair_list_labels
end Tile.Construction.Passes.Delay.DepositCatalogSources
