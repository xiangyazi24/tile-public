/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedZ10B
import Tile.Section4.Round3.Q6StructuralGuideFork

/-!
# `G2Source` and `G2Inst`: the typed-internal route certificate and the fibre installation

**`G2Source D Sz`** (every visited typed station route, template then exit, is `RouteOK` in the
Z10B source `Sz` against its entry blockers) is assembled from

* the typed-label certificate `Q6StructuralGuideFork.stationPiece_routeOK` (the whole odd
  station through its fork, in the typed odd station system `SL`: labels
  `Q6StructuralReader.Label`, stock `Q6StructuralOddFamily.stationFamily.stock`);
* its transport along `physicalSpell` into the String source `Sz`
  (`OwnedAssembly.routeOK_mapTiles_prog`, positions and directions fixed), which needs the
  base-internal owned law `BaseOwned` (every Z10B source tile receiving a station label on a
  not-yet-occupied face is a spelled station tile) and the spelling faithfulness `OddFaithful`;
* the exit step `ExitStep`: the local step from the fork to the exit (the next LU, or the
  working-reset head at the final station) in `Sz`.

**`G2Inst D`** (every typed receiver of a visited face is installed in the frame of the incoming
side) is proved from `OddPresents` and `BaseNoAt`: the only Z10B source tiles missing from the
installed frame-`j` family are the two PROBE terminal forks (`Delete6`), whose faces carry no
odd-Q6SER-headed label (`fork_faces`, kernel-decided) and no `@`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedSource

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedFrame
open Tile.Section4.Round3.OwnedZ10B
open Tile.Section4.Round3.R5RotatedRef (FaceRel pos_bond_iff unitGlue)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralTransition (hasTail isTrigger step)
open Tile.Section4.Round3.Q6StructuralReader (Label readerTile readerPos readerPiece)
open Tile.Section4.Round3.Q6StructuralSpelling (labelSpell physicalSpell)
open Tile.Checker.TreeStock (pos)
open Tile.Section4.Round3.Q6StructuralStation (stationPiece forkTile nativePiece patchedGuidePiece)
open Tile.Section4.Round3.Q6StructuralTail (markerPiece)
open Tile.Section4.Round3.Q6StructuralBackwrite (backwritePiece)
open Tile.Section4.Round3.Q6StructuralOddFamily (stationFamily stringFamily)
open Tile.Section4.Round3.G2TypedDriver (typedDriver)
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

noncomputable section

/-! ## 1. Generic route-law tooling (label-polymorphic twins of `OwnedG2`) -/

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Join two checked routes at their common endpoint (`Q6StructuralStoreComposition.route_join`,
label-polymorphic). -/
theorem route_join (S : System 3 La) (index : PortIndex 3 La)
    (xs ys : List (PhysicalMove 3 La)) (middle : PhysicalMove 3 La)
    (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1, hsecond⟩
    | cons b xs => exact ⟨hfirst.1, ih _ hfirst.2 hsecond⟩

def occAtG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La)) (k : ℕ) :
    Finset (Position 3) :=
  occ ∪ ((route.take k).map Prod.fst).toFinset

theorem occAtG_zero (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La)) :
    occAtG occ route 0 = occ := by
  simp [occAtG]

theorem occAtG_succ (occ : Finset (Position 3)) (cur : PhysicalMove 3 La)
    (rest : List (PhysicalMove 3 La)) (k : ℕ) :
    occAtG occ (cur :: rest) (k + 1) = occAtG (insert cur.1 occ) rest k := by
  ext p
  simp only [occAtG, List.take_succ_cons, List.map_cons, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert]
  tauto

def RouteLawG (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (occ : Finset (Position 3))
    (route : List (PhysicalMove 3 La)) : Prop :=
  ∀ k (hk : k + 1 < route.length), ∀ e, nbr (route[k]).1 e ∉ occAtG occ route k →
    incomingTiles U (f (route[k]).2) (σ e) = (incomingTiles S (route[k]).2 e).image f

theorem fibreOK_of_routeLawG (U : System 3 Lb) (S : System 3 La)
    (f : PhysicalTile 3 La → PhysicalTile 3 Lb) (σ : Direction 3 → Direction 3) :
    ∀ (route : List (PhysicalMove 3 La)) (occ : Finset (Position 3)),
      RouteLawG U S f σ occ route → FibreOK U S f σ occ route
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | cur :: nxt :: rest, occ, h => by
      refine ⟨fun e he => ?_, ?_⟩
      · have h0 := h 0 (by simp) e (by rw [occAtG_zero]; exact he)
        exact h0
      · apply fibreOK_of_routeLawG U S f σ (nxt :: rest) (insert cur.1 occ)
        intro k hk e he
        have hk' : k + 1 + 1 < (cur :: nxt :: rest).length := by
          simp only [List.length_cons] at hk ⊢
          omega
        have h1 := h (k + 1) hk' e (by rw [occAtG_succ]; exact he)
        exact h1

def DomRouteG (route : List (PhysicalMove 3 La)) (u : PhysicalTile 3 La) : Prop :=
  ∃ k, ∃ hk : k + 1 < route.length, (route[k]).2 = u

def XRouteG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La))
    (u : PhysicalTile 3 La) (e : Direction 3) : Prop :=
  ∀ k (hk : k + 1 < route.length), (route[k]).2 = u → nbr (route[k]).1 e ∈ occAtG occ route k

/-- The owned law with an arbitrary target system `U` in place of the platform. -/
def OwnedU (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ U.tileSet,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

theorem incoming_eq_U (U : System 3 Lb) (S : System 3 La)
    (hU : ∀ a b : GluePort Lb, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome)
    (hS : ∀ l, 0 < S.glue.strength l)
    {f : PhysicalTile 3 La → PhysicalTile 3 Lb} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hrel : FaceRel S f σ Dom) (hO : OwnedU U S f σ Dom X)
    (hinst : ∀ u, Dom u → ∀ e, ¬ X u e → ∀ t ∈ incomingTiles S u e, f t ∈ U.tileSet)
    {u : PhysicalTile 3 La} (hu : Dom u) (e : Direction 3) (he : ¬ X u e) :
    incomingTiles U (f u) (σ e) = (incomingTiles S u e).image f := by
  have hS' : ∀ a b : GluePort La,
      0 < S.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
    fun a b => pos_bond_iff S.glue hS a b
  ext x
  constructor
  · intro hx
    obtain ⟨hs, hp⟩ := mem_incomingTiles.mp hx
    have hb := (hU _ _).mp hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hO u hu e he x hs hb.1 hb.2)
    refine Finset.mem_image.mpr ⟨t, mem_incomingTiles.mpr ⟨ht, ?_⟩, rfl⟩
    exact (hS' _ _).mpr ((hrel u hu e t ht).mp hb)
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have hm := mem_incomingTiles.mp ht
    refine mem_incomingTiles.mpr ⟨hinst u hu e he t ht, ?_⟩
    exact (hU _ _).mpr ((hrel u hu e t hm.1).mpr ((hS' _ _).mp hm.2))

theorem routeLaw_of_ownedU (U : System 3 Lb) (S : System 3 La)
    (hU : ∀ a b : GluePort Lb, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome)
    (hS : ∀ l, 0 < S.glue.strength l)
    (f : PhysicalTile 3 La → PhysicalTile 3 Lb) (σ : Direction 3 → Direction 3)
    (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La))
    (hrel : FaceRel S f σ (DomRouteG route))
    (hO : OwnedU U S f σ (DomRouteG route) (XRouteG occ route))
    (hinst : ∀ u, DomRouteG route u → ∀ e, ¬ XRouteG occ route u e →
      ∀ t ∈ incomingTiles S u e, f t ∈ U.tileSet) :
    RouteLawG U S f σ occ route := by
  intro k hk e he
  exact incoming_eq_U U S hU hS hrel hO hinst ⟨k, hk, rfl⟩ e (fun hx => he (hx k hk rfl))

end Generic

/-! ## 2. The typed odd station system and the station route -/

theorem lu_mem : readerTile true .head false .lu ∈ stationFamily.stock := by
  apply (Tile.Section4.Round3.Q6StructuralOddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece]

/-- **The typed odd station system**: unit glue on the typed odd station stock. -/
def SL : System 3 Label :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem unitGlue stationFamily.stock
    (readerTile true .head false .lu) lu_mem

theorem SL_tileSet : SL.tileSet = stationFamily.stock := rfl

theorem SL_strength (l : Label) : 0 < SL.glue.strength l := Nat.one_pos

theorem Sz_bond (a b : GluePort String) :
    0 < Sz.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
  pos_bond_iff R5Platform.glue (fun _ => Nat.one_pos) a b

/-- The typed station route of a visited station. -/
abbrev piece (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  stationPiece true t.1 t.2.1

/-- The entry blockers of the typed certificate. -/
abbrev pieceOcc (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  Tile.Section4.Round3.Q6StructuralReaderSchedule.initialOccupied t.2.1 final

/-- The station before its fork. -/
def xsT (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  nativePiece true t.1 t.2.1 ++
    (if hasTail t.1 then markerPiece true (step t.1 t.2.1).2 else []) ++
    (if isTrigger t.1 t.2.1 then backwritePiece else []) ++
    patchedGuidePiece true t.1 t.2.1

/-- The fork, the last template move. -/
def forkMove (t : State × Bool × List Bool) : PhysicalMove 3 Label :=
  (pos 31 1 0, forkTile true t.1 t.2.1)

theorem piece_eq (t : State × Bool × List Bool) : piece t = xsT t ++ [forkMove t] := rfl

/-- The spelling of moves. -/
abbrev spellMove : PhysicalMove 3 Label → PhysicalMove 3 String := mapMoveR id physicalSpell

theorem template_eq (t : State × Bool × List Bool) :
    typedDriver.template t.1 t.2.1 = (piece t).map spellMove := rfl

theorem srcOcc_eq (t : State × Bool × List Bool) (final : Bool) :
    srcOcc t final = pieceOcc t final := by
  ext p
  simp only [srcOcc, typedDriver, pieceOcc,
    Tile.Section4.Round3.Q6StructuralReaderSchedule.initialOccupied,
    Tile.Section4.Round3.G2TypedDriver.readGuard,
    Tile.Section4.Round3.G2TypedDriver.exitGuard, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-! ## 3. The named inputs -/

/-- **The base-internal owned law on the station routes**: a Z10B source tile receiving a
station label across a face whose neighbour is not yet occupied (at every occurrence of the
tile in the route) is a spelled station tile. -/
def BaseOwned : Prop :=
  ∀ (t : State × Bool × List Bool) (final : Bool),
    OwnedU Sz SL physicalSpell id (DomRouteG (piece t)) (XRouteG (pieceOcc t final) (piece t))

/-- **Spelling faithfulness** of the typed odd stations: two station labels meeting across a
face are equal once their spellings are. -/
def OddFaithful : Prop := FaceRel SL physicalSpell id (fun _ => True)

/-- **The exit step**: in `Sz`, after the station before its fork, the fork's local step to the
exit (the next LU, or the working-reset head when final) is checked. -/
def ExitStep : Prop :=
  ∀ (t : State × Bool × List Bool) (final : Bool),
    (final = true → typedDriver.live t.1 t.2.1 = true) →
    ∃ out, LocalStepOK Sz (canonicalIndex Sz.tileSet)
      (((xsT t).map spellMove).foldl (fun o m => insert m.1 o) (srcOcc t final))
      ⟨spellMove (forkMove t), out, typedDriver.exit t.1 t.2.1 final⟩

/-- Spelled station tiles are Z10B source tiles. -/
theorem spell_mem_Sz {x : PhysicalTile 3 Label} (hx : x ∈ stationFamily.stock) :
    physicalSpell x ∈ Sz.tileSet := by
  have h1 : physicalSpell x ∈ stringFamily.stock := by
    rw [Tile.Section4.Round3.Q6StructuralOddFamily.stringFamily, Family.stock_map]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h2 := Tile.Section4.U4.R5Inventory.odd_stock_subset_z10b_zero h1
  rw [Tile.Section4.U4.R5Inventory.z10bFamily_zero_stock] at h2
  exact h2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-! ## 4. `G2Inst`: the receivers are installed -/

/-- The faces of the side-zero PROBE terminal fork carry no odd-Q6SER-headed label and no `@`
(two parities, six faces, kernel-decided from the generator). -/
theorem fork_faces : ∀ (p : Bool) (d : Direction 3),
    ∀ l ∈ (Q6InventoryRepair.sideZeroFork (P5ForkReplacementDesign.sourceFork p) d).toList,
      ¬ HeadIn oddHeads l ∧ '@' ∉ l.toList := by
  decide +kernel

/-- **`G2Inst` from `OddPresents` and `BaseNoAt`.** -/
theorem g2Inst_of (hP : OddPresents) (hB : BaseNoAt) : G2Inst D := by
  intro b s t final u hu e _he x hx
  obtain ⟨hxs, hbond⟩ := mem_incomingTiles.mp hx
  have hb := (Sz_bond _ _).mp hbond
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hb.2
  have hhead : HeadIn oddHeads ℓ := (domRoute_label hu hℓ).2 hP
  have hxℓ : x e.opposite = some ℓ := hb.1.trans hℓ
  change FrozenFrames.tile (opp s) x ∈ R5Platform.platform.tileSet
  apply R5Platform.mem_platform_of_mem_old_stock
  · exact Inventory.mem_stock.mpr ⟨.z10b (opp s), (z10b_stock (opp s) _).mpr ⟨x, hxs, rfl⟩⟩
  · intro hdel
    obtain ⟨j, p, -, heq⟩ := (P5SeamRepair.delete6_iff _).mp hdel
    have h1 : FrozenFrames.tile (opp s) x (turnJ (opp s) e).opposite =
        some (FrozenFrames.label (opp s) ℓ) := by
      rw [tile_face_opp, hxℓ]
      rfl
    rw [heq, P5ForkReplacementDesign.oldFork, FrozenFrames.tile_apply] at h1
    obtain ⟨ℓf, hℓf, hlab⟩ := Option.map_eq_some_iff.mp h1
    have hf := fork_faces p _ ℓf (by rw [hℓf]; exact Option.mem_toList.mpr rfl)
    by_cases hjs : j = opp s
    · subst hjs
      exact hf.1 (FrozenFrames.label_injective _ hlab ▸ hhead)
    · have hxat := hB x hxs _ ℓ hxℓ
      by_cases h0 : opp s = 0
      · rw [h0, FrozenFrames.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hjs (h.trans h0.symm)
        exact hxat (hlab ▸ at_mem_suffix j hj0 ℓf)
      · by_cases hj0 : j = 0
        · rw [hj0, FrozenFrames.label_zero] at hlab
          exact hf.2 (hlab ▸ at_mem_suffix (opp s) h0 ℓ)
        · exact hjs (frame_eq_of_label hj0 h0 hlab)

end
end Tile.Section4.Round3.OwnedSource

#print axioms Tile.Section4.Round3.OwnedSource.fork_faces
#print axioms Tile.Section4.Round3.OwnedSource.g2Inst_of
