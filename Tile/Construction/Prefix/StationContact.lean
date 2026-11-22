/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.StationRoute
import Tile.Construction.Prefix.RouteOwnership
import Tile.Construction.Orientation.Projection
import Tile.Construction.Family.OwnedSourceClosed
import Tile.Construction.Passes.Delay.DepositSignature
import Tile.Construction.Passes.Delay.DepositPrefixForeign
import Tile.Construction.Passes.Delay.DepositRepairFibres
import Tile.Construction.Passes.Delay.DepositBoundaryEncoding
import Tile.Construction.Passes.Delay.DepositRepairLabels

/-!
# Whole-U* outgoing contacts of every odd Q6SER station role

For every installed frame `turn`, semantic state `s`, read bit `b` and source
occurrence `k` of `stationPiece true s b`, every positive contact of the framed
spelled role with ANY tile of the actual repaired stock U*
(`Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock`) is

* on the role's designated input face `turnJ turn (inDir s b k)`, or
* with a framed odd station role of state `s` or of its successor state, whose
  designated input is the opposite face (`StationChild`), or
* (fork `yp`, successor `done` only) with the framed working-reset head, on its
  `ym` input.

This covers the reader, store, double store, native return, LO, marker,
BACKWRITE, guide and fork roles of every station; the dormant reset-start port
of a non-final fork has no receiver at all. The U5 step uses the platform
ownership law `Tile.Construction.Prefix.RouteOwnership.route_owned`, the Z10B base law
`Tile.Construction.Family.OwnedBaseRecv.baseOwned`, spelling injectivity and the typed route
fibre `Tile.Construction.Prefix.StationRoute.out_fibre`; E is excluded by the DELAY excursion
signature and N by the new-tile boundary/fresh trichotomy (both after the earlier draft's
`R5StarQ6ReaderRetained`, generalized from the seven reader edges to an
arbitrary typed label).

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.StationRoute
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

/-- The framed spelled image of a typed station role. -/
def frameTile (turn : Fin 4) (u : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (physicalSpell u)

theorem frameTile_face (turn : Fin 4) (u : PhysicalTile 3 Label) (d : Direction 3) :
    frameTile turn u (turnJ turn d) = ((u d).map labelSpell).map
        (Tile.Construction.Frames.Frozen.label turn) :=
  tile_face turn (physicalSpell u) d

/-! ## E and N exclusion for any typed station label -/

theorem typed_label_ne_query (l : Label) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head l).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem typed_frozen_not_E (t : PhysicalTile 3 Label) (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn (physicalSpell t) ∉ E := by
  intro ht
  obtain ⟨e,μ,p,ph,bit,first,final,n,j,hface⟩ :=
      Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hface
  change (t _).map labelSpell = some g at hg
  obtain ⟨l,_hl,rfl⟩ := Option.map_eq_some_iff.mp hg
  exact typed_label_ne_query l turn μ p _
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨ph,bit,first,final,n,rfl⟩)))) j hspell

theorem label_ne_final (l : Label) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply typed_label_ne_query l turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply typed_label_ne_query l turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed typed station label that
some U5 tile carries. -/
theorem N_no_label (l : Label) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact typed_label_ne_query l turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact label_ne_final l turn a j d lab hf hspell

/-! ## Source route indexing -/

abbrev tri (s : State) (b : Bool) : State × Bool × List Bool := (s, b, [])

theorem srcRoute_eq (s : State) (b final : Bool) :
    Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final =
      (route s b).map Tile.Construction.Family.OwnedSource.spellMove ++
        [Tile.Construction.Passes.Lift.TypedDriver.typedDriver.exit s b final] := by
  rw [Tile.Construction.Family.OwnedAssembly.srcRoute,
      Tile.Construction.Family.OwnedSource.template_eq]

theorem srcRoute_len (s : State) (b final : Bool) :
    (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final).length = (route s b).length +
        1 := by
  rw [srcRoute_eq]; simp

theorem srcRoute_get (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final)[k]'(by
        rw [srcRoute_len]; omega) =
      (((route s b)[k]).1, physicalSpell ((route s b)[k]).2) := by
  have hk' : k < ((route s b).map Tile.Construction.Family.OwnedSource.spellMove).length := by
      simpa using hk
  simp only [srcRoute_eq, List.getElem_append_left hk', List.getElem_map]
  rfl

theorem fst_spellMove : (Prod.fst ∘ Tile.Construction.Family.OwnedSource.spellMove :
    PhysicalMove 3 Label → Position 3) = Prod.fst := rfl

theorem occAt_eq (s : State) (b final : Bool) (k : ℕ) (hk : k ≤ (route s b).length) :
    Tile.Construction.Family.Owned.occAt (Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b)
        final)
      (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final) k =
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
        (route s b) k := by
  have h1 : Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b) final =
      Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final :=
          Tile.Construction.Family.OwnedSource.srcOcc_eq _ final
  have h2 : ((Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final).take k).map
      Prod.fst =
      ((route s b).take k).map Prod.fst := by
    rw [srcRoute_eq, List.take_append_of_le_length (by simpa using hk), ← List.map_take,
      List.map_map, fst_spellMove]
  unfold Tile.Construction.Family.Owned.occAt Tile.Construction.Family.OwnedSource.occAtG
  rw [h1, h2]

theorem src_dom (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length) :
    Tile.Construction.Family.Owned.DomRoute (Tile.Construction.Family.OwnedAssembly.srcRoute
        (tri s b) final)
      (physicalSpell ((route s b)[k]).2) :=
  ⟨k, by rw [srcRoute_len]; omega, by rw [srcRoute_get s b final k hk]⟩

theorem typed_dom (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    Tile.Construction.Family.OwnedSource.DomRouteG (Tile.Construction.Family.OwnedSource.piece
        (tri s b)) ((route s b)[k]).2 :=
  ⟨k, hk, rfl⟩

theorem out_fresh (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k]).1 (outDir s b k) ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
        (route s b) k := by
  rw [nbr_out s b k hk]
  exact (outDir_spec s b k hk).2.1

theorem typed_nonexempt (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ¬ Tile.Construction.Family.OwnedSource.XRouteG (Tile.Construction.Family.OwnedSource.pieceOcc
        (tri s b) false)
      (Tile.Construction.Family.OwnedSource.piece (tri s b)) ((route s b)[k]).2 (outDir s b k) :=
  fun h => out_fresh s b k hk (h k hk rfl)

theorem src_nonexempt (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length)
    (d : Direction 3)
    (hfresh : nbr ((route s b)[k]).1 d ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
        (route s b) k) :
    ¬ Tile.Construction.Family.Owned.XRoute (Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b)
        final)
      (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final)
          (physicalSpell ((route s b)[k]).2) d := by
  intro h
  have hm := h k (by rw [srcRoute_len]; omega) (by rw [srcRoute_get s b final k hk])
  rw [srcRoute_get s b final k hk, occAt_eq s b final k (Nat.le_of_lt hk)] at hm
  exact hfresh hm

/-! ## Membership of framed station roles -/

theorem station_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  exact ⟨s, b, ((route s b)[k]).1, List.getElem_mem hk⟩

theorem frame_mem_U5 (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) :
    frameTile turn ((route s b)[k]).2 ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hin := in_face s b k hk
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hin
  exact Tile.Construction.Prefix.RouteOwnership.install_of_odd_face turn _
    (Tile.Construction.Family.OwnedSource.spell_mem_Sz (station_mem s b k hk)) (inDir s b k)
        (labelSpell l)
    (by simp [physicalSpell, hl])
    (Tile.Construction.Family.OwnedPresent.oddPresents s b _ _ (List.getElem_mem hk) _ l hl)

theorem frame_mem_star (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) :
    frameTile turn ((route s b)[k]).2 ∈ starInventory.stock :=
  old_mem_star _ (frame_mem_U5 turn s b k hk) (typed_frozen_not_E _ turn)

/-! ## The output fibre in the Z10B base, in U5, and in U* -/

theorem spell_face_inj {u v : PhysicalTile 3 Label} {d d' : Direction 3}
    (h : physicalSpell u d = physicalSpell v d') : u d = v d' :=
  Option.map_injective Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h

theorem frame_face_inj (turn : Fin 4) {x y : PhysicalTile 3 String} {d d' : Direction 3}
    (h : Tile.Construction.Frames.Frozen.tile turn x (turnJ turn d) =
        Tile.Construction.Frames.Frozen.tile turn y (turnJ turn d')) :
    x d = y d' := by
  rw [tile_face, tile_face] at h
  exact Option.map_injective (Tile.Construction.Frames.Frozen.label_injective turn) h

theorem base_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (y : PhysicalTile 3 String) (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : y (outDir s b k).opposite = physicalSpell ((route s b)[k]).2 (outDir s b k)) :
    y = physicalSpell ((route s b)[k + 1]).2 := by
  have hsome : (physicalSpell ((route s b)[k]).2 (outDir s b k)).isSome := by
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (out_face s b k hk)
    simp [physicalSpell, hl]
  have hown := Tile.Construction.Family.OwnedBaseRecv.baseOwned (tri s b) false ((route s b)[k]).2
    (typed_dom s b k hk) (outDir s b k) (typed_nonexempt s b k hk) y hy hf hsome
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hown
  have hz' : z ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
    rwa [Tile.Construction.Family.OwnedSource.SL_tileSet] at hz
  have heq := (out_fibre s b k hk z).mp ⟨hz', spell_face_inj hf⟩
  rw [heq]

theorem U5_out (turn : Fin 4) (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn (outDir s b k)).opposite =
      frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))) :
    x = frameTile turn ((route s b)[k + 1]).2 := by
  have hsome : (frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))).isSome := by
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (out_face s b k hk)
    rw [frameTile_face, hl]; rfl
  have hown := Tile.Construction.Prefix.RouteOwnership.route_owned turn (tri s b) false
    (physicalSpell ((route s b)[k]).2) (src_dom s b false k (Nat.lt_of_succ_lt hk))
    (outDir s b k) (src_nonexempt s b false k (Nat.lt_of_succ_lt hk) _ (out_fresh s b k hk))
    x hx hf hsome
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hown
  have hf' : y (outDir s b k).opposite = physicalSpell ((route s b)[k]).2 (outDir s b k) := by
    rw [← turnJ_opp] at hf
    exact frame_face_inj turn hf
  rw [base_out s b k hk y hy hf']
  rfl

theorem star_out (turn : Fin 4) (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn (outDir s b k)).opposite =
      frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))) :
    x = frameTile turn ((route s b)[k + 1]).2 := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · exact U5_out turn s b k hk x hold hf
  · exfalso
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (out_face s b k hk)
    have hlab : frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k)) =
        some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)) := by
      rw [frameTile_face, hl]; rfl
    exact N_no_label l turn _ (frame_mem_U5 turn s b k (Nat.lt_of_succ_lt hk)) _ hlab x hnew _
      (hf.trans hlab)

/-! ## Contacts of non-terminal roles -/

/-- A framed odd station role of some state, read bit and occurrence, with
its designated input direction. -/
def StationChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length),
    x = frameTile turn ((route s b)[k]).2 ∧ turnJ turn (inDir s b k) = d

theorem child_of_out (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k + 1 < (route s b).length) (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn (outDir s b k)).opposite =
      frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))) :
    StationChild turn x (turnJ turn (outDir s b k)).opposite :=
  ⟨s, b, k + 1, hk, star_out turn s b k hk x hx hf, turnJ_opp turn _⟩

theorem nonterminal_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k + 1 < (route s b).length) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn ((route s b)[k]).2) x e) :
    e = turnJ turn (inDir s b k) ∨ StationChild turn x e.opposite := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  have hd : ((route s b)[k]).2 d ≠ none := by
    intro h
    rw [frameTile_face, h] at hu
    cases hu
  rcases face_cases s b k hk d hd with rfl | rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (child_of_out turn s b k hk x hx (hv.trans hu.symm))
  · right
    have hk' : 4 + 1 < (route s (!b)).length := by
      have := len_gt s (!b); omega
    obtain ⟨htile, hout, _⟩ := en_other s b hk hk'
    have hf : x (turnJ turn (outDir s (!b) 4)).opposite =
        frameTile turn ((route s (!b))[4]).2 (turnJ turn (outDir s (!b) 4)) := by
      rw [htile, hout]
      exact hv.trans hu.symm
    have hc := child_of_out turn s (!b) 4 hk' x hx hf
    rwa [hout] at hc

/-! ## The terminal fork -/

theorem len_pos (s : State) (b : Bool) : 0 < (route s b).length := by
  have := len_gt s b; omega

theorem last_fresh (s : State) (b final : Bool) (k : ℕ) (p : Position 3)
    (hocc : p ∉ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
    (hroute : ∀ j (hj : j < (route s b).length), ((route s b)[j]).1 ≠ p) :
    p ∉ Tile.Construction.Family.OwnedSource.occAtG
        (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (route s b) k := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact hocc h
  · obtain ⟨m, hm, hmp⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hm)
    exact hroute j hj hmp

theorem route_avoids (s : State) (b final : Bool) (p : Position 3)
    (hp : p ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
    (hlu : p ≠ readerPos b .lu) :
    ∀ j (hj : j < (route s b).length), ((route s b)[j]).1 ≠ p := by
  intro j hj h
  cases j with
  | zero =>
      rw [route_zero s b hj] at h
      exact hlu h.symm
  | succ j => exact tail_avoids s b final (j + 1) hj (by omega) (h ▸ hp)

theorem fork_U5_zp (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn zp).opposite = frameTile turn (forkTile true s b) (turnJ turn zp)) :
    x = frameTile turn (readerTile true (step s b).2 false .lu) := by
  have hrl := route_last s b k hk hlast
  have hfresh : nbr ((route s b)[k]).1 zp ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
        (route s b) k := by
    rw [hrl]
    have h1 : nbr (pos 31 1 0) zp = pos 31 1 1 := by funext i; fin_cases i <;> rfl
    rw [h1]
    apply last_fresh s b false k _ (by cases b <;> decide)
    apply route_avoids s b true _ (by cases b <;> decide) (by cases b <;> decide)
  have hsome : (frameTile turn (forkTile true s b) (turnJ turn zp)).isSome := by
    rw [frameTile_face]; rfl
  have hdom := src_dom s b false k hk
  rw [hrl] at hdom
  have hnx := src_nonexempt s b false k hk zp hfresh
  rw [hrl] at hnx
  have hown := Tile.Construction.Prefix.RouteOwnership.route_owned turn (tri s b) false
    (physicalSpell (forkTile true s b)) hdom zp hnx x hx hf hsome
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hown
  have hf' : y zp.opposite = physicalSpell (forkTile true s b) zp := by
    rw [← turnJ_opp] at hf
    exact frame_face_inj turn hf
  have hmem : y ∈ incomingTiles Tile.Construction.Family.Owned.Sz
      (Tile.Construction.Family.OwnedSourceClosed.fkS (tri s b)) zp :=
    Tile.Construction.Family.OwnedSourceClosed.mem_inc.mpr ⟨hy, hf', by rfl⟩
  rw [Tile.Construction.Family.OwnedSourceClosed.inc_zp] at hmem
  rw [Finset.mem_singleton.mp hmem]
  rfl

theorem fork_mem_route (s : State) (b : Bool) :
    (pos 31 1 0, forkTile true s b) ∈ stationPiece true s b := by
  change _ ∈ route s b
  rw [route_split]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem dormant_headIn (s : State) (b : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Family.OwnedFrameZero.oddHeads
      (labelSpell (.resetStart true (resetKey (step s b).2))) := by
  have hmem := fork_mem_route s b
  exact Tile.Construction.Family.OwnedPresent.oddPresents s b _ _ hmem yp _ rfl

/-- The Z10B receivers of the fork's reset-start port: the working-reset head
when the successor is `done`, and nothing otherwise. -/
theorem base_yp (s : State) (b : Bool) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : y ym = some (labelSpell (.resetStart true (resetKey (step s b).2)))) :
    (step s b).2 = .done ∧ y = Tile.Construction.Prefix.WorkingReset.headTile := by
  by_cases hdone : (step s b).2 = .done
  · refine ⟨hdone, ?_⟩
    have hmem : y ∈ incomingTiles Tile.Construction.Family.Owned.Sz
        (Tile.Construction.Family.OwnedSourceClosed.fkS (tri s b)) yp :=
      Tile.Construction.Family.OwnedSourceClosed.mem_inc.mpr ⟨hy, hf, by rfl⟩
    rw [Tile.Construction.Family.OwnedSourceClosed.inc_yp (tri s b) hdone] at hmem
    exact Finset.mem_singleton.mp hmem
  · exfalso
    have hkey : resetKey (step s b).2 = .dormant (step s b).2 := by
      simp [resetKey, hdone]
    have hhead := dormant_headIn s b
    have hne : labelSpell (.resetStart true (resetKey (step s b).2)) ≠
        Tile.Construction.Prefix.WorkingReset.resetEntry := by
      rw [← Tile.Construction.Family.OwnedBaseRecv.spell_resetEntry, hkey]
      intro h
      cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h
    have hport : labelSpell (.resetStart true (resetKey (step s b).2)) ≠
        Tile.Construction.Labels.DRPString.portLabel := by
      rw [← Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]
      intro h
      cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h
    have n3 : ¬ Tile.Construction.Family.OwnedSourceClosed.Cls3
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_off h hhead
      · exact hport h
    have nW : ¬ Tile.Construction.Family.OwnedSourceClosed.ClsW
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact hne h
    have nS : ¬ Tile.Construction.Family.OwnedSourceClosed.ClsS
        (labelSpell (.resetStart true (resetKey (step s b).2))) := by
      rintro (h | h)
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_stem h hhead
      · exact Tile.Construction.Family.OwnedSourceClosed.not_headIn_of_off h hhead
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock] at hy
    rcases hy with hseed | hdrop | hcore
    · exact n3 (Tile.Construction.Family.OwnedSourceClosed.seed_cls y hseed _ _ hf)
    · exact n3 (Tile.Construction.Family.OwnedSourceClosed.drop_cls y hdrop _ _ hf)
    · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · obtain ⟨s', b', q, a, ha, rfl⟩ :=
          (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mp hodd
        obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp hf
        have hl' := Tile.Construction.Family.OwnedSpellInj.labelSpell_injective hls
        subst hl'
        have hmem : (q, a) ∈ Tile.Construction.Family.OwnedSource.piece (s', b', []) := ha
        rw [Tile.Construction.Family.OwnedSource.piece_eq] at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact Tile.Construction.Family.OwnedBaseRecv.xsT_noRes (s', b', []) _ hm ym _ hl true _
            rfl
        · rw [List.mem_singleton] at hm
          cases hm
          change forkTile true s' b' ym = some _ at hl
          rw [Tile.Construction.Family.OwnedSourceClosed.fork_ym] at hl
          cases hl
      · exact nW (Tile.Construction.Family.OwnedSourceClosed.reset_cls y hreset _ _ hf)
      · exact n3 (Tile.Construction.Family.OwnedSourceClosed.return_cls y hret _ _ hf)
      · exact nS (Tile.Construction.Family.OwnedSourceClosed.seal_cls y hseal _ _ hf)
      · exact nS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.station_off y hps _ _ hf))
      · exact nS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.reset_off y hpr _ _ hf))

theorem fork_U5_yp (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn yp).opposite = frameTile turn (forkTile true s b) (turnJ turn yp)) :
    (step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
        Tile.Construction.Prefix.WorkingReset.headTile := by
  have hrl := route_last s b k hk hlast
  have hfresh : nbr ((route s b)[k]).1 yp ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b true)
        (route s b) k := by
    rw [hrl]
    have h1 : nbr (pos 31 1 0) yp = pos 31 2 0 := by funext i; fin_cases i <;> rfl
    rw [h1]
    apply last_fresh s b true k _ (by cases b <;> decide)
    apply route_avoids s b false _ (by cases b <;> decide) (by cases b <;> decide)
  have hsome : (frameTile turn (forkTile true s b) (turnJ turn yp)).isSome := by
    rw [frameTile_face]; rfl
  have hdom := src_dom s b true k hk
  rw [hrl] at hdom
  have hnx := src_nonexempt s b true k hk yp hfresh
  rw [hrl] at hnx
  have hown := Tile.Construction.Prefix.RouteOwnership.route_owned turn (tri s b) true
    (physicalSpell (forkTile true s b)) hdom yp hnx x hx hf hsome
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hown
  have hf' : y yp.opposite = physicalSpell (forkTile true s b) yp := by
    rw [← turnJ_opp] at hf
    exact frame_face_inj turn hf
  obtain ⟨hdone, rfl⟩ := base_yp s b y hy hf'
  exact ⟨hdone, rfl⟩

theorem fork_mem_U5 (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length) :
    frameTile turn (forkTile true s b) ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h := frame_mem_U5 turn s b k hk
  rwa [route_last s b k hk hlast] at h

theorem fork_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn (forkTile true s b)) x e) :
    e = turnJ turn xm ∨ StationChild turn x e.opposite ∨
      ((step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile ∧
        e.opposite = turnJ turn ym) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  have hd : forkTile true s b d ≠ none := by
    intro h
    rw [frameTile_face, h] at hu
    cases hu
  have hf : x (turnJ turn d).opposite = frameTile turn (forkTile true s b) (turnJ turn d) :=
    hv.trans hu.symm
  rcases fork_faces s b d hd with rfl | rfl | rfl
  · exact Or.inl rfl
  · right; left
    rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
    · refine ⟨(step s b).2, false, 0, len_pos _ _, ?_, ?_⟩
      · rw [fork_U5_zp turn s b k hk hlast x hold hf, route_zero]
      · rw [← turnJ_opp]; rfl
    · exfalso
      have hlab : frameTile turn (forkTile true s b) (turnJ turn zp) =
          some (Tile.Construction.Frames.Frozen.label turn (labelSpell
              (.north (.lo true (step s b).2 3)))) := by
        rw [frameTile_face]; rfl
      exact N_no_label _ turn _ (fork_mem_U5 turn s b k hk hlast) _ hlab x hnew _ (hf.trans hlab)
  · right; right
    rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
    · obtain ⟨hdone, hxe⟩ := fork_U5_yp turn s b k hk hlast x hold hf
      exact ⟨hdone, hxe, by rw [← turnJ_opp]; rfl⟩
    · exfalso
      have hlab : frameTile turn (forkTile true s b) (turnJ turn yp) =
          some (Tile.Construction.Frames.Frozen.label turn
            (labelSpell (.resetStart true (resetKey (step s b).2)))) := by
        rw [frameTile_face]; rfl
      exact N_no_label _ turn _ (fork_mem_U5 turn s b k hk hlast) _ hlab x hnew _ (hf.trans hlab)

/-! ## The family law -/

/-- **Whole-U* outgoing law of every odd Q6SER station role.** Every positive
contact of a framed station role with a tile of the actual U* stock is on its
designated input, or with a framed station role whose designated input is the
opposite face, or (fork of a final station) with the framed working-reset
head on its `ym` input. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn ((route s b)[k]).2) x e) :
    e = turnJ turn (inDir s b k) ∨ StationChild turn x e.opposite ∨
      ((step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile ∧
        e.opposite = turnJ turn ym) := by
  by_cases hlast : k + 1 = (route s b).length
  · have hrl := route_last s b k hk hlast
    rw [hrl] at hpos
    rw [fork_input s b k hk hlast]
    exact fork_contact turn s b k hk hlast x e hx hpos
  · rcases nonterminal_contact turn s b k (by omega) x e hx hpos with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end

end Tile.Construction.Prefix.StationContact

#check Tile.Construction.Prefix.StationContact.positive_contact
#print axioms Tile.Construction.Prefix.StationContact.positive_contact
#print axioms Tile.Construction.Prefix.StationContact.star_out
#print axioms Tile.Construction.Prefix.StationContact.base_yp
