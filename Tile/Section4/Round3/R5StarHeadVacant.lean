/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmCube
import Tile.Section4.Round3.R5StarCleanRoot
import Tile.Section4.Round3.R5StarSenderOutputs
import Tile.Section4.Round3.MacroSeedR5Program
import Tile.Section4.Round3.R5SeedLaneVacant

/-!
# HEAD-site vacancy at an Adm₀ certificate (`head_vacant`)

`docs/r5-colored-one-step-proof.md` §5.3, review the source analysis §8.4: at every Adm₀ certificate
`(G, α)` and every undecoded block `y`, the HEAD reader site of every side of `y` is vacant in
`G`. An occupant would be

* a seed tile: the seed boxes of its own block stay at height `≤ -14`, and a face neighbour's
  seed cells at depth `≥ 113` are the P13 residue cells (`NeighbourResidue`), none of which is
  the reader `(−1, 115, 1)` (`seed_ne_head`);
* an occurrence with owner `b`: `b` is decoded (`owner_decoded`), so `b ≠ y`. The registration
  envelope puts a non-outgoing role in the cube of `b`, which is not the cube of `y`
  (`head_cube`). An outgoing role satisfies `O[ρ,bay]` (`outgoing_O`); its cell is in the sender
  cube or a transit cell in a receiving strip (`chain_split`, `strip_of_outside`). At the HEAD
  the strip is the HEAD's own face (`strip_face_unique`), at depth `115 ≥ 113`, so the cell is a
  last-TDN-pass cell at local `(−1, 18, −6)` (`notch_is_tdn12`, then the coordinates), which no
  TDN station or route move occupies (`tdn_piece_ne_head`: the route body ends at the gate
  `(−1, 18, −7)`, the LU cell `(−1, 18, −6)` is not part of it) — `o_ne_head`.

No stock, state or label enumeration: the literal checks are over the four local TDN station
shapes and the route head block.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadVacant

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarOutgoingEnvelope R5StarOutgoingLegs
open R5StarOutgoingSource (Occurrence RunContext SourcePiece NativeFrame)
open R5StarOutgoingSource.Dispatch (Root)
open R5ServiceInstallLayout (destination exitSide incoming gX gY rotSide)
open RetentionR5Home (Lz hz)
open R5StarOutgoingFrames (legFrame ptOf)

/-! ## 1. The HEAD in its block -/

/-- The HEAD reader site of side `side` of `y` in the cube coordinates of `y`. -/
theorem head_at (n : ℕ) (y : Position 2) (side : Fin 4) :
    R5StarCaseNoHead.headSite n y side =
      RetentionR5Commit.at_ n (Paper.GridLayout.slice.embed y) (rotSide (side + 2) (gX n, gY n, 1)) := by
  unfold R5StarCaseNoHead.headSite
  rw [R5LaneR5.laneCell_reader _ _ rfl rfl rfl, R5ServiceInstallLayout.readerCell_eq_at]
  rw [show ((incoming y side).1, (incoming y side).2) = incoming y side from rfl,
    (R5ServiceInstallLayout.destination_incoming y side).1]
  rfl

/-- The HEAD lies in the receiving strip of its face. -/
theorem head_strip (n : ℕ) (f : Fin 4) :
    RetentionR5Commit.InStrip (ReprR5.halfScale n) f (rotSide f (gX n, gY n, 1)) := by
  have hH := RetentionR5Home.halfScale_eq n
  have hw := RetentionR5Home.width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  fin_cases f <;> simp only [RetentionR5Commit.InStrip, rotSide, gX, gY] <;> rw [hH] <;> omega

/-- The HEAD is at depth `115` on every face. -/
theorem head_depth (n : ℕ) (f : Fin 4) :
    RetentionR5Notch.depthOf (ReprR5.halfScale n) f (rotSide f (gX n, gY n, 1)) = 115 := by
  have hH := RetentionR5Home.halfScale_eq n
  fin_cases f <;> simp only [RetentionR5Notch.depthOf, rotSide, gX, gY] <;> rw [hH] <;> ring

/-- `at_` is injective on cube coordinates. -/
theorem at_inj (n : ℕ) {q q' : Position 3} {w w' : ScaleR5.Pt}
    (hw : RetentionR5Commit.InCube (ReprR5.halfScale n) w)
    (hw' : RetentionR5Commit.InCube (ReprR5.halfScale n) w')
    (h : RetentionR5Commit.at_ n q w = RetentionR5Commit.at_ n q' w') : q = q' ∧ w = w' := by
  have hq : q = q' := by
    rw [← RetentionR5Commit.blockIndex_at n q hw, ← RetentionR5Commit.blockIndex_at n q' hw', h]
  subst hq
  refine ⟨rfl, ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [RetentionR5Commit.at_, RetentionR5Home.vec] at h0 h1 h2
  simp at h0 h1 h2
  obtain ⟨a, b, c⟩ := w
  obtain ⟨a', b', c'⟩ := w'
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-! ## 2. No TDN move at the HEAD -/

/-- The four local TDN station shapes avoid the LU cell `(-1, 18, -6)`. -/
theorem station_ne_head (p b : Bool) :
    ∀ q ∈ (R5TdnStructJ.stationN p b).map Prod.fst, ¬ (q 0 = -1 ∧ q 1 = 18 ∧ q 2 = -6) := by
  cases p <;> cases b <;> decide +kernel

/-- The route head block avoids the LU cell. -/
theorem routeHead_ne_head : ∀ c ∈ R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c, c ≠ (-1, 18, -6) := by
  decide +kernel

/-- **The TDM/TDN route body avoids the LU cell** `(-1, 18, -6)` (it ends at the gate). -/
theorem route_ne_head {L' : Type} [DecidableEq L']
    (M : Checker.FiniteSingletonTrace.PhysicalTile 3 R5Lift1RouteJ.LR →
      Checker.FiniteSingletonTrace.PhysicalTile 3 L')
    (n : ℕ) (hn : 1 ≤ n) {m : Checker.FiniteSingletonTrace.PhysicalMove 3 L'}
    (hm : m ∈ R5TdnRouteJ.routeBody M n) : ptOf m.1 ≠ (-1, 18, -6) := by
  unfold R5TdnRouteJ.routeBody at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    have hg := (R5TdnRouteJ.geo_T _ (List.mem_map_of_mem hen)).1
    intro h
    have h1 := congrArg Prod.fst h
    simp only [R5TdnRouteJ.mvS, R5StarPieceBoxRoutes.ptOf_P, Prod.fst_add,
      R5StarPieceBoxRoutes.sh32_fst] at h1
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    omega
  rcases List.mem_append.mp hm with hm | hm
  · unfold R5TdnRouteJ.segG at hm
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    have hg := (R5TdnRouteJ.geo_S _ _ (List.mem_map_of_mem hen)).1
    intro h
    simp only [R5TdnRouteJ.mvS, R5StarPieceBoxRoutes.ptOf_P] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q => q.2) h
    simp only [Prod.fst_add, R5StarPieceBoxRoutes.sh32_fst] at h1
    simp only [Prod.snd_add, R5StarPieceBoxRoutes.sh32_snd] at h2
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hx : en.c.1 ≤ 0 := by omega
    have := hg.2.2.1 hx
    rw [this] at h2
    simp at h2
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    intro h
    simp only [R5TdnRouteJ.mvS, R5StarPieceBoxRoutes.ptOf_P] at h
    have hc : en.c = (-1, 18, -6) := by
      rw [← h]
      show en.c = en.c + ((0 : ℤ), (0 : ℤ), (0 : ℤ))
      ext <;> simp
    exact routeHead_ne_head _ (List.mem_map_of_mem hen) hc

/-- **No TDN piece places a move at the LU cell** `(-1, 18, -6)`. -/
theorem tdn_piece_ne_head (piece : SourcePiece) {pass : Fin 12} {p : Bool}
    (hk : piece.context.kind = .tdn pass p) (hL : 1 ≤ piece.context.word.bits.length) (j : Fin 4)
    {m : R5StarOutgoingSource.StringMove} (hm : m ∈ piece.moves j) :
    ptOf m.1 ≠ (-1, 18, -6) := by
  cases piece with
  | tdnStation word pass' p' c =>
      simp only [SourcePiece.moves, R5StarOutgoingSource.shiftMoves, List.map_map] at hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      rw [R5TdnStructJ.srcStation_eq] at hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hbox := R5StarPieceBoxTD.tdnN_cells p' (word.bits[c.val]'c.isLt) q.1
        (List.mem_map_of_mem hq)
      have hno := station_ne_head p' (word.bits[c.val]'c.isLt) q.1 (List.mem_map_of_mem hq)
      intro h
      simp only [Function.comp, R5StarDelayCube.ptOf_translate,
        R5StarDispatchCube.columnOrigin_coords _ _ c.isLt, R5Lift1J.relabelMove] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Prod.mk.injEq] at h
      obtain ⟨h0, h1, h2⟩ := h
      have hc : (0 : ℤ) ≤ c.val := by positivity
      apply hno
      refine ⟨by omega, by omega, by omega⟩
  | tdnRoute word pass' p' =>
      simp only [SourcePiece.moves] at hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      have hL' : 1 ≤ word.bits.length := hL
      exact route_ne_head (m := m') _ word.bits.length hL' hm'
  | _ => simp [SourcePiece.context] at hk

/-! ## 3. A chain cell at the HEAD -/

/-- The face directions are the quarter turns of `(0, 1, 0)`. -/
theorem dirOf_eq_rot (f : Fin 4) : RetentionR5Commit.dirOf f = ScaleR5.rot (0, 1, 0) f.val := by
  fin_cases f <;> rfl

/-- The coordinates of a last-TDN-pass cell landing on the HEAD of the crossed face. -/
theorem tdn_coords (n : ℕ) (t : Fin 4) {s' : RetentionR5Home.Site} {i : ℤ}
    (hsite : (s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2))
    (u : ScaleR5.Pt)
    (hw : RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face t s')
        (ScaleR5.rot ((RetentionR5Home.leg n s').place i u) t.val) =
      rotSide (RetentionR5Commit.face t s') (gX n, gY n, 1)) :
    u.1 = -1 ∧ u.2.2 = -6 := by
  have hc := RetentionR5Home.scale_eq n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (2 : ℤ) ≤ Lz n := by
    unfold Lz; exact_mod_cast R5StarOutgoingEnvelope.two_le_L n
  have hwid := RetentionR5Home.width_lt_half n
  have i0 : ∀ p : ScaleR5.Pt, ScaleR5.rot1^[0] p = p := fun _ => rfl
  have i1 : ∀ p : ScaleR5.Pt, ScaleR5.rot1^[1] p = ScaleR5.rot1 p := fun _ => rfl
  have i2 : ∀ p : ScaleR5.Pt, ScaleR5.rot1^[2] p = ScaleR5.rot1 (ScaleR5.rot1 p) := fun _ => rfl
  have i3 : ∀ p : ScaleR5.Pt, ScaleR5.rot1^[3] p =
      ScaleR5.rot1 (ScaleR5.rot1 (ScaleR5.rot1 p)) := fun _ => rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  obtain ⟨a, b, c⟩ := u
  rw [← R5ServiceInstallLayout.rot_eq_rotSide] at hw
  unfold RetentionR5Commit.recv at hw
  rw [dirOf_eq_rot] at hw
  unfold RetentionR5Commit.face at hw
  rw [Fin.val_add] at hw
  obtain ⟨_ | _ | _ | _ | k, ht⟩ := t
  rotate_left 4
  · omega
  all_goals rcases hsite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [i0, i1, i2, i3, v2, v3, RetentionR5Commit.faceIdx, RetentionR5Home.leg, RetentionR5Home.Leg.place,
      ScaleR5.rot, ScaleR5.rot1, gX, gY, ScaleR5.px, Fin.val_zero, Fin.val_one, Fin.isValue,
      Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.mk.injEq] at hw
    rw [hc] at hw
    simp only
    omega

/-- **A standard chain cell is never a HEAD of another block** unless it is a last-TDN-pass
cell at local `(-1, 18, -6)`. -/
theorem std_ne_head (n : ℕ) (B : Position 2) (s : ℕ) {l : R5ChainFootprint.ChainLeg}
    (hl' : l ∈ R5ChainFootprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
    (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : ScaleR5.Pt}
    (hu : R5ChainFootprint.stdBox n u) (y : Position 2) (side : Fin 4) (hy : y ≠ B)
    (heq : RetentionR5Home.place n (Paper.GridLayout.slice.embed B) s (l.leg.place i u) =
      R5StarCaseNoHead.headSite n y side) :
    ∃ s' : RetentionR5Home.Site, R5ChainCrossSplit.siteLeg n s' = l ∧
      ((s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2)) ∧
      u = (-1, 18, -6) := by
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hhead := head_strip n (side + 2)
  have hheadC := RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hhead
  rw [head_at, place_mod, RetentionR5Commit.place_eq_at] at heq
  have hcontra : ¬ RetentionR5Commit.InCube (ReprR5.halfScale n) (ScaleR5.rot (l.leg.place i u) (s % 4)) := by
    intro hin
    obtain ⟨hq, -⟩ := at_inj n hin hheadC heq
    exact hy (R5ServiceInstallLayout.embed_injective hq).symm
  rcases R5ChainCrossSplit.chain_split n ⟨s % 4, hsd⟩ hl' hlo hhi (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · exact absurd hin hcontra
  have hpl : l.leg.place i u = (RetentionR5Home.leg n s').place i u := by
    rw [← hs', R5ChainCrossSplit.siteLeg_place]
  rw [hpl] at heq hcontra
  have hs := RetentionR5Commit.strip_of_outside n ⟨s % 4, hsd⟩ s' i u h1 h2 hu hcontra
  rw [RetentionR5Commit.at_recv n _ (RetentionR5Commit.face ⟨s % 4, hsd⟩ s')] at heq
  obtain ⟨-, hw⟩ := at_inj n (RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hs)
    hheadC heq
  have hF : RetentionR5Commit.face ⟨s % 4, hsd⟩ s' = side + 2 := by
    rw [hw] at hs
    exact RetentionR5Commit.strip_face_unique (RetentionR5Commit.half_ge' n) hs hhead
  have hd : 113 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale n)
      (RetentionR5Commit.face ⟨s % 4, hsd⟩ s')
      (RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face ⟨s % 4, hsd⟩ s')
        (ScaleR5.rot ((RetentionR5Home.leg n s').place i u) (s % 4))) := by
    rw [hw, hF, head_depth]; norm_num
  obtain ⟨hsite, hdep, -⟩ := RetentionR5Notch.notch_is_tdn12 n ⟨s % 4, hsd⟩ s' i u h1 h2 hu hcontra hd
  have hy18 : u.2.1 = 18 := by
    have : RetentionR5Notch.depthOf (ReprR5.halfScale n) (RetentionR5Commit.face ⟨s % 4, hsd⟩ s')
        (RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face ⟨s % 4, hsd⟩ s')
          (ScaleR5.rot ((RetentionR5Home.leg n s').place i u) (s % 4))) = 115 := by
      rw [hw, hF, head_depth]
    rw [this] at hdep; omega
  have hw' := hw
  rw [← hF] at hw'
  obtain ⟨hx, hz⟩ := tdn_coords n ⟨s % 4, hsd⟩ hsite u hw'
  refine ⟨s', hs', hsite, ?_⟩
  obtain ⟨a, b, c⟩ := u
  simp only at hx hy18 hz
  rw [hx, hy18, hz]

/-- The TDN crossing sites are the legs of the TDN segments. -/
theorem seg_of_tdnSite (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    {s' : RetentionR5Home.Site} (hs : s' = .c0tdn ∨ s' = .c1tdn ∨ s' = .c3tdn)
    (he : R5ChainCrossSplit.siteLeg n s' = chainLegAt n bay idx) : segAt bay idx = .tdn := by
  rcases hs with rfl | rfl | rfl <;> legcases bay idx h <;>
    first | rfl | (simp [R5ChainCrossSplit.siteLeg] at he)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **No occurrence of `O[ρ,bay]` is at the HEAD of another block.** -/
theorem o_ne_head {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x)
    (y : Position 2) (side : Fin 4) (hy : y ≠ ρ.word.sender) :
    x.position ≠ R5StarCaseNoHead.headSite code.tiles.length y side := by
  intro heq
  obtain ⟨-, -, s, -, idx, i, hidx, -, hlen, -, hcl⟩ := h
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤ (legAt code.tiles.length bay idx).hi →
      False := by
    intro hd hfr hhi
    have hk : ∀ run, x.source.context.kind ≠ .delay run := by
      intro run hrun
      have hcl' := hcl
      cases hseg : segAt bay idx with
      | dly j => exact hd j hseg
      | out => rw [hseg] at hcl'; rw [hcl'.2.2.1] at hrun; cases hrun
      | lift =>
          rw [hseg] at hcl'
          rcases hcl'.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
            rw [hp] at hrun <;> cases hrun
      | trv j => rw [hseg] at hcl'; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdm j => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdn => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
    have hbox := std_piece_box x.source hk hL1 x.frame.turn hm
    rw [hlen] at hbox
    rw [hpos, hfr] at heq
    unfold fr at heq
    rw [R5StarOutgoingFrames.legFrame_place] at heq
    obtain ⟨s', hs', hsite, hu⟩ := std_ne_head code.tiles.length ρ.word.sender s
      (chainLegAt_mem code.tiles.length bay hidx) (kind_std code.tiles.length bay hidx hd)
      (by show (legAt code.tiles.length bay idx).lo ≤ _
          rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _) hhi hbox y side hy heq
    have hseg := seg_of_tdnSite code.tiles.length bay hidx
      (by rcases hsite with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) hs'
    have hcl' := hcl
    rw [hseg] at hcl'
    obtain ⟨-, h3, p, hp, -⟩ := hcl'
    exact tdn_piece_ne_head x.source hp hL1 x.frame.turn hm hu
  have hheadB : Blocks.blockIndex (ReprR5.blockScale code.tiles.length) x.position =
      Paper.GridLayout.slice.embed y := by
    rw [heq]; exact R5StarDeliveryGeometry.head_cube y side
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := out_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
      rw [hseg] at hcl
      obtain ⟨hfr, hc3⟩ := hcl
      obtain ⟨-, hhi, -⟩ := lift_leg code.tiles.length bay hidx hseg
      refine hstd (not_dly_lift hseg) hfr ?_
      rw [hhi]
      rcases hc3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hiV, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := trv_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hiV)
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hi3, -⟩ := hcl
      obtain ⟨hhi, -⟩ := tdm_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨hfr, hoff, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := tdn_leg code.tiles.length bay hidx hseg
      refine hstd (fun j h => by rw [hseg] at h; cases h) hfr ?_
      rw [hhi]; omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, hF, hg, -, hw, hG⟩ := hcl
      obtain ⟨-, hdz, hmem⟩ := dly_leg code.tiles.length bay hidx hseg
      have hk : x.source.context.kind = .delay run := by rw [hctx]
      have hrl : run.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
        rw [← hlen, hctx]
      have holen : run.original.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
        rw [← hrl]; exact (DelayStructuralWord.stageRow_length _ _).symm
      have hbox := R5StarDelayCube.delay_moves_box x.source run hk
        (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
      rw [hrl] at hbox
      have hF0 : run.entryFrame = legFrame code.tiles.length
          (Paper.GridLayout.slice.embed ρ.word.sender) s (legAt code.tiles.length bay idx) 0 := by
        rw [hF]; unfold fr; simp
      have hframe := R5StarOutgoingFrames.delay_frame code.tiles.length run hF0 hdz
      have hGd : (run.generation : ℤ) ≤ R5ChainFootprint.dlyLast code.tiles.length := by
        have := R5ChainDelayBox.lastPass_eq_dlyLast (w := run.original.bits) code.tiles.length holen
        have hG' : (run.generation : ℤ) ≤
            (R5StarDelayGeneration.lastGeneration run.original.bits : ℤ) := by
          exact_mod_cast hG
        exact hG'.trans (le_of_eq this)
      have hown : Blocks.blockIndex (ReprR5.blockScale code.tiles.length) x.position =
          Paper.GridLayout.slice.embed ρ.word.sender := by
        rw [hpos, hfr, hframe, R5StarOutgoingFrames.legFrame_place]
        apply R5StarDelayCube.delay_leg_cube code.tiles.length _ s hmem (Nat.cast_nonneg _)
        · unfold R5ChainFootprint.dlyLast at hGd
          have : (2 : ℤ) ≤ RetentionR5Home.Lz code.tiles.length := by
            unfold RetentionR5Home.Lz; exact_mod_cast two_le_L code.tiles.length
          omega
        · exact hbox
      rw [hown] at hheadB
      exact hy (R5ServiceInstallLayout.embed_injective hheadB).symm

/-! ## 4. The seed has no HEAD -/

theorem resCol_x (b f : Bool) : ∀ c ∈ R5SeedLaneVacant.resCol b f, -3 ≤ c.1 := by
  cases b <;> cases f <;> decide

theorem resCol_head (b : Bool) : ((-1 : ℤ), (115 : ℤ), (1 : ℤ)) ∉ R5SeedLaneVacant.resCol b true := by
  cases b <;> decide

theorem resEnd_x : ∀ c ∈ R5SeedLaneVacant.resEnd, -2 ≤ c.1 := by decide

/-- The reader `(-1, 115, 1)` is not a residue cell of a word of positive length. -/
theorem not_resCell (w : List Bool) (hw : 1 ≤ w.length) : ¬ R5SeedLaneVacant.ResCell w (-1) 115 1 := by
  rintro (⟨j, hj, hm⟩ | hm)
  · have hx := resCol_x _ _ _ hm
    simp only at hx
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [decide_true] at hm
    exact resCol_head _ (by simpa using hm)
  · have hx := resEnd_x _ hm
    simp only at hx
    have : (1 : ℤ) ≤ w.length := by exact_mod_cast hw
    omega

/-- **The seed places no tile on any HEAD site.** -/
theorem seed_ne_head (y : Position 2) (side : Fin 4) :
    (simulator code hcode hseed).seed (R5StarCaseNoHead.headSite code.tiles.length y side) = none := by
  let D := R5StarConstruction.codeData code hcode hseed 0 []
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  have hprog : D.program.seed = MacroSeedR5Program.r5SeedList D.n input.origin (input.mask hcode)
      (input.words hcode)
      (MacroSeedR5Valid.r5Tid R5StarPlatform.tileIndex R5SeedInventory.runtimeLabel
        code.tiles.length input.origin (input.mask hcode) (input.words hcode)
        MacroSeedR5Program.centreRel)
      (MacroSeedR5Valid.r5Tid R5StarPlatform.tileIndex R5SeedInventory.runtimeLabel
        code.tiles.length input.origin (input.mask hcode) (input.words hcode)) := rfl
  have hlen : ∀ k, (input.words hcode k).length = ScaleR5.wordLengthR5 D.n :=
    input.words_length hcode
  have hlay := MacroSeedR5Program.seedLayout_r5 D hprog hlen
  have hres := MacroSeedR5Program.neighbourResidue_r5 D hprog hlen
  have hS : (simulator code hcode hseed).seed = D.simulator.seedState.1 := rfl
  have hn : D.n = code.tiles.length := rfl
  rw [hS]
  by_contra hne
  obtain ⟨B, hB, r, hr, hp⟩ := hlay _ hne
  obtain ⟨hcube, hstrip⟩ := RetentionR5SeedLayout.seedBox_ok D.n hB hr
  rw [RetentionR5SeedLayout.at_local] at hp
  have hhead := head_strip code.tiles.length (side + 2)
  have hheadC := RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' _) hhead
  rw [head_at] at hp hne
  obtain ⟨hq, hv⟩ := at_inj code.tiles.length hheadC hcube hp
  have hK : RetentionR5Commit.dirOf (side + 2) = B.K := hstrip _ (by rw [← hv]; exact hhead)
  rw [← hK] at hq
  have h0 := head_strip code.tiles.length 0
  have hC0 := RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' _) h0
  have hres' := hres (side + 2) (gX code.tiles.length, gY code.tiles.length, 1) hC0
    (by rw [← hq]; exact hne)
  obtain ⟨-, -, -, hdeep⟩ := hres'
  have hH := RetentionR5Home.halfScale_eq code.tiles.length
  have hdep : gY code.tiles.length + ReprR5.halfScale code.tiles.length = 115 := by
    rw [hH]; simp only [gY]; ring
  have hux : gX code.tiles.length + 32 * Lz code.tiles.length + 17 = -1 := by
    simp only [gX]; ring
  simp only [hn] at hdeep
  rw [hdep, hux] at hdeep
  rcases hdeep with h | h
  · omega
  · refine not_resCell _ ?_ h
    rw [hlen]; have := R5StarOutgoingEnvelope.two_le_L D.n; omega

/-! ## 5. `head_vacant` -/

/-- **HEAD-site vacancy.** At every Adm₀ certificate `(G, α)` the HEAD reader site of every side
of an undecoded block is vacant in `G`. -/
theorem head_vacant {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : R5StarAdm0.LineageCertificate code hcode hseed G alpha) {y : Position 2}
    (hy : alpha.1 y = none) (side : Fin 4) :
    G.1 (R5StarCaseNoHead.headSite code.tiles.length y side) = none := by
  rcases hG : G.1 (R5StarCaseNoHead.headSite code.tiles.length y side) with _ | τ
  · rfl
  exfalso
  rcases R5StarRootOwnership.final_seed_or_occurrence cert.history hG with hs | ⟨o, hpos, -⟩
  · rw [seed_ne_head] at hs; cases hs
  obtain ⟨tile, hown⟩ := cert.owner_decoded o
  have hne : (cert.ancestry.registration o).source.owner ≠ y := by
    intro h; rw [h, hy] at hown; cases hown
  have henv := R5StarOutgoingEnvelope.registrationEnvelope_of_roots
    (R5StarSenderPrime.rootsCanonical (R5StarCleanRoot.chainFacts code hcode hseed))
    G cert.history cert.raw cert.ancestry cert.materials o
  have hnode := (cert.ancestry.registration o).node_eq
  rw [hpos] at henv
  rcases henv with hb | ⟨hout, -⟩
  · have hc := R5StarDeliveryGeometry.head_cube (code := code) y side
    unfold R5StarFiniteEnvelope.InCube at hc
    rw [hb] at hc
    exact hne (R5ServiceInstallLayout.embed_injective hc)
  generalize hs : (cert.ancestry.registration o).source = src at hnode hout hne
  cases src with
  | outgoing x =>
      obtain ⟨ρ, bay, -, -, -, -, -, -, hFO⟩ := R5StarSenderOutputs.outgoing_O
        (R5StarCleanRoot.chainFacts code hcode hseed) cert.ancestry o x hs
      obtain ⟨b, -, hO, -⟩ := hFO
      have hO' := hO
      obtain ⟨-, -, s, -, idx, i, -, hsend, -⟩ := hO'
      have hxpos : x.position = (cert.history.placement o).position := congrArg Prod.fst hnode
      refine o_ne_head hO y side (fun h => hne ?_) (by rw [hxpos, hpos])
      show x.source.context.word.sender = y
      rw [hsend, h]
  | _ => simp [R5StarRootOwnership.IsOutgoingSource] at hout

end Tile.Section4.Round3.R5StarHeadVacant

#print axioms Tile.Section4.Round3.R5StarHeadVacant.head_at
#print axioms Tile.Section4.Round3.R5StarHeadVacant.head_strip
#print axioms Tile.Section4.Round3.R5StarHeadVacant.head_depth
#print axioms Tile.Section4.Round3.R5StarHeadVacant.at_inj
#print axioms Tile.Section4.Round3.R5StarHeadVacant.station_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.route_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.tdn_piece_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.tdn_coords
#print axioms Tile.Section4.Round3.R5StarHeadVacant.std_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.seg_of_tdnSite
#print axioms Tile.Section4.Round3.R5StarHeadVacant.o_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.seed_ne_head
#print axioms Tile.Section4.Round3.R5StarHeadVacant.head_vacant
