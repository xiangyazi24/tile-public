/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Cube
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Labels.SenderOutputs
import Tile.Construction.Seed.MacroSeedProgram
import Tile.Construction.Seed.LaneVacant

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

namespace Tile.Construction.Head.Vacant

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Model.ServiceInstallLayout (destination exitSide incoming gX gY rotSide)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

/-! ## 1. The HEAD in its block -/

/-- The HEAD reader site of side `side` of `y` in the cube coordinates of `y`. -/
theorem head_at (n : ℕ) (y : Position 2) (side : Fin 4) :
    Tile.Construction.Progress.CaseNoHead.headSite n y side =
      Tile.Construction.Chain.RetentionCommit.at_ n
          (Tile.Construction.Encoding.GridLayout.slice.embed y)
          (rotSide (side + 2) (gX n, gY n, 1)) := by
  unfold Tile.Construction.Progress.CaseNoHead.headSite
  rw [Tile.Construction.Intake.Lane.laneCell_reader _ _ rfl rfl rfl,
      Tile.Construction.Model.ServiceInstallLayout.readerCell_eq_at]
  rw [show ((incoming y side).1, (incoming y side).2) = incoming y side from rfl,
    (Tile.Construction.Model.ServiceInstallLayout.destination_incoming y side).1]
  rfl

/-- The HEAD lies in the receiving strip of its face. -/
theorem head_strip (n : ℕ) (f : Fin 4) :
    Tile.Construction.Chain.RetentionCommit.InStrip (Tile.Construction.Model.Repr.halfScale n) f
        (rotSide f (gX n, gY n, 1)) := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hw := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  fin_cases f <;> simp only [Tile.Construction.Chain.RetentionCommit.InStrip, rotSide, gX,
                      gY] <;> rw [hH] <;> omega

/-- The HEAD is at depth `115` on every face. -/
theorem head_depth (n : ℕ) (f : Fin 4) :
    Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (rotSide f (gX n, gY n, 1)) = 115 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  fin_cases f <;> simp only [Tile.Construction.Native.RetentionNotch.depthOf, rotSide, gX,
                      gY] <;> rw [hH] <;> ring

/-- `at_` is injective on cube coordinates. -/
theorem at_inj (n : ℕ) {q q' : Position 3} {w w' : Tile.Construction.Model.Scale.Pt}
    (hw : Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
        w)
    (hw' : Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
        w')
    (h : Tile.Construction.Chain.RetentionCommit.at_ n q w =
        Tile.Construction.Chain.RetentionCommit.at_ n q' w') : q = q' ∧ w = w' := by
  have hq : q = q' := by
    rw [← Tile.Construction.Chain.RetentionCommit.blockIndex_at n q
        hw, ← Tile.Construction.Chain.RetentionCommit.blockIndex_at n q' hw', h]
  subst hq
  refine ⟨rfl, ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Tile.Construction.Chain.RetentionCommit.at_, Tile.Construction.Chain.RetentionHome.vec]
      at h0 h1 h2
  simp at h0 h1 h2
  obtain ⟨a, b, c⟩ := w
  obtain ⟨a', b', c'⟩ := w'
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-! ## 2. No TDN move at the HEAD -/

/-- The four local TDN station shapes avoid the LU cell `(-1, 18, -6)`. -/
theorem station_ne_head (p b : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        Prod.fst, ¬ (q 0 = -1 ∧ q 1 = 18 ∧ q 2 = -6) := by
  cases p <;> cases b <;> decide +kernel

/-- The route head block avoids the LU cell. -/
theorem routeHead_ne_head : ∀ c ∈ Tile.Construction.Passes.Tdn.RouteJ.eH.map
    Tile.Construction.Passes.Tdn.RouteJ.EntR.c, c ≠ (-1, 18, -6) := by
  decide +kernel

/-- **The TDM/TDN route body avoids the LU cell** `(-1, 18, -6)` (it ends at the gate). -/
theorem route_ne_head {L' : Type} [DecidableEq L']
    (M : Checker.FiniteSingletonTrace.PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
      Checker.FiniteSingletonTrace.PhysicalTile 3 L')
    (n : ℕ) (hn : 1 ≤ n) {m : Checker.FiniteSingletonTrace.PhysicalMove 3 L'}
    (hm : m ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M n) : ptOf m.1 ≠ (-1, 18, -6) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    have hg := (Tile.Construction.Passes.Tdn.RouteJ.geo_T _ (List.mem_map_of_mem hen)).1
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS,
        Tile.Construction.Transport.PieceBoxRoutes.ptOf_P, Prod.fst_add,
      Tile.Construction.Transport.PieceBoxRoutes.sh32_fst] at h1
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    omega
  rcases List.mem_append.mp hm with hm | hm
  · unfold Tile.Construction.Passes.Tdn.RouteJ.segG at hm
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    have hg := (Tile.Construction.Passes.Tdn.RouteJ.geo_S _ _ (List.mem_map_of_mem hen)).1
    intro h
    simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS,
        Tile.Construction.Transport.PieceBoxRoutes.ptOf_P] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q => q.2) h
    simp only [Prod.fst_add, Tile.Construction.Transport.PieceBoxRoutes.sh32_fst] at h1
    simp only [Prod.snd_add, Tile.Construction.Transport.PieceBoxRoutes.sh32_snd] at h2
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hx : en.c.1 ≤ 0 := by omega
    have := hg.2.2.1 hx
    rw [this] at h2
    simp at h2
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
    intro h
    simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS,
        Tile.Construction.Transport.PieceBoxRoutes.ptOf_P] at h
    have hc : en.c = (-1, 18, -6) := by
      rw [← h]
      show en.c = en.c + ((0 : ℤ), (0 : ℤ), (0 : ℤ))
      ext <;> simp
    exact routeHead_ne_head _ (List.mem_map_of_mem hen) hc

/-- **No TDN piece places a move at the LU cell** `(-1, 18, -6)`. -/
theorem tdn_piece_ne_head (piece : SourcePiece) {pass : Fin 12} {p : Bool}
    (hk : piece.context.kind = .tdn pass p) (hL : 1 ≤ piece.context.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ piece.moves j) :
    ptOf m.1 ≠ (-1, 18, -6) := by
  cases piece with
  | tdnStation word pass' p' c =>
      simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
          List.map_map] at hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq] at hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hbox := Tile.Construction.Transport.PieceBoxTD.tdnN_cells p' (word.bits[c.val]'c.isLt)
          q.1
        (List.mem_map_of_mem hq)
      have hno := station_ne_head p' (word.bits[c.val]'c.isLt) q.1 (List.mem_map_of_mem hq)
      intro h
      simp only [Function.comp, Tile.Construction.Passes.Delay.Cube.ptOf_translate,
        Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt,
            Tile.Construction.Passes.Lift.Lift1J.relabelMove] at h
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
theorem dirOf_eq_rot (f : Fin 4) : Tile.Construction.Chain.RetentionCommit.dirOf f =
    Tile.Construction.Model.Scale.rot (0, 1, 0) f.val := by
  fin_cases f <;> rfl

/-- The coordinates of a last-TDN-pass cell landing on the HEAD of the crossed face. -/
theorem tdn_coords (n : ℕ) (t : Fin 4) {s' : Tile.Construction.Chain.RetentionHome.Site} {i : ℤ}
    (hsite : (s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2))
    (u : Tile.Construction.Model.Scale.Pt)
    (hw : Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face t s')
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) t.val) =
      rotSide (Tile.Construction.Chain.RetentionCommit.face t s') (gX n, gY n, 1)) :
    u.1 = -1 ∧ u.2.2 = -6 := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (2 : ℤ) ≤ Lz n := by
    unfold Lz; exact_mod_cast Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  have hwid := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have i0 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[0] p = p :=
      fun _ => rfl
  have i1 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[1] p =
      Tile.Construction.Model.Scale.rot1 p := fun _ => rfl
  have i2 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[2] p =
      Tile.Construction.Model.Scale.rot1 (Tile.Construction.Model.Scale.rot1 p) := fun _ => rfl
  have i3 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[3] p =
      Tile.Construction.Model.Scale.rot1 (Tile.Construction.Model.Scale.rot1
          (Tile.Construction.Model.Scale.rot1 p)) := fun _ => rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  obtain ⟨a, b, c⟩ := u
  rw [← Tile.Construction.Model.ServiceInstallLayout.rot_eq_rotSide] at hw
  unfold Tile.Construction.Chain.RetentionCommit.recv at hw
  rw [dirOf_eq_rot] at hw
  unfold Tile.Construction.Chain.RetentionCommit.face at hw
  rw [Fin.val_add] at hw
  obtain ⟨_ | _ | _ | _ | k, ht⟩ := t
  rotate_left 4
  · omega
  all_goals rcases hsite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [i0, i1, i2, i3, v2, v3, Tile.Construction.Chain.RetentionCommit.faceIdx,
        Tile.Construction.Chain.RetentionHome.leg, Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1, gX, gY,
          Tile.Construction.Model.Scale.px, Fin.val_zero, Fin.val_one, Fin.isValue,
      Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.mk.injEq] at hw
    rw [hc] at hw
    simp only
    omega

/-- **A standard chain cell is never a HEAD of another block** unless it is a last-TDN-pass
cell at local `(-1, 18, -6)`. -/
theorem std_ne_head (n : ℕ) (B : Position 2) (s : ℕ)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
    (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) (y : Position 2) (side : Fin 4) (hy : y ≠ B)
    (heq : Tile.Construction.Chain.RetentionHome.place n
        (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u) =
      Tile.Construction.Progress.CaseNoHead.headSite n y side) :
    ∃ s' : Tile.Construction.Chain.RetentionHome.Site,
        Tile.Construction.Chain.CrossSplit.siteLeg n s' = l ∧
      ((s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2)) ∧
      u = (-1, 18, -6) := by
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hhead := head_strip n (side + 2)
  have hheadC := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' n) hhead
  rw [head_at, place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at] at heq
  have hcontra : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Model.Scale.rot
      (l.leg.place i u) (s % 4)) := by
    intro hin
    obtain ⟨hq, -⟩ := at_inj n hin hheadC heq
    exact hy (Tile.Construction.Model.ServiceInstallLayout.embed_injective hq).symm
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl' hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · exact absurd hin hcontra
  have hpl : l.leg.place i u = (Tile.Construction.Chain.RetentionHome.leg n s').place i u := by
    rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place]
  rw [hpl] at heq hcontra
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n ⟨s % 4, hsd⟩ s' i u h1 h2 hu
      hcontra
  rw [Tile.Construction.Chain.RetentionCommit.at_recv n _
      (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')] at heq
  obtain ⟨-, hw⟩ := at_inj n (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
    hheadC heq
  have hF : Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s' = side + 2 := by
    rw [hw] at hs
    exact Tile.Construction.Chain.RetentionCommit.strip_face_unique
        (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs hhead
  have hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
          (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) (s % 4))) := by
    rw [hw, hF, head_depth]; norm_num
  obtain ⟨hsite, hdep, -⟩ := Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n ⟨s % 4, hsd⟩
      s' i u h1 h2 hu hcontra hd
  have hy18 : u.2.1 = 18 := by
    have : Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        ⟨s % 4, hsd⟩ s')
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place
              i u) (s % 4))) = 115 := by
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
    {s' : Tile.Construction.Chain.RetentionHome.Site} (hs : s' = .c0tdn ∨ s' = .c1tdn ∨ s' = .c3tdn)
    (he : Tile.Construction.Chain.CrossSplit.siteLeg n s' = chainLegAt n bay idx) :
        segAt bay idx = .tdn := by
  rcases hs with rfl | rfl | rfl <;> legcases bay idx h <;>
    first | rfl | (simp [Tile.Construction.Chain.CrossSplit.siteLeg] at he)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **No occurrence of `O[ρ,bay]` is at the HEAD of another block.** -/
theorem o_ne_head {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x)
    (y : Position 2) (side : Fin 4) (hy : y ≠ ρ.word.sender) :
    x.position ≠ Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side := by
  intro heq
  obtain ⟨-, -, s, -, idx, i, hidx, -, hlen, -, hcl⟩ := h
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤
          (legAt code.tiles.length bay idx).hi →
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
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at heq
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
  have hheadB : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      x.position =
      Tile.Construction.Encoding.GridLayout.slice.embed y := by
    rw [heq]; exact Tile.Construction.Intake.DeliveryGeometry.head_cube y side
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
      have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hlen, hctx]
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hrl]; exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
      have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
        (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
      rw [hrl] at hbox
      have hF0 : run.entryFrame = legFrame code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
              (legAt code.tiles.length bay idx) 0 := by
        rw [hF]; unfold fr; simp
      have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run
          hF0 hdz
      have hGd : (run.generation : ℤ) ≤ Tile.Construction.Chain.Footprint.dlyLast
          code.tiles.length := by
        have := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
            code.tiles.length holen
        have hG' : (run.generation : ℤ) ≤
            (Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits : ℤ) := by
          exact_mod_cast hG
        exact hG'.trans (le_of_eq this)
      have hown : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          x.position =
          Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender := by
        rw [hpos, hfr, hframe, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
        apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
            (Nat.cast_nonneg _)
        · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
          have : (2 : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
            unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast two_le_L
                code.tiles.length
          omega
        · exact hbox
      rw [hown] at hheadB
      exact hy (Tile.Construction.Model.ServiceInstallLayout.embed_injective hheadB).symm

/-! ## 4. The seed has no HEAD -/

theorem resCol_x (b f : Bool) : ∀ c ∈ Tile.Construction.Seed.LaneVacant.resCol b f, -3 ≤ c.1 :=
  fun _ h => (Tile.Construction.Seed.LaneVacant.resCol_facts h).1.1

theorem resCol_head (b : Bool) : ((-1 : ℤ), (115 : ℤ), (1 : ℤ)) ∉
    Tile.Construction.Seed.LaneVacant.resCol b true :=
  fun h => (Tile.Construction.Seed.LaneVacant.resCol_facts h).2.2.2.2.2.2 ⟨rfl, rfl, rfl⟩

theorem resEnd_x : ∀ c ∈ Tile.Construction.Seed.LaneVacant.resEnd, -2 ≤ c.1 := by decide

/-- The reader `(-1, 115, 1)` is not a residue cell of a word of positive length. -/
theorem not_resCell (w : List Bool)
    (hw : 1 ≤ w.length) : ¬ Tile.Construction.Seed.LaneVacant.ResCell w (-1) 115 1 := by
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
    (simulator code hcode hseed).seed (Tile.Construction.Progress.CaseNoHead.headSite
        code.tiles.length y side) = none := by
  let D := Tile.Construction.Platform.Construction.codeData code hcode hseed 0 []
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  have hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n input.origin
      (input.mask hcode)
      (input.words hcode)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel
        code.tiles.length input.origin (input.mask hcode) (input.words hcode)
        Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel
        code.tiles.length input.origin (input.mask hcode) (input.words hcode)) := by
    simp only [D, input, Tile.Construction.Platform.Construction.codeData,
        Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
      Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
          Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
      Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram,
          Tile.Construction.Seed.MacroSeedValid.r5ValidProgram,
      Tile.Construction.Seed.MacroSeedProgram.r5Program,
          Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin]
  have hlen : ∀ k, (input.words hcode k).length = Tile.Construction.Model.Scale.wordLengthR5 D.n :=
    input.words_length hcode
  have hlay := Tile.Construction.Seed.MacroSeedProgram.seedLayout_r5 D hprog hlen
  have hres := Tile.Construction.Seed.MacroSeedProgram.neighbourResidue_r5 D hprog hlen
  have hS : (simulator code hcode hseed).seed = D.simulator.seedState.1 := by
    simp only [D, System.seedState, Tile.Construction.Tower.History.simulator,
        Tile.Construction.Platform.Construction.simulator]
  have hn : D.n = code.tiles.length := rfl
  rw [hS]
  by_contra hne
  obtain ⟨B, hB, r, hr, hp⟩ := hlay _ hne
  obtain ⟨hcube, hstrip⟩ := Tile.Construction.Chain.RetentionSeedLayout.seedBox_ok D.n hB hr
  rw [Tile.Construction.Chain.RetentionSeedLayout.at_local] at hp
  have hhead := head_strip code.tiles.length (side + 2)
  have hheadC := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' _) hhead
  rw [head_at] at hp hne
  obtain ⟨hq, hv⟩ := at_inj code.tiles.length hheadC hcube hp
  have hK : Tile.Construction.Chain.RetentionCommit.dirOf (side + 2) = B.K :=
      hstrip _ (by rw [← hv]; exact hhead)
  rw [← hK] at hq
  have h0 := head_strip code.tiles.length 0
  have hC0 := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' _) h0
  have hres' := hres (side + 2) (gX code.tiles.length, gY code.tiles.length, 1) hC0
    (by rw [← hq]; exact hne)
  obtain ⟨-, -, -, hdeep⟩ := hres'
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq code.tiles.length
  have hdep : gY code.tiles.length + Tile.Construction.Model.Repr.halfScale code.tiles.length =
      115 := by
    rw [hH]; simp only [gY]; ring
  have hux : gX code.tiles.length + 32 * Lz code.tiles.length + 17 = -1 := by
    simp only [gX]; ring
  simp only [hn] at hdeep
  rw [hdep, hux] at hdeep
  rcases hdeep with h | h
  · omega
  · refine not_resCell _ ?_ h
    rw [hlen]; have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L D.n; omega

/-! ## 5. `head_vacant` -/

/-- **HEAD-site vacancy.** At every Adm₀ certificate `(G, α)` the HEAD reader site of every side
of an undecoded block is vacant in `G`. -/
theorem head_vacant {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha)
        {y : Position 2}
    (hy : alpha.1 y = none) (side : Fin 4) :
    G.1 (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side) = none := by
  rcases hG : G.1 (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side) with
      _ | τ
  · rfl
  exfalso
  rcases Tile.Construction.Invariant.RootOwnership.final_seed_or_occurrence cert.history hG with
      hs | ⟨o, hpos, -⟩
  · rw [seed_ne_head] at hs; cases hs
  obtain ⟨tile, hown⟩ := cert.owner_decoded o
  have hne : (cert.ancestry.registration o).source.owner ≠ y := by
    intro h; rw [h, hy] at hown; cases hown
  have henv := Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    G cert.history cert.raw cert.ancestry cert.materials o
  have hnode := (cert.ancestry.registration o).node_eq
  rw [hpos] at henv
  rcases henv with hb | ⟨hout, -⟩
  · have hc := Tile.Construction.Intake.DeliveryGeometry.head_cube (code := code) y side
    unfold Tile.Construction.Progress.FiniteEnvelope.InCube at hc
    rw [hb] at hc
    exact hne (Tile.Construction.Model.ServiceInstallLayout.embed_injective hc)
  generalize hs : (cert.ancestry.registration o).source = src at hnode hout hne
  cases src with
  | outgoing x =>
      obtain ⟨ρ, bay, -, -, -, -, -, -, hFO⟩ := Tile.Construction.Labels.SenderOutputs.outgoing_O
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) cert.ancestry o x hs
      obtain ⟨b, -, hO, -⟩ := hFO
      have hO' := hO
      obtain ⟨-, -, s, -, idx, i, -, hsend, -⟩ := hO'
      have hxpos : x.position = (cert.history.placement o).position := congrArg Prod.fst hnode
      refine o_ne_head hO y side (fun h => hne ?_) (by rw [hxpos, hpos])
      show x.source.context.word.sender = y
      rw [hsend, h]
  | _ => simp [Tile.Construction.Invariant.RootOwnership.IsOutgoingSource] at hout

end Tile.Construction.Head.Vacant

#print axioms Tile.Construction.Head.Vacant.head_at
#print axioms Tile.Construction.Head.Vacant.head_strip
#print axioms Tile.Construction.Head.Vacant.head_depth
#print axioms Tile.Construction.Head.Vacant.at_inj
#print axioms Tile.Construction.Head.Vacant.station_ne_head
#print axioms Tile.Construction.Head.Vacant.route_ne_head
#print axioms Tile.Construction.Head.Vacant.tdn_piece_ne_head
#print axioms Tile.Construction.Head.Vacant.tdn_coords
#print axioms Tile.Construction.Head.Vacant.std_ne_head
#print axioms Tile.Construction.Head.Vacant.seg_of_tdnSite
#print axioms Tile.Construction.Head.Vacant.o_ne_head
#print axioms Tile.Construction.Head.Vacant.seed_ne_head
#print axioms Tile.Construction.Head.Vacant.head_vacant
