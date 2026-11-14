/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmPasses
import Tile.Section4.Round3.R5StarDeliveryScript
import Tile.Section4.Round3.R5StarFupLinks
import Tile.Section4.Round3.R5StarDeliveryGeometry
import Tile.Section4.Round3.R5StarProspectiveReceiver
import Tile.Section4.Round3.R5StarPredSeams
import Tile.Section4.Round3.R5StarNativeSeedGate

/-! # Terminal seam of a productive prospective outgoing arm

The actual last source tile is the full installed TDN11 gate. The arm
length, parity and landing frame come from its anchored canonical root.
No future receiver registration or occupancy is assumed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarArmHeadSeam

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Section4.Round3.R5StarOutgoingSource
  (SourcePiece NativeFrame WordVersion EntryRef OutExit plainTile)
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch (Root)
open Tile.Section4.Round3.R5StarOutgoingEnvelope
  (At Clause fr phi_last anchored_parity canonical_n)
open Tile.Section4.Round3.R5StarOutgoingLegs
  (segAt legAt len tdnOff)
open Tile.Section4.Round3.R5StarSourceSelection (SourceSelection)
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- Exactly the SOURCE route body's last six-face tile, with the actual
TDN.12 spelling and the actual outer frame; not the alternate routeN list. -/
private theorem tdn11_moves_last (w : WordVersion) (p : Bool) (j : Fin 4) :
    ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
      some (pos (-1) 18 (-7), R5NativeKeyData.tdnGate j p) := by
  obtain ⟨en, he, hc, ht⟩ := R5TdnRouteJ.gate_ent
  have hlast :
      ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
        some (pos (-1) 18 (-7),
          plainTile j
            (GlueLift.liftTile
              (R5TdnRouteJ.spellT ⟨11, by omega⟩ p) en.t)) := by
    simp only [SourcePiece.moves, R5TdnRouteJ.routeBody,
      List.getLast?_map]
    rw [R5StarPredSeams.getLast?_append_of _ _
      (R5StarPredSeams.getLast?_append_of _ _
        (by rw [List.getLast?_map, he]; rfl))]
    simp only [Option.map_some, R5TdnRouteJ.mvS, hc,
      R5TdnRouteJ.sh32_zero, add_zero]
    rfl
  have hsource :
      GlueLift.liftTile (R5TdnRouteJ.spellT ⟨11, by omega⟩ p) en.t =
        R5NativeKeyData.gateSource p := by
    rw [ht]
    change R5Lift1J.relabel (R5TdnRouteJ.spellT ⟨11, by omega⟩ p)
      (R5TdnRouteJ.roleTileL
        (.base (.head R5NativeKeyData.gateIdx))) =
      TdnStructuralRoute.shearedRoleTile ⟨11, by omega⟩ p
        (.base (.head R5NativeKeyData.gateIdx))
    exact R5TdnRouteJ.roleTileL_spell _ _ _
  rw [hsource] at hlast
  -- plainTile and frameTile are definitionally the same installed renderer.
  change ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
    some (pos (-1) 18 (-7),
      R5NativeKeyParams.frameTile j (R5NativeKeyData.gateSource p)) at hlast
  simpa only [R5NativeKeyParams.tdnGate_eq_frameTile] using hlast

/-- A last arm element whose expansion has a last move yields the last
move of the *literal* flatMap. Does not assume earlier pieces nonempty. -/
private theorem last_flatMap {α β : Type} (xs : List α) (F : α → List β)
    (a : α) (b : β) (ha : xs.getLast? = some a)
    (hb : (F a).getLast? = some b) :
    (xs.flatMap F).getLast? = some b := by
  have hn : xs ≠ [] := by
    intro h
    simp [h] at ha
  have hg : xs.getLast hn = a := by
    rw [List.getLast?_eq_some_getLast hn] at ha
    exact Option.some.inj ha
  have hs : xs.dropLast ++ [a] = xs := by
    simpa only [hg] using List.dropLast_concat_getLast hn
  rw [← hs, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getLast?_append, hb, Option.some_or]

/-- Placing by a NativeFrame changes the site, never the full tile. -/
private theorem last_placed (f : NativeFrame) (w : WordVersion) (p : Bool) :
    (R5StarDeliveryMoves.placed f
      ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        R5NativeKeyData.tdnGate f.turn p) := by
  simp only [R5StarDeliveryMoves.placed, List.getLast?_map,
    tdn11_moves_last, Option.map_some]

/-- Prospective version of o_parityOdd: the At invariant itself fixes p. -/
private theorem at_tdn11_even
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {ρ : Root} {bay : Fin 3} {s idx i : ℕ}
    {w : WordVersion} {p : Bool} {f : NativeFrame}
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode ρ)
    (hA : At code.tiles.length ρ bay s idx i
      (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).context f) :
    p = false := by
  obtain ⟨hidx, -, -, hbit, hcl⟩ := hA
  have hkind : (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).context.kind =
      .tdn ⟨11, by omega⟩ p := rfl
  rw [hkind] at hbit
  simp only [R5StarOutgoingParity.runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨-, -, hq, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with h | h | h <;>
        obtain ⟨-, ⟨q, hq⟩, -⟩ := h <;>
        rw [hkind] at hq <;> cases hq
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, -, ⟨q, hq⟩, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -⟩ := hcl
      rw [hctx] at hkind
      cases hkind
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, q, hq, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, q, hq, -⟩ := hcl
      rw [hkind] at hq
      simp only [R5StarOutgoingSource.RunKind.tdn.injEq, Fin.mk.injEq] at hq
      obtain ⟨h11, rfl⟩ := hq
      obtain ⟨hlast, -, -⟩ :=
        R5StarOutgoingLegs.tdn_leg code.tiles.length bay hidx hseg
      have hidx' : idx = len bay - 1 := by omega
      have hi : i = 11 - tdnOff bay := by omega
      rw [hidx', hi, phi_last,
        R5StarOutgoingParity.fanParity_eq ρ (anchored_parity ha),
        canonical_n hc] at hbit
      rw [hbit]
      have hk : FanStructuralWord.chainId bay ∈ ScaleR5.chains := by
        rcases R5StarOutgoingEnvelope.chainId_cases bay with h | h | h <;>
          simp [h, ScaleR5.chains]
      exact R5StarOutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk

private theorem vertical_frame_neighbor (f : NativeFrame) :
    Position.translate zm.step
      (f.place (pos (-1) 18 (-6))) =
        f.place (pos (-1) 18 (-7)) := by
  rcases f with ⟨origin, turn⟩
  unfold NativeFrame.place Position.translate
  funext d
  fin_cases turn <;> fin_cases d <;>
    simp [QT.rhoPow, QT.rho, QT.comp, QuarterTurn.rotatePosition,
      Direction.step, AxisSign.coefficient, pos, zm, Pi.single_apply,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- EXACT prospective terminal seam; the future fork is just metadata.
No proof that a future HEAD has already been placed is used. -/
theorem productive_arm_head_seam
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (R5StarHistory.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : R5StarAdm0.LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef)
    (hex : Nonempty
      (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity)))
    (y : Position 2) (side : Fin 4)
    (hedge : R5StarProspectiveReceiver.edge sel bay =
      R5ServiceInstallLayout.incoming y side) :
    R5StarFupLinks.Seam
      (R5StarArmPasses.armMoves sel.root bay fork)
      [R5StarDeliveryScript.headEntry code.tiles.length y side] := by
  let ρ := sel.root
  obtain ⟨s, hs, w, p, f, hlast, idx, i, hA⟩ :=
    R5StarArmPasses.arm_last sel.anchored sel.canonical bay fork hex
  have hp : p = false :=
    at_tdn11_even sel.anchored sel.canonical hA
  subst p
  let v : Position 3 := pos 0 17 (-7)
  let e' : Fin 4 := (R5StarProspectiveReceiver.edge sel bay).2

  -- At fixes the last leg, and the literal TDN pass is 11.
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  obtain ⟨hseg, hfr⟩ := R5StarReceiverGeometry.tdn_at hcl
  have hcl' := hcl
  rw [hseg] at hcl'
  obtain ⟨-, hoff, q, hkind, -⟩ := hcl'
  have hk : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := by
    exact (R5StarOutgoingSource.RunKind.tdn.inj hkind).1.symm
  have hi : ((i : ℕ) : ℤ) = (legAt code.tiles.length bay idx).hi := by
    rw [(R5StarOutgoingLegs.tdn_leg code.tiles.length bay hidx hseg).2.1]
    have hh := congrArg Fin.val hk
    simp only at hh
    omega
  have he : e'.val = (FanStructuralWord.chainId bay + s) % 4 := by
    change
      (R5ServiceInstallLayout.exitSide
        (CBPElbow.cbpFrameIndex ρ.side) bay).val = _
    rw [R5StarDeliveryGeometry.exitSide_eq, ← ρ.frame_eq,
      hs, Nat.add_comm, Nat.add_mod_mod]
  have hland :
      f.shift v = ⟨R5LaneR5.laneCell code.tiles.length
        (R5StarProspectiveReceiver.edge sel bay) 0, e'⟩ := by
    rw [hfr]
    unfold R5StarOutgoingEnvelope.fr v
    rw [hi]
    exact R5StarDeliveryGeometry.tdnFrameLanding
      code.tiles.length ρ.word.sender s bay hidx hseg e' he
  have hturn : f.turn = e' := by
    have ht := congrArg NativeFrame.turn hland
    simpa only [NativeFrame.shift] using ht

  -- The context below is prospective *metadata* only.
  let c := R5StarProspectiveReceiver.context sel bay fork fork 0
  have hcframe : c.firstFrame = f.shift v := by
    exact (R5StarProspectiveReceiver.context_frame sel bay fork fork 0).trans
      hland.symm
  have hrecv : c.receiver = y := by
    change R5ServiceInstallLayout.destination
      (R5StarProspectiveReceiver.edge sel bay) = y
    rw [hedge]
    exact (R5ServiceInstallLayout.destination_incoming y side).1
  have hcside : c.side = side := by
    change R5ServiceInstallLayout.receivingSide
      (R5StarProspectiveReceiver.edge sel bay) = side
    rw [hedge]
    exact (R5ServiceInstallLayout.destination_incoming y side).2
  have hheadpos :
      R5StarCaseNoHead.headSite code.tiles.length y side =
        f.place (pos (-1) 18 (-6)) := by
    let q : Position 3 := pos (-1) 1 1
    calc
      R5StarCaseNoHead.headSite code.tiles.length y side =
          c.place q := by
            change R5LaneR5.laneCell code.tiles.length
              (R5ServiceInstallLayout.incoming y side) q =
                R5LaneR5.laneCell code.tiles.length
                  (R5ServiceInstallLayout.incoming c.receiver c.side) q
            rw [hrecv, hcside]
      _ = c.firstFrame.place q :=
        (R5StarDeliveryGeometry.firstFrame_place c q).symm
      _ = (f.shift v).place q := by rw [hcframe]
      _ = f.place (pos (-1) 18 (-6)) := by
        rw [R5StarPredSeams.frame_shift_place]
        apply congrArg f.place
        funext d
        fin_cases d <;> rfl

  -- Last FULL source tile: this step uses roleTileL_spell, not gate_last on routeN.
  have hlastlocal :=
    tdn11_moves_last w false f.turn
  have hlastplaced :=
    last_placed f w false
  have hlastarm :
      (R5StarArmPasses.armMoves ρ bay fork).getLast? =
        some (f.place (pos (-1) 18 (-7)),
          R5NativeKeyData.tdnGate f.turn false) := by
    unfold R5StarArmPasses.armMoves
    apply last_flatMap (R5StarArmPasses.arm ρ bay fork)
      (fun z => R5StarDeliveryMoves.placed z.2 (z.1.moves z.2.turn))
      (SourcePiece.tdnRoute w ⟨11, by omega⟩ false, f)
    · exact hlast
    · exact hlastplaced

  -- Gate is adjacent to HEAD and the real two faces share nonblank loHead.
  obtain ⟨g, hg, hr⟩ :=
    R5StarNativeSeedGate.native_gate_odd_reader_port e'
  have hgate : R5NativeKeyData.tdnGate f.turn false zp = some g := by
    rw [hturn]
    exact hg
  have hreader :
      (R5StarCaseNoHead.headTile side) zm = some g := by
    have hs : e' = side + 2 := by
      dsimp only [e']
      rw [hedge]
      rfl
    change (FrozenFrames.tile (side + 2)
      (Q6StructuralSpelling.physicalSpell
        (Q6StructuralReader.readerTile true .head true .lu))) zm = some g
    rw [← hs]
    exact hr
  have hpos : Position.translate zm.step
      (R5StarCaseNoHead.headSite code.tiles.length y side) =
      f.place (pos (-1) 18 (-7)) := by
    rw [hheadpos]
    exact vertical_frame_neighbor f

  intro a b ha hb
  simp only [R5StarDeliveryScript.headEntry, List.head?_cons] at hb
  have hb' := Option.some.inj hb
  subst b
  rw [hlastarm] at ha
  have ha' := Option.some.inj ha
  subst a
  exact R5StarDeliveryLinks.sLink_of_port zm hpos g hreader hgate

end Tile.Section4.Round3.R5StarArmHeadSeam

#print axioms Tile.Section4.Round3.R5StarArmHeadSeam.productive_arm_head_seam
#check @Tile.Section4.Round3.R5StarArmHeadSeam.productive_arm_head_seam
