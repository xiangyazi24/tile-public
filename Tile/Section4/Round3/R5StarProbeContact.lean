/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProbeReceivers
import Tile.Section4.Round3.R5StarQ6SealReceivers

/-!
# Whole-U* outgoing contacts of every PROBE station and reset role, and of the seal launch

For every lane frame `j`, every typed PROBE station role `a` (`R5StarProbeStationFaces.TS`) and
every retained PROBE reset role `r`, every positive contact of the installed tile (`stile j a`,
`rtile j r`) with ANY tile of the actual repaired stock U* is

* on its designated input face (`turn j (inF a)`, `turn j (rIn r)`), or
* with an installed PROBE station role whose designated input is the opposite face
  (`StationChild`: the station decoder's next tile, the LU of the next station, or the LU of the
  head station after a reset launch), or
* with an installed retained reset role whose designated input is the opposite face
  (`ResetChild`: the next reset tile, or the tail entry after a fork's continue key), or
* (station law only) across the terminal reset port of the final decision fork
  (`a yp = resetStart p terminalKey`, the RACE55 handoff, `TerminalPort`).

`launch_child`: every U* receiver of a framed PROBE launch `lo[p,HEAD,3]` across `zp` is an
installed station LU with input the opposite face.  `seal_positive_contact`: **every positive
contact of a framed retained odd seal role is on its input, with the CHAIN role named by its
output wire (`R5StarQ6SealReceivers.ChainChild`), or with an installed PROBE station role whose
input is the opposite face** — the third branch of `positive_contact_internal` closed.

The U5 step is `R5StarProbeReceivers.station_recv`/`reset_recv`; the typed step is
`R5StarProbeStationFaces.typed_contact`, `R5StarProbeResetFaces.typed_contact` and the spelling
intersections `P5TProbeUnionGrammar.spell_eq_probe_cases`.  No stock, catalogue or state
enumeration; no new finite decision.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5StarProbeContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.Round3.P5TOwnPlatform (inst)
open Tile.Section4.Round3.P5TOwnFibre (turn turn_opp)
open Tile.Section4.Round3.Q6StructuralProbeReader (Label labelSpell physicalSpell)
open Tile.Section4.Round3.R5StarProbeStationFaces (TS inF face_cases typed_contact rs_face IsRS Out)
open Tile.Section4.Round3.R5StarProbeResetFaces (rIn sendFace)
open Tile.Section4.Round3.R5StarProbeReceivers (stile rtile ProbeAlt)
open Tile.Section4.Round3.R5StarProbeStationChain (NonTerm)
open Tile.Section4.Round3.P5TRouteReset (ne_opposite)
open Tile.Section4.Round3.Q6StructuralProbeResetLN (Role Port typedFaces)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-! ## 1. Children -/

/-- An installed PROBE station role whose designated input is the given face. -/
def StationChild (j : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ a ∈ TS, x = stile j a ∧ turn j (inF a) = d

/-- An installed retained (non-guard) PROBE reset role whose designated input is the given face. -/
def ResetChild (j : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : Role, Z10BStructuralProbe.keepReset r = true ∧ r ≠ .guard ∧ x = rtile j r ∧
    turn j (rIn r) = d

/-- The terminal reset port of the final decision fork, on the face `e`. -/
def TerminalPort (j : Fin 4) (a : PhysicalTile 3 Label) (e : Direction 3) : Prop :=
  ∃ p, a yp = some (.resetStart p .terminalKey) ∧ e = turn j yp

/-! ## 2. Small facts -/

theorem symm_opp (j : Fin 4) (d : Direction 3) :
    (turn j).symm (turn j d).opposite = d.opposite := by
  rw [← turn_opp, Equiv.symm_apply_apply]

theorem opp_ne (d : Direction 3) : d.opposite ≠ d := fun h => ne_opposite d h.symm

theorem yp_ne_ym : (yp : Direction 3) ≠ ym := by decide
theorem zp_ne_zm : (zp : Direction 3) ≠ zm := by decide

/-- A station face carrying a level-3 LO label is the input, or is `zp` (the fork's launch). -/
theorem lo3_cases {a : PhysicalTile 3 Label} (ha : a ∈ TS) {d : Direction 3} {p : Bool}
    {s : Q6StructuralProbeState.State} (h : a d = some (.north (.lo p s 3))) :
    d = inF a ∨ d = zp := by
  rcases face_cases ha h with ⟨hd, _⟩ | ⟨_, ⟨_, hr⟩ | ⟨hrs, _⟩⟩
  · exact Or.inl hd
  · right
    have hz : (zm : Direction 3) = d.opposite := hr
    rw [← Direction.opposite_opposite d, ← hz]
    rfl
  · exact hrs.elim

theorem lo_ne_rs {p q : Bool} {s : Q6StructuralProbeState.State} {k : Q6StructuralProbeReader.ResetKey} :
    (Label.north (.lo p s 3)) ≠ .resetStart q k := fun h => by cases h

theorem guard_none (d : Direction 3) : typedFaces .guard d = none := rfl

theorem ne_guard {r : Role} {d : Direction 3} {g : Port} (h : typedFaces r d = some g) :
    r ≠ .guard := by
  rintro rfl
  cases h

/-- A reset face carrying the launch is the input or `zp`. -/
theorem launch_cases (r : Role) {d : Direction 3} {q : Bool} (h : typedFaces r d = some (.launch q)) :
    d = zp := by
  rcases R5StarProbeResetFaces.face_cases r d _ h with hd | hd
  · rw [hd] at h
    exact absurd h (R5StarProbeResetFaces.in_ne_launch r q)
  · exact hd

/-! ## 3. Station receivers at a level-3 LO label on `zm` -/

/-- **Every U* receiver of a framed level-3 LO label across `zp`, with a U5 producer, is an
installed station role with input the opposite face.** -/
theorem lo3_child (j : Fin 4) (p : Bool) (s : Q6StructuralProbeState.State)
    (y0 : PhysicalTile 3 String) (hy0 : y0 ∈ P5SeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hy0l : y0 dy = some (FrozenFrames.label j (labelSpell (.north (.lo p s 3)))))
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hxD : x (turn j zp).opposite =
      some (FrozenFrames.label j (labelSpell (.north (.lo p s 3))))) :
    StationChild j x (turn j zp).opposite := by
  obtain ⟨y, rfl, hy, halt⟩ := R5StarProbeReceivers.station_recv j _ y0 hy0 dy hy0l _ x hx hxD
  rw [symm_opp] at hy halt
  rcases halt with hs | hr | ⟨hz, -⟩
  · obtain ⟨a, ha, rfl, had⟩ := R5StarProbeReceivers.station_pull hs hy
    rcases lo3_cases ha had with h | h
    · exact ⟨a, ha, rfl, by rw [← h, turn_opp]⟩
    · exact absurd h (by decide)
  · obtain ⟨r, -, rfl, g, hg, hsp⟩ := R5StarProbeReceivers.reset_pull hr hy
    rcases P5TProbeUnionGrammar.spell_eq_probe_cases g _ hsp with
      ⟨q, -, hl⟩ | ⟨q, -, hl⟩ | ⟨q, rfl, -⟩
    · exact absurd hl lo_ne_rs
    · exact absurd hl lo_ne_rs
    · exact absurd (launch_cases r hg) (by decide)
  · exact absurd hz (by decide)

/-! ## 4. The station law -/

/-- **Whole-U* outgoing law of every PROBE station role.** -/
theorem station_contact (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (stile j a) u e) :
    e = turn j (inF a) ∨ StationChild j u e.opposite ∨ ResetChild j u e.opposite ∨
      TerminalPort j a e := by
  obtain ⟨g, hxg, hug⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn j d := ⟨(turn j).symm e, by simp⟩
  cases had : a d with
  | none =>
      rw [R5StarProbeReceivers.stile_none j a d had] at hxg
      cases hxg
  | some l =>
    by_cases hnt : NonTerm l
    · have hxl := R5StarProbeReceivers.stile_face j a d l had hnt
      rw [hxl] at hxg
      cases hxg
      obtain ⟨y, rfl, hy, halt⟩ := R5StarProbeReceivers.station_recv j l (stile j a)
        (R5StarProbeReceivers.stile_mem_U5 j ha) _ hxl _ u hu hug
      rw [symm_opp] at hy halt
      rcases halt with hs | hr | ⟨hz, hlau⟩
      · obtain ⟨a', ha', rfl, had'⟩ := R5StarProbeReceivers.station_pull hs hy
        rcases typed_contact ha ha' had had' with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inl ⟨a', ha', rfl, by rw [← h, turn_opp]⟩)
      · obtain ⟨r, hk, rfl, g, hg, hsp⟩ := R5StarProbeReceivers.reset_pull hr hy
        rcases P5TProbeUnionGrammar.spell_eq_probe_cases g l hsp with
          ⟨q, rfl, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, rfl, rfl⟩
        · have hdy : d = yp := rs_face ha had trivial
          rcases R5StarProbeResetFaces.face_cases r _ _ hg with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨r, hk, ne_guard hg, rfl, by rw [← h, turn_opp]⟩))
          · exfalso
            change d.opposite = yp at h
            rw [hdy] at h
            exact absurd h (by decide)
        · exact absurd rfl (hnt q)
        · have hdz : d.opposite = zp := launch_cases r hg
          have hd : d = zm := by
            rw [← Direction.opposite_opposite d, hdz]; rfl
          rcases lo3_cases ha had with h | h
          · exact Or.inl (by rw [h])
          · rw [hd] at h; exact absurd h (by decide)
      · obtain ⟨p, rfl⟩ : ∃ p, l = .north (.lo p .head 3) := by
          rcases hlau with h | h
          · exact ⟨false, P5TSpellReflect.labelSpell_injective h⟩
          · exact ⟨true, P5TSpellReflect.labelSpell_injective h⟩
        have hd : d = zm := by
          rw [← Direction.opposite_opposite d, hz]; rfl
        rcases lo3_cases ha had with h | h
        · exact Or.inl (by rw [h])
        · rw [hd] at h; exact absurd h (by decide)
    · have hex : ∃ p, l = .resetStart p .terminalKey := by
        by_contra hn
        push_neg at hn
        exact hnt (fun q h => hn q h)
      obtain ⟨p, rfl⟩ := hex
      have hdy : d = yp := rs_face ha had trivial
      subst hdy
      exact Or.inr (Or.inr (Or.inr ⟨p, had, rfl⟩))

/-! ## 5. The reset law -/

/-- **Whole-U* outgoing law of every retained PROBE reset role.** -/
theorem reset_contact (j : Fin 4) (r : Role) (hk : Z10BStructuralProbe.keepReset r = true)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (rtile j r) u e) :
    e = turn j (rIn r) ∨ StationChild j u e.opposite ∨ ResetChild j u e.opposite := by
  obtain ⟨g0, hxg, hug⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn j d := ⟨(turn j).symm e, by simp⟩
  cases hgd : typedFaces r d with
  | none =>
      rw [R5StarProbeReceivers.rtile_none j r d hgd] at hxg
      cases hxg
  | some g =>
    have hxl := R5StarProbeReceivers.rtile_face j r d g hgd
    rw [hxl] at hxg
    cases hxg
    obtain ⟨y, rfl, hy, halt⟩ := R5StarProbeReceivers.reset_recv j g (rtile j r)
      (R5StarProbeReceivers.rtile_mem_U5 j hk) _ hxl _ u hu hug
    rw [symm_opp] at hy halt
    rcases halt with hs | hr | ⟨hz, hlau⟩
    · obtain ⟨a', ha', rfl, l, had', hsp⟩ := R5StarProbeReceivers.station_pull_port hs hy
      rcases P5TProbeUnionGrammar.spell_eq_probe_cases g l hsp with
        ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · have hdy : d.opposite = yp := rs_face ha' had' trivial
        rcases R5StarProbeResetFaces.face_cases r _ _ hgd with h | h
        · exact Or.inl (by rw [h])
        · exfalso
          change d = yp at h
          rw [h] at hdy
          exact absurd hdy (by decide)
      · have hdy : d.opposite = yp := rs_face ha' had' trivial
        rcases R5StarProbeResetFaces.face_cases r _ _ hgd with h | h
        · exact Or.inl (by rw [h])
        · exfalso
          change d = yp at h
          rw [h] at hdy
          exact absurd hdy (by decide)
      · have hdz : d = zp := launch_cases r hgd
        rcases lo3_cases ha' had' with h | h
        · exact Or.inr (Or.inl ⟨a', ha', rfl, by rw [← h, turn_opp]⟩)
        · rw [hdz] at h; exact absurd h (by decide)
    · obtain ⟨r', hk', rfl, g', hg', hsp⟩ := R5StarProbeReceivers.reset_pull hr hy
      have hgg := P5TSpellReflectReset.spell_injective hsp
      subst hgg
      rcases R5StarProbeResetFaces.typed_contact hgd hg' with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inr ⟨r', hk', ne_guard hg', rfl, by rw [← h, turn_opp]⟩)
    · have hd : d = zm := by
        rw [← Direction.opposite_opposite d, hz]; rfl
      have hg : ∃ q, g = .launch q := by
        obtain ⟨p, h⟩ : ∃ p, Q6StructuralProbeResetLN.spell g =
            labelSpell (.north (.lo p .head 3)) := by
          rcases hlau with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        rcases P5TProbeUnionGrammar.spell_eq_probe_cases g _ h with
          ⟨q, -, hl⟩ | ⟨q, -, hl⟩ | ⟨q, hq, -⟩
        · exact absurd hl lo_ne_rs
        · exact absurd hl lo_ne_rs
        · exact ⟨q, hq⟩
      obtain ⟨q, rfl⟩ := hg
      exact absurd ((launch_cases r hgd).symm.trans hd) (by decide)

/-! ## 6. The seal launch -/

open P5TRouteChainWire (W spellW launchS)
open P5TRouteChainTyped (ioT_cases spellTile TW sealInF sealOuts)
open P5TRouteChainReceiver (output_target node_eq_of_receiver_face)
open R5StarQ6SealReceivers (frameRole cr ChainChild)
open OwnedFrame (turnJ turnJ_opp tile_face)

/-- **Whole-U* outgoing law of every framed retained odd seal role.** Every positive contact is
on its designated input face, with the framed CHAIN role named by its output wire, or (the
launch on `zp`) with an installed PROBE station role whose input is the opposite face. -/
theorem seal_positive_contact (turn' : Fin 4) (r : Q6StructuralSealLN.Role)
    (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (frameRole turn' r) x e) :
    e = turnJ turn' (sealInF r) ∨ ChainChild turn' x e.opposite ∨
      StationChild turn' x e.opposite := by
  obtain ⟨g, hu, hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn' d := ⟨(turnJ turn').symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn' d).opposite = some (FrozenFrames.label turn' l) := hv
  have hH : DelayDepositQ6Foreign.Head l := by
    have hl2 := hl
    change (Q6StructuralSealLN.typedFaces r d).map Q6StructuralSealLN.spell = some l at hl2
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hl2
    exact DelayDepositQ6Foreign.seal_port_head p
  have hl' : spellTile (TW (cr r)) d = some l := by
    rw [← P5TRouteChainTyped.faces_eq]; exact hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl'
  rcases ioT_cases _ _ _ d w hw with ⟨hin, _⟩ | hout
  · exact Or.inl (by rw [hin]; rfl)
  · have hy : frameRole turn' r (turnJ turn' d) =
        some (FrozenFrames.label turn' (spellW w)) := by
      rw [frameRole, tile_face, hl]; rfl
    by_cases hL : w = .launch
    · subst hL
      right; right
      have hdz : d = zp :=
        (P5TOwnBase.seal_face _ ((Q6StructuralSealLN.mem_stock_iff _).mpr ⟨r, rfl⟩) d _ hl
          (P5TOwnClass.probe_headIn (.north (.lo false .head 3)))).1
      subst hdz
      exact lo3_child turn' false .head _ (R5StarQ6SealReceivers.frame_mem_U5 turn' r) _ hy
        x hx hf
    · right; left
      have hcls : P5TChainPrivateClass.ChainCls (spellW w) := by
        rcases P5TChainPrivateWire.wire_classification w with h | h | h
        · exact h
        · exact absurd h (R5StarQ6SealReceivers.out_ne_reset r hout)
        · exact absurd h hL
      obtain ⟨r', rfl, hr'⟩ := R5StarQ6SealReceivers.star_chain_recv turn' w hcls hH _
        (R5StarQ6SealReceivers.frame_mem_U5 turn' r) _ hy _ x hx hf
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hr'
      obtain ⟨q, hrecv, _, hdir⟩ := output_target hout
      have hq := node_eq_of_receiver_face (q' := .role r') hrecv (by rw [hdir]; exact hr')
      subst hq
      refine ⟨r', rfl, ?_⟩
      change P5TRouteChainTyped.inF r' = d.opposite at hdir
      rw [hdir, turnJ_opp]

end Tile.Section4.Round3.R5StarProbeContact

#print axioms Tile.Section4.Round3.R5StarProbeContact.lo3_child
#print axioms Tile.Section4.Round3.R5StarProbeContact.station_contact
#print axioms Tile.Section4.Round3.R5StarProbeContact.reset_contact
#print axioms Tile.Section4.Round3.R5StarProbeContact.seal_positive_contact
