/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveryOwnReceiverApart
import Tile.Section4.Round3.R5StarArmGeometry
import Tile.Section4.Round3.IntakeOutHeight

/-! # The outgoing arm misses every receiver role of its sender

`docs/r5-m3-proof.md` §7.2 (same-owner intake versus `Oₓᵧ`, P16 height split).

* `o_home_high`: an occurrence of `O[ρ,bay]` inside the sender cube is the centred point of a
  vector of height `≥ 13`. Standard legs: `IntakeOutHeight.chain_home_high` on the
  standard pass box; repaired DELAY legs: base heights `63, 42, 21, 21` and local height `≥ -8`.
* `roleLane_z`: every receiver role of any context is a lane point of height `≤ 11` (CHAIN
  templates, low bodies, Q6 cells, C′/D′ cells).
* **`arm_ne_role`**: no arm move of a root of sender `x` sits on a receiver role of any context
  with receiver `x`. Inside the cube by height; across the exit face by the cube of the role.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmOwnReceiverApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarSource R5StarOutgoingEnvelope R5StarOutgoingLegs
open R5StarOutgoingSource (Occurrence RunContext SourcePiece NativeFrame EntryRef)
open R5StarOutgoingSource.Dispatch (Root)
open R5ServiceInstallLayout (destination exitSide opp rotSide gX gY)
open R5StarOutgoingFrames (legFrame ptOf)
open R5StarDeliveryOwnReceiverApart (RoleLane role_lane)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Heights -/

theorem rot_z (v : ScaleR5.Pt) (s : ℕ) : (ScaleR5.rot v s).2.2 = v.2.2 := by
  unfold ScaleR5.rot
  have h : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize s % 4 = k at h
  interval_cases k <;> simp [ScaleR5.rot1]

theorem rotSide_z (k : Fin 4) (v : ScaleR5.Pt) : (rotSide k v).2.2 = v.2.2 := by
  fin_cases k <;> rfl

/-- Repaired DELAY cells are at height `≥ 13`. -/
theorem delay_high (n : ℕ) {ℓ : RetentionR5Home.Leg} (hℓ : ℓ ∈ R5StarDelayCube.delayLegs n)
    (g : ℤ) {u : ScaleR5.Pt} (hu : R5StarDelayCube.dlyBoxR n u) :
    13 ≤ (ℓ.place g u).2.2 := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨-, -, -, -, h5, -⟩ := hu
  simp only at h5
  simp only [R5StarDelayCube.delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp only [RetentionR5Home.Leg.place, rot_z, R5ChainFootprint.T31, R5ChainFootprint.T32] <;>
    omega

/-- **An arm occurrence in the sender cube has height `≥ 13` there.** -/
theorem o_home_high {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x)
    (hin : R5StarFiniteEnvelope.InCube code ρ.word.sender x.position) :
    ∃ w : ScaleR5.Pt, 13 ≤ w.2.2 ∧
      x.position = RetentionR5Commit.at_ code.tiles.length
        (Paper.GridLayout.slice.embed ρ.word.sender) w := by
  obtain ⟨-, -, s, -, idx, i, hidx, -, hlen, -, hcl⟩ := h
  unfold R5StarFiniteEnvelope.InCube at hin
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  rw [hpos] at hin ⊢
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤ (legAt code.tiles.length bay idx).hi →
      ∃ w : ScaleR5.Pt, 13 ≤ w.2.2 ∧
        x.frame.place x.localMove.1 = RetentionR5Commit.at_ code.tiles.length
          (Paper.GridLayout.slice.embed ρ.word.sender) w := by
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
    rw [hfr] at hin ⊢
    unfold fr at hin ⊢
    rw [R5StarOutgoingFrames.legFrame_place, place_mod, RetentionR5Commit.place_eq_at] at hin ⊢
    refine ⟨_, ?_, rfl⟩
    have hc := R5ChainFootprint.inCube_of_blockIndex _ _ _ hin
    have hlo : (legAt code.tiles.length bay idx).lo ≤ (i : ℤ) := by
      rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
    have hkb : R5ChainFootprint.kindBox code.tiles.length
        (chainLegAt code.tiles.length bay idx).kind (ptOf x.localMove.1) := by
      rw [kind_std code.tiles.length bay hidx hd]; exact hbox
    exact IntakeOutHeight.chain_home_high code.tiles.length
      (chainLegAt_mem code.tiles.length bay hidx) ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ (i : ℤ)
      (ptOf x.localMove.1) hlo hhi hkb hc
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
      have hbox := R5StarDelayCube.delay_moves_box x.source run hk
        (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
      rw [hrl] at hbox
      have hF0 : run.entryFrame = legFrame code.tiles.length
          (Paper.GridLayout.slice.embed ρ.word.sender) s (legAt code.tiles.length bay idx) 0 := by
        rw [hF]; unfold fr; simp
      have hframe := R5StarOutgoingFrames.delay_frame code.tiles.length run hF0 hdz
      rw [hfr, hframe, R5StarOutgoingFrames.legFrame_place, RetentionR5Commit.place_eq_at]
      refine ⟨_, ?_, rfl⟩
      rw [rot_z]
      exact delay_high code.tiles.length hmem _ hbox

/-! ## 2. Receiver roles are low -/

def q6LowOK : Bool :=
  (List.range 7).all fun g => (R5ServiceSeam.qGeo true g).all fun q => decide (q.2.2 ≤ 11)

theorem q6LowOK_true : q6LowOK = true := by decide +kernel

theorem q6_low {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) : u 2 ≤ 11 := by
  have h := q6LowOK_true
  simp only [q6LowOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hu' : ProbeRowReset.posCell u ∈ R5ServiceSeam.qGeo true g := by
    unfold R5ServiceSeam.qGeo
    rw [if_pos rfl]
    exact List.mem_map_of_mem hu
  exact h g hg _ hu'

theorem roleLane_z {n : ℕ} {q : Position 3} (h : RoleLane n q) : q 2 ≤ 11 := by
  rcases h with ⟨part, -, t, ht, -, -, hz⟩ | h | ⟨g, hg, u, hu, j, -, -, -, hz⟩ | h
  · have hb := List.all_eq_true.mp (IntakeOutHeight.chainTmpl_z_le part.1) t ht
    simp only [decide_eq_true_eq] at hb
    omega
  · omega
  · have := q6_low hg hu; omega
  · obtain ⟨-, -, -, h4, -⟩ := h; omega

/-! ## 3. The arm versus own receiver roles -/

/-- **No arm move of a root of sender `x` sits on a receiver role of a context with receiver
`x`.** -/
theorem arm_ne_role {ρ : Root} (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay : Fin 3) (fork : EntryRef)
    (c : ReceiverContext code) (hrec : c.receiver = ρ.word.sender)
    (r : ReceiverRole hcode hseed c) :
    ∀ m ∈ R5StarArmPasses.armMoves ρ bay fork, m.1 ≠ r.move.1 := by
  intro m hm heq
  obtain ⟨x, hO, hpos, -⟩ := R5StarArmGeometry.armMoves_O ha hc bay fork hm
  have hrc := R5StarReceiverCube.receiverCube c r
  rw [hrec, ← heq, ← hpos] at hrc
  rcases R5StarArmCube.o_cube hO with hin | hin
  · obtain ⟨w, hw, hxw⟩ := o_home_high hO hin
    obtain ⟨q, hq, hrl⟩ := role_lane c r
    have hz := roleLane_z hrl
    rw [R5StarIntakeBands.place_eq_at, hrec] at hq
    rw [hpos, heq, hq] at hxw
    have he := R5StarIntakeBands.at_inj _ _ hxw
    have h2 := congrArg (fun v : ScaleR5.Pt => v.2.2) he
    simp only [rotSide_z] at h2
    omega
  · unfold R5StarFiniteEnvelope.InCube at hin
    rw [hin] at hrc
    exact R5ServiceInstallLayout.destination_ne_source _
      (R5ServiceInstallLayout.embed_injective hrc)

end
end Tile.Section4.Round3.R5StarArmOwnReceiverApart

#print axioms Tile.Section4.Round3.R5StarArmOwnReceiverApart.o_home_high
#print axioms Tile.Section4.Round3.R5StarArmOwnReceiverApart.q6LowOK_true
#print axioms Tile.Section4.Round3.R5StarArmOwnReceiverApart.roleLane_z
#print axioms Tile.Section4.Round3.R5StarArmOwnReceiverApart.arm_ne_role
