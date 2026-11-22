/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.ForeignIntakeGeometry
import Tile.Construction.Passes.Out.RimBlank
import Tile.Construction.Seed.Interior

/-! # Outgoing occurrences: one sender per site, and no seed tile at any site

`docs/r5-m3-proof.md` §7.2 (rows "A foreign outgoing prefix versus Oₓᵧ" and
"Seed material versus Oₓᵧ inside y"), `docs/r5-colored-one-step-proof.md` §5
cases 3 and 5 (`ForeignApart`, `SeedApart`) on the outgoing arm.

Every `O[ρ,bay]` occurrence is either in its sender's cube, where it misses every
widened receiving strip (`Tile.Construction.Passes.Out.RimBlank.chain_far_strip` for the standard
legs; the repaired DELAY legs are far inside the cube), or it crosses into the destination
block across its exit face, inside that face's receiving strip
(`Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_strip`). Receiving strips of different
faces are disjoint. Every native seed cell outside the seed block lies in the widened
strip of the face towards the seed block (`Tile.Construction.Seed.StaticFacts.seed_hit`).

* `o_sender_unique`: two outgoing occurrences at one site have the same sender;
* `o_seed_vacant`: the native seed is vacant at every outgoing occurrence of a
  nonseed sender outside the seed block.

No actual registration is used: both statements are about `O_at` occurrences, so
they apply to the synthetic arm occurrences of `Tile.Construction.Arm.Geometry.armMoves_O`. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Out.OutgoingSiteApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs
open Tile.Construction.Chain.RetentionCommit (InStrip)
open Tile.Construction.Passes.Out.RimBlank (InStripW)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Strips -/

theorem inStripW_of_inStrip {H : ℤ} {f : Fin 4} {w : Tile.Construction.Model.Scale.Pt}
    (h : InStrip H f w) :
    InStripW H f w := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> simp only [InStrip, InStripW] at h ⊢ <;> omega

/-- A receiving strip meets the widened strip of no other face. -/
theorem strip_face_eq {H : ℤ} (hH : 125 ≤ H) {f g : Fin 4} {w : Tile.Construction.Model.Scale.Pt}
    (hf : InStrip H f w) (hg : InStripW H g w) : f = g := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> fin_cases g <;> simp only [InStrip, InStripW] at hf hg <;>
    first | rfl | (exfalso; omega)

/-- A point at distance at least 126 from every horizontal face is in no widened strip. -/
theorem not_stripW_of_inner {H : ℤ} {w : Tile.Construction.Model.Scale.Pt}
    (hx : -(H - 127) ≤ w.1 ∧ w.1 ≤ H - 127)
    (hy : -(H - 127) ≤ w.2.1 ∧ w.2.1 ≤ H - 127) (f : Fin 4) : ¬ InStripW H f w := by
  obtain ⟨x, y, z⟩ := w
  intro h
  simp only at hx hy
  fin_cases f <;> simp only [InStripW] at h <;> omega

/-- Quarter turns keep a horizontally symmetric box. -/
theorem rot_inner {K : ℤ} (w : Tile.Construction.Model.Scale.Pt) (s : ℕ) (hx : -K ≤ w.1 ∧ w.1 ≤ K)
    (hy : -K ≤ w.2.1 ∧ w.2.1 ≤ K) :
    (-K ≤ (Tile.Construction.Model.Scale.rot w s).1 ∧ (Tile.Construction.Model.Scale.rot w s).1 ≤
        K) ∧
      (-K ≤ (Tile.Construction.Model.Scale.rot w s).2.1 ∧
          (Tile.Construction.Model.Scale.rot w s).2.1 ≤ K) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  simp only at hx hy
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> simp [Tile.Construction.Model.Scale.rot1] <;> omega

/-- The repaired DELAY legs stay far inside the sender cube, so they miss every strip. -/
theorem delay_leg_far (n : ℕ) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    (hℓ : ℓ ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n) {g : ℤ} (hg0 : 0 ≤ g)
    (hg : 17 * g ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n - 16)
        {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Passes.Delay.Cube.dlyBoxR n u) (f : Fin 4) :
    ¬ InStripW (Tile.Construction.Model.Repr.halfScale n) f
        (Tile.Construction.Model.Scale.rot (ℓ.place g u) s) := by
  obtain ⟨hH, hsc, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have hin : (-(Tile.Construction.Model.Repr.halfScale n - 127) ≤ (ℓ.place g u).1 ∧
        (ℓ.place g u).1 ≤ Tile.Construction.Model.Repr.halfScale n - 127) ∧
      (-(Tile.Construction.Model.Repr.halfScale n - 127) ≤ (ℓ.place g u).2.1 ∧
        (ℓ.place g u).2.1 ≤ Tile.Construction.Model.Repr.halfScale n - 127) := by
    obtain ⟨x, y, z⟩ := u
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
    simp only at h1 h2 h3 h4 h5 h6
    simp only [Tile.Construction.Passes.Delay.Cube.delayLegs, List.mem_cons, List.not_mem_nil,
        or_false] at hℓ
    rw [hH]
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [Tile.Construction.Chain.RetentionHome.Leg.place, Tile.Construction.Model.Scale.rot,
          Tile.Construction.Model.Scale.rot1, Tile.Construction.Model.Scale.px,
        Tile.Construction.Chain.Footprint.T31, Tile.Construction.Chain.Footprint.T32] <;> omega
  obtain ⟨h1, h2⟩ := rot_inner _ s hin.1 hin.2
  exact not_stripW_of_inner h1 h2 f

/-- A cube offset whose embedding stays in its block is in the cube. -/
theorem inCube_of_blockIndex_at {n : ℕ} {q : Position 3} {w : Tile.Construction.Model.Scale.Pt}
    (h : blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionCommit.at_ n q w) = q) :
    Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
        w := by
  have h' := (Tile.Construction.Seed.Interior.at_centred_of_blockIndex n h).2
  rwa [Tile.Construction.Model.ServiceModel.centred_at] at h'

/-! ## 2. Outgoing occurrences in the sender cube miss every strip -/

/-- **Home cells of an outgoing occurrence avoid every widened receiving strip.** -/
theorem o_home_far {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hhome : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) (f : Fin 4) :
    ¬ InStripW (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
      (Tile.Construction.Model.ServiceModel.centred code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender)
        x.position) := by
  obtain ⟨-, -, s, hs, idx, i, hAt⟩ := h
  have hidx := hAt.1
  have hcl := hAt.2.2.2.2
  have std : (∀ j, segAt bay idx ≠ .dly j) → x.frame = fr code.tiles.length ρ bay s idx i →
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi →
      ¬ InStripW (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
        (Tile.Construction.Model.ServiceModel.centred code.tiles.length
            (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender)
          x.position) := by
    intro hd hfr hhi
    have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
    have hbox := std_piece_box x.source (Tile.Construction.Labels.ForeignIntakeGeometry.at_not_delay
        hAt hd)
      (by rw [hAt.2.2.1]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
    rw [hAt.2.2.1] at hbox
    have hpos : x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((legAt code.tiles.length bay idx).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
      change x.frame.place x.localMove.1 = _
      rw [hfr]
      unfold fr
      exact Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place _ _ _ _ _ _
    rw [hpos, place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at] at hhome ⊢
    rw [Tile.Construction.Model.ServiceModel.centred_at]
    have hin := inCube_of_blockIndex_at hhome
    have hk := kind_std code.tiles.length bay hidx hd
    have hlo : (legAt code.tiles.length bay idx).lo ≤ (i : Int) := by
      rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
    exact Tile.Construction.Passes.Out.RimBlank.chain_far_strip code.tiles.length
        ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩
      (chainLegAt_mem code.tiles.length bay hidx) hlo hhi (by rw [hk]; exact hbox) hin f
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    obtain ⟨rfl, hfr, -, -⟩ := hcl
    obtain ⟨-, hhi, -⟩ := out_leg code.tiles.length bay hidx hseg
    exact std (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
    rw [hseg] at hcl
    obtain ⟨hfr, hcases⟩ := hcl
    obtain ⟨-, hhi, -⟩ := lift_leg code.tiles.length bay hidx hseg
    apply std (not_dly_lift hseg) hfr
    rw [hhi]
    rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
    rw [hseg] at hcl
    obtain ⟨hfr, hi, -, -⟩ := hcl
    obtain ⟨-, hhi, -⟩ := trv_leg code.tiles.length bay hidx hseg
    exact std (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hi)
  | tdm j =>
    rw [hseg] at hcl
    obtain ⟨hfr, hi, -⟩ := hcl
    obtain ⟨hhi, -⟩ := tdm_leg code.tiles.length bay hidx hseg
    exact std (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨hfr, hi, -⟩ := hcl
    obtain ⟨-, hhi, -⟩ := tdn_leg code.tiles.length bay hidx hseg
    exact std (fun j hj => by rw [hseg] at hj; cases hj) hfr (by rw [hhi]; omega)
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run, hctx, hfr, hF, hg, -, hw, hG⟩ := hcl
    obtain ⟨-, hdz, hmem⟩ := dly_leg code.tiles.length bay hidx hseg
    have hlen := hAt.2.2.1
    have hk : x.source.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
      rw [← hlen, hctx]
    have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
      rw [← hrl]
      exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
    have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
      (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn
      (List.getElem_mem x.index.isLt)
    rw [hrl] at hbox
    have hF0 : run.entryFrame = Tile.Construction.Passes.Out.OutgoingFrames.legFrame
        code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
            (legAt code.tiles.length bay idx) 0 := by
      rw [hF]
      unfold fr
      simp
    have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run hF0
        hdz
    have hGd : (run.generation : Int) ≤ Tile.Construction.Chain.Footprint.dlyLast
        code.tiles.length := by
      have he := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
          code.tiles.length holen
      have hg' : (run.generation : Int) ≤
          (Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits : Int) := by
        exact_mod_cast hG
      exact hg'.trans (le_of_eq he)
    change ¬ InStripW _ f (Tile.Construction.Model.ServiceModel.centred _ _
        (x.frame.place x.localMove.1))
    rw [hfr, hframe, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place,
        Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Model.ServiceModel.centred_at]
    apply delay_leg_far code.tiles.length s hmem (Nat.cast_nonneg _) _ hbox f
    unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
    have : (2 : Int) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
      unfold Tile.Construction.Chain.RetentionHome.Lz
      exact_mod_cast two_le_L code.tiles.length
    omega

/-- An outgoing occurrence is in its sender cube, or in its exit face's receiving strip
of the destination block. -/
theorem o_home_or_cross {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x) :
    blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
        Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender ∨
      ∃ v : Tile.Construction.Model.Scale.Pt,
        InStrip (Tile.Construction.Model.Repr.halfScale code.tiles.length)
          (Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) v ∧
        x.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed
              (Tile.Construction.Model.ServiceInstallLayout.destination
            (ρ.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
                (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay))) v := by
  by_cases hh : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender
  · exact Or.inl hh
  · exact Or.inr (Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_strip h hh)

theorem destination_left_cancel {a b : Position 2} {f : Fin 4}
    (h : Tile.Construction.Model.ServiceInstallLayout.destination (a, f) =
        Tile.Construction.Model.ServiceInstallLayout.destination (b, f)) :
    a = b := by
  have h' : Tile.Construction.Model.ServiceInstallLayout.sideStep f + a =
      Tile.Construction.Model.ServiceInstallLayout.sideStep f + b := h
  exact add_left_cancel h'

theorem half_ge (n : ℕ) : 125 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := Tile.Construction.Chain.RetentionCommit.half_ge n; omega

/-- A home cell of one sender is not a crossing cell of another. -/
theorem home_ne_cross {ρ ρ' : Dispatch.Root} {bay bay' : Fin 3} {x x' : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hx : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender)
    {v : Tile.Construction.Model.Scale.Pt}
    (hv : InStrip (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ'.side) bay') v)
    (hxv : x'.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed
          (Tile.Construction.Model.ServiceInstallLayout.destination
        (ρ'.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ'.side) bay'))) v)
    (hp : x.position = x'.position) : False := by
  have hcube := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
    (by have := half_ge code.tiles.length; omega) hv
  have hb := Tile.Construction.Chain.RetentionCommit.blockIndex_at code.tiles.length
    (Tile.Construction.Encoding.GridLayout.slice.embed
        (Tile.Construction.Model.ServiceInstallLayout.destination
      (ρ'.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ'.side) bay'))) hcube
  rw [← hxv, ← hp, hx] at hb
  have hc : Tile.Construction.Model.ServiceModel.centred code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender)
      x.position = v := by
    rw [hp, hxv, ← hb, Tile.Construction.Model.ServiceModel.centred_at]
  exact o_home_far h hx _ (by rw [hc]; exact inStripW_of_inStrip hv)

/-- **Two outgoing occurrences at one site have the same sender.** -/
theorem o_sender_unique {ρ ρ' : Dispatch.Root} {bay bay' : Fin 3} {x x' : Occurrence}
    (h : O_at code hcode hseed ρ bay x) (h' : O_at code hcode hseed ρ' bay' x')
    (hp : x.position = x'.position) : ρ.word.sender = ρ'.word.sender := by
  rcases o_home_or_cross h with hx | ⟨v, hv, hxv⟩ <;>
    rcases o_home_or_cross h' with hx' | ⟨v', hv', hxv'⟩
  · rw [hp] at hx
    exact Tile.Construction.Invariant.RootOwnership.embed_injective (hx.symm.trans hx')
  · exact (home_ne_cross h hx hv' hxv' hp).elim
  · exact (home_ne_cross h' hx' hv hxv hp.symm).elim
  · have hc := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv
    have hc' := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv'
    have hb : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
        Tile.Construction.Encoding.GridLayout.slice.embed
            (Tile.Construction.Model.ServiceInstallLayout.destination
          (ρ.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)) := by
      rw [hxv]; exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ hc
    have hb' : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x'.position =
        Tile.Construction.Encoding.GridLayout.slice.embed
            (Tile.Construction.Model.ServiceInstallLayout.destination
          (ρ'.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ'.side) bay')) := by
      rw [hxv']; exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ hc'
    rw [hp, hb'] at hb
    have hD := Tile.Construction.Invariant.RootOwnership.embed_injective hb
    rw [hxv, hxv', hD] at hp
    have hvv := Tile.Construction.Intake.Bands.at_inj _ _ hp
    rw [hvv] at hv
    have hf := strip_face_eq (half_ge code.tiles.length) hv' (inStripW_of_inStrip hv)
    rw [hf] at hD
    exact (destination_left_cancel hD).symm

/-! ## 3. The native seed outside the seed block -/

/-- **Every native seed cell of a nonseed block lies in the widened receiving strip of the
face towards the seed block.** -/
theorem seed_strip {b : Position 2} (hb : b ≠ (nativeSeedInput code hseed).origin)
    {w : Tile.Construction.Model.Scale.Pt} (hw : Tile.Construction.Chain.RetentionCommit.InCube
        (Tile.Construction.Model.Repr.halfScale code.tiles.length) w)
    (hs : (simulator code hcode hseed).seed
      (Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed b) w) ≠ none) :
    ∃ g : Fin 4, Tile.Construction.Model.ServiceInstallLayout.destination
        ((nativeSeedInput code hseed).origin, g) = b ∧
      InStripW (Tile.Construction.Model.Repr.halfScale code.tiles.length) g w := by
  rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native] at hs
  obtain ⟨k, q, d0, d1, hQ, -, hd0, hd1, hd0c, hd1c, e0, e1, -⟩ :=
    Tile.Construction.Seed.StaticFacts.seed_hit code hcode hseed 0 [] hs b w hw rfl
  obtain ⟨⟨hx0, hx1, hy0, hy1, -, -, -, -⟩, -⟩ := hQ
  have hH := Tile.Construction.Seed.MacroSeedLane.half_ge code.tiles.length
  have hL := Tile.Construction.Seed.MacroSeedLane.Lz_nonneg code.tiles.length
  have hqpos : q = Tile.Construction.Seed.MacroSeedCensus.pos (q 0) (q 1) (q 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hqpos] at e0 e1
  obtain ⟨w0, w1, w2⟩ := w
  simp only [Tile.Construction.Chain.RetentionCommit.InCube] at hw
  obtain ⟨hw0, hw1, hw2, hw3, -, -⟩ := hw
  have hdest : ∀ g : Fin 4, b 0 = (nativeSeedInput code hseed).origin 0 +
      Tile.Construction.Model.ServiceInstallLayout.sideStep g 0 → b 1 =
          (nativeSeedInput code hseed).origin 1 +
      Tile.Construction.Model.ServiceInstallLayout.sideStep g 1 →
      Tile.Construction.Model.ServiceInstallLayout.destination
          ((nativeSeedInput code hseed).origin, g) = b := by
    intro g h0 h1
    funext i
    fin_cases i
    · show Tile.Construction.Model.ServiceInstallLayout.sideStep g 0 +
        (nativeSeedInput code hseed).origin 0 = b 0
      rw [h0]; ring
    · show Tile.Construction.Model.ServiceInstallLayout.sideStep g 1 +
        (nativeSeedInput code hseed).origin 1 = b 1
      rw [h1]; ring
  have hne : ¬ (d0 = 0 ∧ d1 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hb
    funext i
    fin_cases i
    · show b 0 = (nativeSeedInput code hseed).origin 0
      have : (0 : ℤ) = b 0 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 0 := hd0
      change b 0 = Tile.Construction.Seed.StaticFacts.Y₀ code hseed 0
      omega
    · show b 1 = (nativeSeedInput code hseed).origin 1
      have : (0 : ℤ) = b 1 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 1 := hd1
      change b 1 = Tile.Construction.Seed.StaticFacts.Y₀ code hseed 1
      omega
  change d0 = b 0 - (nativeSeedInput code hseed).origin 0 at hd0
  change d1 = b 1 - (nativeSeedInput code hseed).origin 1 at hd1
  fin_cases k <;> simp [Tile.Construction.Seed.MacroSeedCensus.rho,
                      Tile.Construction.Seed.MacroSeedCensus.pos] at e0 e1
  · -- branch 0 exits towards `+y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = 1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨0, hdest 0 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 1 exits towards `-x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = -1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨3, hdest 3 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 2 exits towards `-y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = -1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨2, hdest 2 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 3 exits towards `+x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = 1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨1, hdest 1 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega

/-- **The native seed is vacant at every outgoing occurrence of a nonseed sender outside
the seed block.** -/
theorem o_seed_vacant {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hsend : ρ.word.sender ≠ (nativeSeedInput code hseed).origin)
    (hS : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed x.position = none := by
  by_contra hne
  rcases o_home_or_cross h with hx | ⟨v, hv, hxv⟩
  · obtain ⟨hat, hcube⟩ := Tile.Construction.Seed.Interior.at_centred_of_blockIndex
      code.tiles.length hx
    obtain ⟨g, -, hg⟩ := seed_strip hsend hcube (by rw [hat]; exact hne)
    exact o_home_far h hx g hg
  · have hcube := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv
    have hD : Tile.Construction.Model.ServiceInstallLayout.destination
        (ρ.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) ≠
          (nativeSeedInput code hseed).origin := by
      intro he
      apply hS
      rw [hxv, Tile.Construction.Chain.RetentionCommit.blockIndex_at code.tiles.length _ hcube, he]
    obtain ⟨g, hgd, hg⟩ := seed_strip hD hcube (by rw [← hxv]; exact hne)
    have hf := strip_face_eq (half_ge code.tiles.length) hv hg
    rw [hf] at hgd
    exact hsend (destination_left_cancel hgd).symm

end
end Tile.Construction.Passes.Out.OutgoingSiteApart

open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms o_home_far
open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms o_sender_unique
open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms seed_strip
open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms o_seed_vacant
