/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarForeignIntakeGeometry
import Tile.Section4.Round3.R5OutRimBlank
import Tile.Section4.Round3.R5StarSeedInterior

/-! # Outgoing occurrences: one sender per site, and no seed tile at any site

`docs/r5-m3-proof.md` §7.2 (rows "A foreign outgoing prefix versus Oₓᵧ" and
"Seed material versus Oₓᵧ inside y"), `docs/r5-colored-one-step-proof.md` §5
cases 3 and 5 (`ForeignApart`, `SeedApart`) on the outgoing arm.

Every `O[ρ,bay]` occurrence is either in its sender's cube, where it misses every
widened receiving strip (`R5OutRimBlank.chain_far_strip` for the standard legs; the
repaired DELAY legs are far inside the cube), or it crosses into the destination
block across its exit face, inside that face's receiving strip
(`R5StarForeignIntakeGeometry.o_cross_strip`). Receiving strips of different faces
are disjoint. Every native seed cell outside the seed block lies in the widened
strip of the face towards the seed block (`R5SeedStaticFacts.seed_hit`).

* `o_sender_unique`: two outgoing occurrences at one site have the same sender;
* `o_seed_vacant`: the native seed is vacant at every outgoing occurrence of a
  nonseed sender outside the seed block.

No actual registration is used: both statements are about `O_at` occurrences, so
they apply to the synthetic arm occurrences of `R5StarArmGeometry.armMoves_O`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOutgoingSiteApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarOutgoingSource
open R5StarOutgoingEnvelope R5StarOutgoingLegs
open RetentionR5Commit (InStrip)
open R5OutRimBlank (InStripW)
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Strips -/

theorem inStripW_of_inStrip {H : ℤ} {f : Fin 4} {w : ScaleR5.Pt} (h : InStrip H f w) :
    InStripW H f w := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> simp only [InStrip, InStripW] at h ⊢ <;> omega

/-- A receiving strip meets the widened strip of no other face. -/
theorem strip_face_eq {H : ℤ} (hH : 125 ≤ H) {f g : Fin 4} {w : ScaleR5.Pt}
    (hf : InStrip H f w) (hg : InStripW H g w) : f = g := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> fin_cases g <;> simp only [InStrip, InStripW] at hf hg <;>
    first | rfl | (exfalso; omega)

/-- A point at distance at least 126 from every horizontal face is in no widened strip. -/
theorem not_stripW_of_inner {H : ℤ} {w : ScaleR5.Pt} (hx : -(H - 127) ≤ w.1 ∧ w.1 ≤ H - 127)
    (hy : -(H - 127) ≤ w.2.1 ∧ w.2.1 ≤ H - 127) (f : Fin 4) : ¬ InStripW H f w := by
  obtain ⟨x, y, z⟩ := w
  intro h
  simp only at hx hy
  fin_cases f <;> simp only [InStripW] at h <;> omega

/-- Quarter turns keep a horizontally symmetric box. -/
theorem rot_inner {K : ℤ} (w : ScaleR5.Pt) (s : ℕ) (hx : -K ≤ w.1 ∧ w.1 ≤ K)
    (hy : -K ≤ w.2.1 ∧ w.2.1 ≤ K) :
    (-K ≤ (ScaleR5.rot w s).1 ∧ (ScaleR5.rot w s).1 ≤ K) ∧
      (-K ≤ (ScaleR5.rot w s).2.1 ∧ (ScaleR5.rot w s).2.1 ≤ K) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  simp only at hx hy
  unfold ScaleR5.rot
  rcases h with h | h | h | h <;> rw [h] <;> simp [ScaleR5.rot1] <;> omega

/-- The repaired DELAY legs stay far inside the sender cube, so they miss every strip. -/
theorem delay_leg_far (n : ℕ) (s : ℕ) {ℓ : RetentionR5Home.Leg}
    (hℓ : ℓ ∈ R5StarDelayCube.delayLegs n) {g : ℤ} (hg0 : 0 ≤ g)
    (hg : 17 * g ≤ 32 * RetentionR5Home.Lz n - 16) {u : ScaleR5.Pt}
    (hu : R5StarDelayCube.dlyBoxR n u) (f : Fin 4) :
    ¬ InStripW (ReprR5.halfScale n) f (ScaleR5.rot (ℓ.place g u) s) := by
  obtain ⟨hH, hsc, hL, hh⟩ := P7RegionOwned.scale_facts n
  have hin : (-(ReprR5.halfScale n - 127) ≤ (ℓ.place g u).1 ∧
        (ℓ.place g u).1 ≤ ReprR5.halfScale n - 127) ∧
      (-(ReprR5.halfScale n - 127) ≤ (ℓ.place g u).2.1 ∧
        (ℓ.place g u).2.1 ≤ ReprR5.halfScale n - 127) := by
    obtain ⟨x, y, z⟩ := u
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
    simp only at h1 h2 h3 h4 h5 h6
    simp only [R5StarDelayCube.delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rw [hH]
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [RetentionR5Home.Leg.place, ScaleR5.rot, ScaleR5.rot1, ScaleR5.px,
        R5ChainFootprint.T31, R5ChainFootprint.T32] <;> omega
  obtain ⟨h1, h2⟩ := rot_inner _ s hin.1 hin.2
  exact not_stripW_of_inner h1 h2 f

/-- A cube offset whose embedding stays in its block is in the cube. -/
theorem inCube_of_blockIndex_at {n : ℕ} {q : Position 3} {w : ScaleR5.Pt}
    (h : blockIndex (ReprR5.blockScale n) (RetentionR5Commit.at_ n q w) = q) :
    RetentionR5Commit.InCube (ReprR5.halfScale n) w := by
  have h' := (R5StarSeedInterior.at_centred_of_blockIndex n h).2
  rwa [R5ServiceModel.centred_at] at h'

/-! ## 2. Outgoing occurrences in the sender cube miss every strip -/

/-- **Home cells of an outgoing occurrence avoid every widened receiving strip.** -/
theorem o_home_far {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hhome : blockIndex (ReprR5.blockScale code.tiles.length) x.position =
      Paper.GridLayout.slice.embed ρ.word.sender) (f : Fin 4) :
    ¬ InStripW (ReprR5.halfScale code.tiles.length) f
      (R5ServiceModel.centred code.tiles.length (Paper.GridLayout.slice.embed ρ.word.sender)
        x.position) := by
  obtain ⟨-, -, s, hs, idx, i, hAt⟩ := h
  have hidx := hAt.1
  have hcl := hAt.2.2.2.2
  have std : (∀ j, segAt bay idx ≠ .dly j) → x.frame = fr code.tiles.length ρ bay s idx i →
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi →
      ¬ InStripW (ReprR5.halfScale code.tiles.length) f
        (R5ServiceModel.centred code.tiles.length (Paper.GridLayout.slice.embed ρ.word.sender)
          x.position) := by
    intro hd hfr hhi
    have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
    have hbox := std_piece_box x.source (R5StarForeignIntakeGeometry.at_not_delay hAt hd)
      (by rw [hAt.2.2.1]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
    rw [hAt.2.2.1] at hbox
    have hpos : x.position = RetentionR5Home.place code.tiles.length
        (Paper.GridLayout.slice.embed ρ.word.sender) s
        ((legAt code.tiles.length bay idx).place (i : Int)
          (R5StarOutgoingFrames.ptOf x.localMove.1)) := by
      change x.frame.place x.localMove.1 = _
      rw [hfr]
      unfold fr
      exact R5StarOutgoingFrames.legFrame_place _ _ _ _ _ _
    rw [hpos, place_mod, RetentionR5Commit.place_eq_at] at hhome ⊢
    rw [R5ServiceModel.centred_at]
    have hin := inCube_of_blockIndex_at hhome
    have hk := kind_std code.tiles.length bay hidx hd
    have hlo : (legAt code.tiles.length bay idx).lo ≤ (i : Int) := by
      rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
    exact R5OutRimBlank.chain_far_strip code.tiles.length ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩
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
    have hrl : run.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
      rw [← hlen, hctx]
    have holen : run.original.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
      rw [← hrl]
      exact (DelayStructuralWord.stageRow_length _ _).symm
    have hbox := R5StarDelayCube.delay_moves_box x.source run hk
      (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn
      (List.getElem_mem x.index.isLt)
    rw [hrl] at hbox
    have hF0 : run.entryFrame = R5StarOutgoingFrames.legFrame code.tiles.length
        (Paper.GridLayout.slice.embed ρ.word.sender) s (legAt code.tiles.length bay idx) 0 := by
      rw [hF]
      unfold fr
      simp
    have hframe := R5StarOutgoingFrames.delay_frame code.tiles.length run hF0 hdz
    have hGd : (run.generation : Int) ≤ R5ChainFootprint.dlyLast code.tiles.length := by
      have he := R5ChainDelayBox.lastPass_eq_dlyLast (w := run.original.bits) code.tiles.length holen
      have hg' : (run.generation : Int) ≤
          (R5StarDelayGeneration.lastGeneration run.original.bits : Int) := by
        exact_mod_cast hG
      exact hg'.trans (le_of_eq he)
    change ¬ InStripW _ f (R5ServiceModel.centred _ _ (x.frame.place x.localMove.1))
    rw [hfr, hframe, R5StarOutgoingFrames.legFrame_place, RetentionR5Commit.place_eq_at,
      R5ServiceModel.centred_at]
    apply delay_leg_far code.tiles.length s hmem (Nat.cast_nonneg _) _ hbox f
    unfold R5ChainFootprint.dlyLast at hGd
    have : (2 : Int) ≤ RetentionR5Home.Lz code.tiles.length := by
      unfold RetentionR5Home.Lz
      exact_mod_cast two_le_L code.tiles.length
    omega

/-- An outgoing occurrence is in its sender cube, or in its exit face's receiving strip
of the destination block. -/
theorem o_home_or_cross {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x) :
    blockIndex (ReprR5.blockScale code.tiles.length) x.position =
        Paper.GridLayout.slice.embed ρ.word.sender ∨
      ∃ v : ScaleR5.Pt,
        InStrip (ReprR5.halfScale code.tiles.length)
          (R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay) v ∧
        x.position = RetentionR5Commit.at_ code.tiles.length
          (Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination
            (ρ.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay))) v := by
  by_cases hh : blockIndex (ReprR5.blockScale code.tiles.length) x.position =
      Paper.GridLayout.slice.embed ρ.word.sender
  · exact Or.inl hh
  · exact Or.inr (R5StarForeignIntakeGeometry.o_cross_strip h hh)

theorem destination_left_cancel {a b : Position 2} {f : Fin 4}
    (h : R5ServiceInstallLayout.destination (a, f) = R5ServiceInstallLayout.destination (b, f)) :
    a = b := by
  have h' : R5ServiceInstallLayout.sideStep f + a = R5ServiceInstallLayout.sideStep f + b := h
  exact add_left_cancel h'

theorem half_ge (n : ℕ) : 125 ≤ ReprR5.halfScale n := by
  have := RetentionR5Commit.half_ge n; omega

/-- A home cell of one sender is not a crossing cell of another. -/
theorem home_ne_cross {ρ ρ' : Dispatch.Root} {bay bay' : Fin 3} {x x' : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hx : blockIndex (ReprR5.blockScale code.tiles.length) x.position =
      Paper.GridLayout.slice.embed ρ.word.sender)
    {v : ScaleR5.Pt}
    (hv : InStrip (ReprR5.halfScale code.tiles.length)
      (R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ'.side) bay') v)
    (hxv : x'.position = RetentionR5Commit.at_ code.tiles.length
      (Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination
        (ρ'.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ'.side) bay'))) v)
    (hp : x.position = x'.position) : False := by
  have hcube := RetentionR5Commit.inCube_of_inStrip
    (by have := half_ge code.tiles.length; omega) hv
  have hb := RetentionR5Commit.blockIndex_at code.tiles.length
    (Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination
      (ρ'.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ'.side) bay'))) hcube
  rw [← hxv, ← hp, hx] at hb
  have hc : R5ServiceModel.centred code.tiles.length (Paper.GridLayout.slice.embed ρ.word.sender)
      x.position = v := by
    rw [hp, hxv, ← hb, R5ServiceModel.centred_at]
  exact o_home_far h hx _ (by rw [hc]; exact inStripW_of_inStrip hv)

/-- **Two outgoing occurrences at one site have the same sender.** -/
theorem o_sender_unique {ρ ρ' : Dispatch.Root} {bay bay' : Fin 3} {x x' : Occurrence}
    (h : O_at code hcode hseed ρ bay x) (h' : O_at code hcode hseed ρ' bay' x')
    (hp : x.position = x'.position) : ρ.word.sender = ρ'.word.sender := by
  rcases o_home_or_cross h with hx | ⟨v, hv, hxv⟩ <;>
    rcases o_home_or_cross h' with hx' | ⟨v', hv', hxv'⟩
  · rw [hp] at hx
    exact R5StarRootOwnership.embed_injective (hx.symm.trans hx')
  · exact (home_ne_cross h hx hv' hxv' hp).elim
  · exact (home_ne_cross h' hx' hv hxv hp.symm).elim
  · have hc := RetentionR5Commit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv
    have hc' := RetentionR5Commit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv'
    have hb : blockIndex (ReprR5.blockScale code.tiles.length) x.position =
        Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination
          (ρ.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)) := by
      rw [hxv]; exact RetentionR5Commit.blockIndex_at _ _ hc
    have hb' : blockIndex (ReprR5.blockScale code.tiles.length) x'.position =
        Paper.GridLayout.slice.embed (R5ServiceInstallLayout.destination
          (ρ'.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ'.side) bay')) := by
      rw [hxv']; exact RetentionR5Commit.blockIndex_at _ _ hc'
    rw [hp, hb'] at hb
    have hD := R5StarRootOwnership.embed_injective hb
    rw [hxv, hxv', hD] at hp
    have hvv := R5StarIntakeBands.at_inj _ _ hp
    rw [hvv] at hv
    have hf := strip_face_eq (half_ge code.tiles.length) hv' (inStripW_of_inStrip hv)
    rw [hf] at hD
    exact (destination_left_cancel hD).symm

/-! ## 3. The native seed outside the seed block -/

/-- **Every native seed cell of a nonseed block lies in the widened receiving strip of the
face towards the seed block.** -/
theorem seed_strip {b : Position 2} (hb : b ≠ (nativeSeedInput code hseed).origin)
    {w : ScaleR5.Pt} (hw : RetentionR5Commit.InCube (ReprR5.halfScale code.tiles.length) w)
    (hs : (simulator code hcode hseed).seed
      (RetentionR5Commit.at_ code.tiles.length (Paper.GridLayout.slice.embed b) w) ≠ none) :
    ∃ g : Fin 4, R5ServiceInstallLayout.destination ((nativeSeedInput code hseed).origin, g) = b ∧
      InStripW (ReprR5.halfScale code.tiles.length) g w := by
  rw [R5StarConstruction.simulator_seed_eq_native] at hs
  obtain ⟨k, q, d0, d1, hQ, -, hd0, hd1, hd0c, hd1c, e0, e1, -⟩ :=
    R5SeedStaticFacts.seed_hit code hcode hseed 0 [] hs b w hw rfl
  obtain ⟨⟨hx0, hx1, hy0, hy1, -, -, -, -⟩, -⟩ := hQ
  have hH := MacroSeedR5Lane.half_ge code.tiles.length
  have hL := MacroSeedR5Lane.Lz_nonneg code.tiles.length
  have hqpos : q = MacroSeedR5Census.pos (q 0) (q 1) (q 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hqpos] at e0 e1
  obtain ⟨w0, w1, w2⟩ := w
  simp only [RetentionR5Commit.InCube] at hw
  obtain ⟨hw0, hw1, hw2, hw3, -, -⟩ := hw
  have hdest : ∀ g : Fin 4, b 0 = (nativeSeedInput code hseed).origin 0 +
      R5ServiceInstallLayout.sideStep g 0 → b 1 = (nativeSeedInput code hseed).origin 1 +
      R5ServiceInstallLayout.sideStep g 1 →
      R5ServiceInstallLayout.destination ((nativeSeedInput code hseed).origin, g) = b := by
    intro g h0 h1
    funext i
    fin_cases i
    · show R5ServiceInstallLayout.sideStep g 0 + (nativeSeedInput code hseed).origin 0 = b 0
      rw [h0]; ring
    · show R5ServiceInstallLayout.sideStep g 1 + (nativeSeedInput code hseed).origin 1 = b 1
      rw [h1]; ring
  have hne : ¬ (d0 = 0 ∧ d1 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hb
    funext i
    fin_cases i
    · show b 0 = (nativeSeedInput code hseed).origin 0
      have : (0 : ℤ) = b 0 - R5SeedStaticFacts.Y₀ code hseed 0 := hd0
      change b 0 = R5SeedStaticFacts.Y₀ code hseed 0
      omega
    · show b 1 = (nativeSeedInput code hseed).origin 1
      have : (0 : ℤ) = b 1 - R5SeedStaticFacts.Y₀ code hseed 1 := hd1
      change b 1 = R5SeedStaticFacts.Y₀ code hseed 1
      omega
  change d0 = b 0 - (nativeSeedInput code hseed).origin 0 at hd0
  change d1 = b 1 - (nativeSeedInput code hseed).origin 1 at hd1
  fin_cases k <;> simp [MacroSeedR5Census.rho, MacroSeedR5Census.pos] at e0 e1
  · -- branch 0 exits towards `+y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = 1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨0, hdest 0 (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega)
      (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 1 exits towards `-x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = -1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨3, hdest 3 (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega)
      (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 2 exits towards `-y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = -1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨2, hdest 2 (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega)
      (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 3 exits towards `+x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = 1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨1, hdest 1 (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega)
      (by simp [R5ServiceInstallLayout.sideStep, RetentionR5Commit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega

/-- **The native seed is vacant at every outgoing occurrence of a nonseed sender outside
the seed block.** -/
theorem o_seed_vacant {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hsend : ρ.word.sender ≠ (nativeSeedInput code hseed).origin)
    (hS : blockIndex (ReprR5.blockScale code.tiles.length) x.position ≠
      Paper.GridLayout.slice.embed (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed x.position = none := by
  by_contra hne
  rcases o_home_or_cross h with hx | ⟨v, hv, hxv⟩
  · obtain ⟨hat, hcube⟩ := R5StarSeedInterior.at_centred_of_blockIndex code.tiles.length hx
    obtain ⟨g, -, hg⟩ := seed_strip hsend hcube (by rw [hat]; exact hne)
    exact o_home_far h hx g hg
  · have hcube := RetentionR5Commit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv
    have hD : R5ServiceInstallLayout.destination
        (ρ.word.sender, R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay) ≠
          (nativeSeedInput code hseed).origin := by
      intro he
      apply hS
      rw [hxv, RetentionR5Commit.blockIndex_at code.tiles.length _ hcube, he]
    obtain ⟨g, hgd, hg⟩ := seed_strip hD hcube (by rw [← hxv]; exact hne)
    have hf := strip_face_eq (half_ge code.tiles.length) hv hg
    rw [hf] at hgd
    exact hsend (destination_left_cancel hgd).symm

end
end Tile.Section4.Round3.R5StarOutgoingSiteApart

open Tile.Section4.Round3.R5StarOutgoingSiteApart in
#print axioms o_home_far
open Tile.Section4.Round3.R5StarOutgoingSiteApart in
#print axioms o_sender_unique
open Tile.Section4.Round3.R5StarOutgoingSiteApart in
#print axioms seed_strip
open Tile.Section4.Round3.R5StarOutgoingSiteApart in
#print axioms o_seed_vacant
