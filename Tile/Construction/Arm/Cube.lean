/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryGeometry

/-!
# The two-block cube of the outgoing arm (`pre_cube`, arm part)

`docs/r5-transport-proof.md` §2.4, clause `pre_cube` of the delivery prefix (the arm: every
outgoing piece of the handoff iteration), review the source analysis §8.3. The envelope `o_envelope`
of `Tile.Construction.Passes.Out.OutgoingEnvelope` places an `O[ρ,bay]` cell in the sender cube or
in *some* horizontal neighbour; here the neighbour is named: it is the block across the chain's exit
side `exitSide (cbpFrameIndex ρ.side) bay` (CrossFace).

* `env_face`: a standard pass cell of a leg of the chain of bay `bay`, in block `B` on side `s`,
  is in the cube of `B` or in the cube of `destination (B, exitSide (s % 4) bay)`
  (`chain_split`; a transit cell lies in the receiving strip of `face (s % 4) s'`
  (`strip_of_outside`), and `face (s % 4) s' = exitSide (s % 4) bay` (`crossFace_exit`)).
* **`o_cube`**: every occurrence of `O[ρ,bay]` is in the cube of the sender block `ρ.word.sender`
  or in the cube of `destination (ρ.word.sender, exitSide (cbpFrameIndex ρ.side) bay)`; DELAY legs
  stay in the sender cube (`delay_leg_cube`).
-/

set_option autoImplicit false

namespace Tile.Construction.Arm.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Passes.Out.OutgoingLegs
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **A standard pass cell of the chain of bay `bay`** is in the cube of its block `B` or in the
cube of the block across the chain's exit side. -/
theorem env_face (n : ℕ) (B : Position 2) (s : ℕ) (bay : Fin 3)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ chainOf n bay) (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n)
        (hk : l.kind = .std)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B ∨
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed
          (destination (B, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) := by
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl' hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · left
    rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  · by_cases hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B
    · exact Or.inl hb
    right
    have hpl : l.leg.place i u = (Tile.Construction.Chain.RetentionHome.leg n s').place i u := by
      rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place]
    have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
        (Tile.Construction.Model.Repr.halfScale n)
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) (s % 4)) := by
      intro hin
      apply hb
      rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at, hpl]
      exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
    have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n ⟨s % 4, hsd⟩ s' i u h1 h2
        hu hout
    have hface : Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s' =
        exitSide ⟨s % 4, hsd⟩ bay :=
      crossFace_exit n bay hl hs' _
    rw [Tile.Construction.Model.ServiceInstallLayout.embed_destination, ← hface, place_mod,
        Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _
          (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s'), hpl]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)

/-- **`pre_cube` on the arm.** Every occurrence of `O[ρ,bay]` lies in the cube of the sender block
or in the cube of the block across the chain's exit side. -/
theorem o_cube {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Progress.FiniteEnvelope.InCube code ρ.word.sender x.position ∨
      Tile.Construction.Progress.FiniteEnvelope.InCube code
        (destination (ρ.word.sender, exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            ρ.side) bay)) x.position := by
  obtain ⟨-, -, s, hs, idx, i, hidx, -, hlen, -, hcl⟩ := h
  have hexit : (⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
      Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    show s % 4 = _
    rw [← hs, ρ.frame_eq]
  unfold Tile.Construction.Progress.FiniteEnvelope.InCube
  rw [← hexit]
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤
          (legAt code.tiles.length bay idx).hi →
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
          Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender ∨
        Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
          Tile.Construction.Encoding.GridLayout.slice.embed
            (destination (ρ.word.sender, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) := by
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
    rw [hpos, hfr]
    unfold fr
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
    refine env_face code.tiles.length ρ.word.sender s bay
      (chainLegAt_mem_chainOf code.tiles.length bay hidx)
      (chainLegAt_mem code.tiles.length bay hidx)
      (kind_std code.tiles.length bay hidx hd) ?_ hhi hbox
    show (legAt code.tiles.length bay idx).lo ≤ _
    rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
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
      left
      rw [hpos, hfr, hframe, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
      apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
          (Nat.cast_nonneg _)
      · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
        have : (2 : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
          unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast two_le_L code.tiles.length
        omega
      · exact hbox

end Tile.Construction.Arm.Cube

#print axioms Tile.Construction.Arm.Cube.env_face
#print axioms Tile.Construction.Arm.Cube.o_cube
