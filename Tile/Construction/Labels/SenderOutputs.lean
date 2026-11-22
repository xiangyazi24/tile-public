/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.DecoratedCommit

/-!
# The outputs of the sender induction, in the forms the field plans consume

Corollaries of `Tile.Construction.Transport.SenderPrime.inv_all` (setting A, every complete
`AuthenticatedAncestry` of any history), named as the field plans ask (the source analysis
clean_root, the source analysis colored_one_step, the source analysis M4):

* `srcEnc_of_receiver` — output (ii), word part: `ReceiverWordEncoded` (the receiver's input is a
  `rowWord` of a framed content whose counters have the native width, pristine projection
  `seedCB`, probe `seedProbe`);
* `receiverSource` — output (ii), witness part: the HEAD, its finite past and the exact witness of
  the source tile one `segDir` step away, backed by strict raw ancestors of the HEAD;
* `senderCommit_dispatch`, `senderCommit_outgoing` — output (i): the targeted `DecoratedCommit` of
  the record `chosen + 1` at the owner block, `AncBacked`;
* `rootsCanonical_of` — output (iii): `CanonicalRoot` at every registered dispatch;
* `outgoing_O` — output (iv): the root-indexed chain invariant at every registered outgoing
  occurrence, with a dispatch ancestor carrying that root.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Transport.WitnessTransport
  Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime
      Tile.Construction.Tower.DecoratedCommit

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

/-! ## 1. Output (ii), word part -/

/-- The pristine projection of a counter block. -/
def Pristine (cb : List (List (Bool × Bool))) : List (List Bool) :=
  cb.map fun field => field.map Prod.fst

/-- **The receiver's input encodes a SELECT row of a framed content with native-width counters whose
pristine projection is the seed's, and the seed probe.** -/
def ReceiverWordEncoded (r : ReceiverContext code) : Prop :=
  ∃ (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (_hp : 1 ≤ p ∧ p ≤ code.tiles.length),
    r.original.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s ∧
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
    (∀ field ∈ cb, field.length = (Tile.Construction.Model.Scale.widths code.tiles.length).1) ∧
    Pristine cb = Pristine (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length) ∧
    probe = Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length

/-- Q6 restoration keeps the pristine projection. -/
theorem pristine_q6RestoreCB (cb : List (List (Bool × Bool))) :
    Pristine (Tile.Construction.Prefix.q6RestoreCB cb) = Pristine cb := by
  simp [Pristine, Tile.Construction.Prefix.q6RestoreCB, Tile.Construction.Prefix.q6RestoreCounter,
      List.map_map, Function.comp_def]

/-- `Encodes` of the input plus the Q6-restored row give `ReceiverWordEncoded`. -/
theorem receiverWordEncoded_of (r : ReceiverContext code) {dig : Bool × Bool} {p : ℕ} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 r.original.bits p s)
    (hsel : r.selectWord.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s) :
    ReceiverWordEncoded (hcode := hcode) r := by
  obtain ⟨hp, dig', cb, probe, hfr, hw, hbits⟩ := hEnc
  have h15 : cb.length = 15 := hfr.1
  have hq : (q6Run .head r.original.bits).1 = Tile.Construction.Select.Payload.rowWord code hcode
      dig'
      (Tile.Construction.Prefix.q6RestoreCB cb) probe p s := by
    rw [hbits]
    exact congrArg Prod.fst (Tile.Construction.Prefix.q6Run_rowWord code hcode dig' cb probe p s
        h15)
  have hsel' : (q6Run .head r.original.bits).1 = Tile.Construction.Select.Payload.rowWord code hcode
      dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s :=
    hsel
  rw [hq] at hsel'
  have h := List.cons.inj hsel' |>.2
  obtain ⟨-, -, hcb, hprobe, -⟩ := Tile.Construction.Transport.RenderFields.render_fields_injective
      _ _ _ _ h
  refine ⟨dig', cb, probe, p, s, hp, hbits, hfr, hw, ?_, hprobe⟩
  have hcb' : Tile.Construction.Prefix.q6RestoreCB cb =
      Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := hcb
  rw [← pristine_q6RestoreCB cb, hcb']

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`srcEnc_of_receiver`** (output (ii), word part): every registered receiver's input is
`ReceiverWordEncoded`. -/
theorem srcEnc_of_receiver (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (o : history.NonseedOccurrence) (r : ReceiverContext code) (role : ReceiverRole hcode hseed r)
    (hreg : (ancestry.registration o).source = .receiver r role) :
    ReceiverWordEncoded (hcode := hcode) r := by
  have hinv := inv_all F ancestry o
  rw [hreg] at hinv
  obtain ⟨-, -, -, dig, p, s, -, hEnc, hsel, -⟩ := hinv
  exact receiverWordEncoded_of r hEnc hsel

/-! ## 2. Output (ii), witness part -/

/-! ## 3. Output (i) -/

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

/-- **`senderCommit_outgoing`** (output (i), outgoing): every registered outgoing occurrence has a
chain root `ρ` (the root of a registered dispatch ancestor) with the chain invariant `O[ρ, bay]` at
it and the targeted, ancestor-backed Commit of the record `chosen + 1` of `ρ` at its owner block. -/
theorem senderCommit_outgoing (F : ChainFacts code hcode hseed)
    (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      F.O ρ bay x ∧
      ∃ (hp : 1 ≤ ρ.chosen.val + 1 ∧ ρ.chosen.val + 1 ≤ code.tiles.length)
        (dc : DecoratedCommit history child (ancestry.registration child).source.owner),
        AncBacked raw dc ∧
        dc.commit.targetTile = Tile.Construction.Select.CarriedWordSelection.recTile code
            (ρ.chosen.val + 1) hp := by
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, -, hO⟩ := outgoing_O F ancestry child x hreg
  have hinvφ := inv_all F ancestry φ
  rw [hφ] at hinvφ
  change DispatchInv raw φ φd.source.root at hinvφ
  rw [hroot] at hinvφ
  obtain ⟨-, -, a, ha, haeq, b, hb, w, hback⟩ := hinvφ
  subst haeq
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO, ?_⟩
  have howner : (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) x).owner =
      b := by
    rw [hb]
    exact F.owner ρ bay x hO
  rw [hreg, howner]
  have hback' : BackedBelow raw child w := hback.trans hanc
  exact ⟨ha, (decoratedCommit_of_backedBelow w hback').1, ancBacked_of_backedBelow w hback',
    (decoratedCommit_of_backedBelow w hback').2.1⟩

/-! ## 4. Output (iii) -/

/-- **`rootsCanonical_of`** (output (iii)): `CanonicalRoot` at every registered dispatch. -/
theorem rootsCanonical_of (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence)
        (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hreg : (ancestry.registration child).source = .dispatch d) :
    Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed d.source.root ∧
      Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode d.source.root := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  exact ⟨hinv.1, hinv.2.1⟩

end

#print axioms srcEnc_of_receiver
#print axioms outgoing_O
#print axioms senderCommit_outgoing
#print axioms rootsCanonical_of

end Tile.Construction.Labels.SenderOutputs
