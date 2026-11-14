/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDecoratedCommit

/-!
# The outputs of the sender induction, in the forms the field plans consume

Corollaries of `R5StarSenderPrime.inv_all` (setting A, every complete `AuthenticatedAncestry` of
any history), named as the field plans ask (the source analysis clean_root, the source analysis colored_one_step, the source analysis M4):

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

namespace Tile.Section4.Round3.R5StarSenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarSourceAncestry R5StarDecoderWitness R5StarWitnessTransport
  R5StarSenderCommit R5StarSenderPrime R5StarDecoratedCommit

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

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
    r.original.bits = R5SelectPayload.rowWord code hcode dig cb probe p s ∧
    PassDriverSelect.Framed (CarriedWordSelection.codeContent code hcode dig cb probe) ∧
    (∀ field ∈ cb, field.length = (ScaleR5.widths code.tiles.length).1) ∧
    Pristine cb = Pristine (MacroSeedR5Word.seedCB code.tiles.length) ∧
    probe = MacroSeedR5Word.seedProbe code.tiles.length

/-- Q6 restoration keeps the pristine projection. -/
theorem pristine_q6RestoreCB (cb : List (List (Bool × Bool))) : Pristine (q6RestoreCB cb) = Pristine cb := by
  simp [Pristine, q6RestoreCB, q6RestoreCounter, List.map_map, Function.comp_def]

/-- `Encodes` of the input plus the Q6-restored row give `ReceiverWordEncoded`. -/
theorem receiverWordEncoded_of (r : ReceiverContext code) {dig : Bool × Bool} {p : ℕ} {s : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1 r.original.bits p s)
    (hsel : r.selectWord.bits = R5SelectPayload.rowWord code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length) p s) :
    ReceiverWordEncoded (hcode := hcode) r := by
  obtain ⟨hp, dig', cb, probe, hfr, hw, hbits⟩ := hEnc
  have h15 : cb.length = 15 := hfr.1
  have hq : (q6Run .head r.original.bits).1 = R5SelectPayload.rowWord code hcode dig'
      (q6RestoreCB cb) probe p s := by
    rw [hbits]
    exact congrArg Prod.fst (q6Run_rowWord code hcode dig' cb probe p s h15)
  have hsel' : (q6Run .head r.original.bits).1 = R5SelectPayload.rowWord code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length) p s :=
    hsel
  rw [hq] at hsel'
  have h := List.cons.inj hsel' |>.2
  obtain ⟨-, -, hcb, hprobe, -⟩ := R5StarRenderFields.render_fields_injective _ _ _ _ h
  refine ⟨dig', cb, probe, p, s, hp, hbits, hfr, hw, ?_, hprobe⟩
  have hcb' : q6RestoreCB cb = MacroSeedR5Word.seedCB code.tiles.length := hcb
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

/-- **`receiverSource`** (output (ii)): the HEAD of the receiver, its finite past, and the exact
witness of the source tile one `segDir` step from the receiver, backed by strict raw ancestors of
the HEAD. -/
theorem receiverSource (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context)
    (hreg : (ancestry.registration child).source = .receiver context role) :
    ∃ head : history.NonseedOccurrence,
      Anc raw head child ∧ history.rank head ≤ history.rank child ∧
      R5StarReceiverIdentity.FirstQ6Of context (ancestry.registration head).source ∧
      ∃ (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length),
        R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
          context.original.bits p s ∧
        ∃ b : Position 2, b = Position.translate (CarriedWordSelection.segDir s).step context.receiver ∧
          ∃ (past : history.FinitePast head)
            (w : ExactDecoderWitness code hcode hseed past.state b
              (CarriedWordSelection.recTile code p hp)),
            ∀ cell ∈ w.cells,
              (simulator code hcode hseed).seed (cellPos b cell) ≠ none ∨
              ∃ a : history.NonseedOccurrence,
                (history.placement a).position = cellPos b cell ∧ Anc raw a head ∧
                  history.rank a < history.rank head := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨head, hanc, ⟨col, idx, hhead, hcol, hidx⟩, -, p, s, hp, hEnc, -, b, hb, w, hback⟩ := hinv
  refine ⟨head, hanc, anc_rank_le hanc, ⟨col, idx, hhead, hcol, hidx⟩, p, s, hp, hEnc, b, hb, ?_⟩
  obtain ⟨past⟩ := history.finitePast_nonempty head
  refine ⟨past, w.of_present past.state (R5StarParentPresent.past_sub head past)
    (present_past hback past), ?_⟩
  intro cell hcell
  rw [ExactDecoderWitness.cells_of_present] at hcell
  exact hback cell hcell

/-! ## 3. Output (i) -/

/-- **`senderCommit_dispatch`** (output (i), dispatch): the targeted, ancestor-backed Commit of the
record `chosen + 1` at the owner block of every registered dispatch occurrence. -/
theorem senderCommit_dispatch (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (d : R5StarOutgoingSource.Dispatch.Occurrence)
    (hreg : (ancestry.registration child).source = .dispatch d) :
    ∃ (hp : 1 ≤ d.source.root.chosen.val + 1 ∧ d.source.root.chosen.val + 1 ≤ code.tiles.length)
      (dc : DecoratedCommit history child (ancestry.registration child).source.owner),
      AncBacked raw dc ∧
      dc.commit.targetTile = CarriedWordSelection.recTile code (d.source.root.chosen.val + 1) hp := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨-, -, a, ha, haeq, b, hb, w, hback⟩ := hinv
  subst haeq
  have howner : (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) d).owner = b := by
    rw [hb]
    exact R5StarDispatchAnchor.owner_eq d
  rw [hreg, howner]
  exact ⟨ha, (decoratedCommit_of_backedBelow w hback).1, ancBacked_of_backedBelow w hback,
    (decoratedCommit_of_backedBelow w hback).2.1⟩

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : R5StarOutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ) (φ : history.NonseedOccurrence)
      (φd : R5StarOutgoingSource.Dispatch.Occurrence),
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
chain root `ρ` (the root of a registered dispatch ancestor) with the chain invariant `O[ρ, bay]` at it
and the targeted, ancestor-backed Commit of the record `chosen + 1` of `ρ` at its owner block. -/
theorem senderCommit_outgoing (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : R5StarOutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ) (φ : history.NonseedOccurrence)
      (φd : R5StarOutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      F.O ρ bay x ∧
      ∃ (hp : 1 ≤ ρ.chosen.val + 1 ∧ ρ.chosen.val + 1 ≤ code.tiles.length)
        (dc : DecoratedCommit history child (ancestry.registration child).source.owner),
        AncBacked raw dc ∧
        dc.commit.targetTile = CarriedWordSelection.recTile code (ρ.chosen.val + 1) hp := by
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, -, hO⟩ := outgoing_O F ancestry child x hreg
  have hinvφ := inv_all F ancestry φ
  rw [hφ] at hinvφ
  change DispatchInv raw φ φd.source.root at hinvφ
  rw [hroot] at hinvφ
  obtain ⟨-, -, a, ha, haeq, b, hb, w, hback⟩ := hinvφ
  subst haeq
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO, ?_⟩
  have howner : (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) x).owner = b := by
    rw [hb]
    exact F.owner ρ bay x hO
  rw [hreg, howner]
  have hback' : BackedBelow raw child w := hback.trans hanc
  exact ⟨ha, (decoratedCommit_of_backedBelow w hback').1, ancBacked_of_backedBelow w hback',
    (decoratedCommit_of_backedBelow w hback').2.1⟩

/-! ## 4. Output (iii) -/

/-- **`rootsCanonical_of`** (output (iii)): `CanonicalRoot` at every registered dispatch. -/
theorem rootsCanonical_of (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (d : R5StarOutgoingSource.Dispatch.Occurrence)
    (hreg : (ancestry.registration child).source = .dispatch d) :
    R5StarDispatchAnchor.AnchoredRoot code hcode hseed d.source.root ∧
      R5StarDispatchAnchor.CanonicalRoot code hcode d.source.root := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  exact ⟨hinv.1, hinv.2.1⟩

end

#print axioms srcEnc_of_receiver
#print axioms receiverSource
#print axioms senderCommit_dispatch
#print axioms outgoing_O
#print axioms senderCommit_outgoing
#print axioms rootsCanonical_of

end Tile.Section4.Round3.R5StarSenderOutputs
