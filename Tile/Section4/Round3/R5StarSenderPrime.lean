/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSenderCommit
import Tile.Section4.Round3.R5StarSelectOutput
import Tile.Section4.Round3.R5StarFirstDecodeReduced
import Tile.Section4.Round3.R5ChainWord

/-!
# The joint sender induction P⁺ (setting A) and its consumers

`docs/r5-transport-proof.md` §4 on a complete `AuthenticatedAncestry` of any history (finite or
omega).  One strong induction on birth rank proves, at every registered occurrence,

* at a receiver role of `r`: its HEAD `head` is a raw ancestor, and `SrcEnc raw head r`: the
  original input encodes a SELECT row `(p, s)` (`Encodes`), the normalized SELECT word is
  `rowWord dig (seedCB n) (seedProbe n) p s` (pristine counters restored by Q6), and the block one
  `segDir s` step from the receiver holds an exact prime witness of `recTile p` in the final
  assembly whose cells are seed cells or raw ancestors of `head` (`Backed`);
* at a dispatch occurrence: `AnchoredRoot`, `CanonicalRoot` (`RenderedEq` form, W5/RenderFields),
  and the sender Commit: an exact prime witness of `recTile (chosen + 1)` at the root's sender
  block, backed by raw ancestors (`R5StarSenderCommit.take_commit` at the TAKE found by
  `return_take_anc`; the chosen record is tied to the TAKE's site by `chosen_of_site`);
* at an outgoing occurrence: a dispatch ancestor `φ` with root `ρ` and the static chain invariant
  `O[ρ, bay]` at the occurrence.

The transport of words and geometry along the outgoing chain enters through `ChainFacts`: the
root-indexed invariant `O` with its entry (`OutgoingSuccessor` from an anchored canonical root), its
step (`SourceSuccessor`) and the TDN.12 → Q6 handoff clause (the delivered word is the spent
`outMarks` word of the root, and the receiver block is one `segDir` step from the sender).  Its
instance is `R5StarOutgoingEnvelope` (transport proof §2.3, an earlier draft TWD); until it lands the
consumers below are stated under a `ChainFacts`.

Consumers (§4.4): `travelSourceEncoded` (the residual of `first_decode_legality`),
`cdInputEncoded`, `rootsCanonical`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)
open R5SelectSiteIndex (bits)
open R5StarHistory R5StarSource R5StarParentPresent R5StarSourceAncestry R5StarDecoderWitness
  R5StarWitnessTransport R5StarSenderCommit R5StarReceiverInput
open R5StarOutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Seed-counter algebra (Q6Algebra, transport proof §1.6) -/

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ MacroSeedR5Word.seedCB n, x.length = (ScaleR5.widths n).1 := by
  intro x hx
  simp only [MacroSeedR5Word.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- Q6 restoration fixes the pristine counters. -/
theorem q6RestoreCB_seedCB (n : ℕ) :
    q6RestoreCB (MacroSeedR5Word.seedCB n) = MacroSeedR5Word.seedCB n := by
  simp [q6RestoreCB, q6RestoreCounter, MacroSeedR5Word.seedCB, List.map_map, Function.comp_def]

/-- `Content.restore` fixes a content with pristine counters. -/
theorem restore_seedContent (dig : Bool × Bool) (probe : List Bool) :
    (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
      probe).restore =
    CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
      probe := by
  simp only [CarriedWord.Content.restore, CarriedWordSelection.codeContent]
  congr 1
  simp [MacroSeedR5Word.seedCB, List.map_map, Function.comp_def]

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    PassDriverSelect.Framed (CarriedWordSelection.codeContent code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)) := by
  have h := R5SeedInput.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

/-! ## 2. Spent counters: the delivered word encodes its row -/

/-- Spending keeps the counter widths. -/
theorem spend_widths {W : ℕ} (lo hi : ℕ) {cb : List (List (Bool × Bool))}
    (h : ∀ x ∈ cb, x.length = W) : ∀ x ∈ R5ChainWord.spend lo hi cb, x.length = W := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi' : i < cb.length := by simpa [R5ChainWord.spend] using hi
  have hlen : (cb[i]'hi').length = W := h _ (List.getElem_mem _)
  simp only [R5ChainWord.spend, List.getElem_mapIdx]
  split
  · simp [R5ChainWord.zeroW, hlen]
  · exact hlen

/-- The spent content of a pristine content is framed. -/
theorem framed_spent (k : ℕ) (dig : Bool × Bool) :
    PassDriverSelect.Framed (R5ChainWord.spentContent k
      (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length))) := by
  have h := framed_seed (code := code) (hcode := hcode) dig
  have hW := R5PayloadScale.widths_pos code.tiles.length
  refine ⟨?_, ?_, h.2.2⟩
  · simp only [R5ChainWord.spentContent, CarriedWordSelection.codeContent, R5ChainWord.length_spend]
    exact h.1
  · intro x hx
    have := spend_widths (sTarget k) (R5ChainWord.chainLast k)
      (seedCB_widths code.tiles.length) x hx
    exact List.ne_nil_of_length_pos (by omega)

/-- Spending a `codeContent` spends its counters. -/
theorem spentContent_codeContent (k : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    R5ChainWord.spentContent k (CarriedWordSelection.codeContent code hcode dig cb probe) =
      CarriedWordSelection.codeContent code hcode dig
        (R5ChainWord.spend (sTarget k) (R5ChainWord.chainLast k) cb) probe := rfl

/-- The OUT marks of a `codeContent` are the SELECT input marks of `(a, outSide d (digVal dig))`. -/
theorem outMarks_codeContent (d : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (a : ℕ) :
    outMarks d (CarriedWordSelection.codeContent code hcode dig cb probe) a =
      selInMarks (a, outSide d (digVal dig)) := rfl

/-- **The delivered word encodes its row.** The TDN.12 word `true :: bits (render (spentContent k c)
(outMarks d c a))` of the pristine content `c` with digits `dig` is a SELECT row `(a, outSide d
(digVal dig))` at the native counter width. -/
theorem encodes_delivered (dig : Bool × Bool) (k a : ℕ) (d : Fin 4)
    (ha : 1 ≤ a ∧ a ≤ code.tiles.length) {v : List Bool}
    (hv : v = true :: bits (render (R5ChainWord.spentContent k
      (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length)))
      (outMarks d (CarriedWordSelection.codeContent code hcode dig
        (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length))
        a))) :
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1 v a
      (outSide d (digVal dig)) := by
  refine ⟨ha, dig, R5ChainWord.spend (sTarget k) (R5ChainWord.chainLast k)
    (MacroSeedR5Word.seedCB code.tiles.length), MacroSeedR5Word.seedProbe code.tiles.length,
    framed_spent k dig, spend_widths _ _ (seedCB_widths code.tiles.length), ?_⟩
  rw [hv, R5SelectPayload.rowWord, spentContent_codeContent, outMarks_codeContent]

/-- **Q6 restores the pristine counters of a delivered word.** -/
theorem selectWord_delivered (r : ReceiverContext code) (dig : Bool × Bool) (k a : ℕ) (d : Fin 4)
    (hv : r.original.bits = true :: bits (render (R5ChainWord.spentContent k
      (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length)))
      (outMarks d (CarriedWordSelection.codeContent code hcode dig
        (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length))
        a))) :
    r.selectWord.bits = R5SelectPayload.rowWord code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length) a
      (outSide d (digVal dig)) := by
  have h15 : (R5ChainWord.spentContent k
      (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length))).cb.length = 15 :=
    (framed_spent (code := code) (hcode := hcode) k dig).1
  show (q6Run .head r.original.bits).1 = _
  rw [hv, q6Run_render_pfx _ _ h15, R5ChainWord.restore_spent, restore_seedContent,
    R5SelectPayload.rowWord, outMarks_codeContent]
  rfl

/-- **Q6 on a seed-anchored input.** -/
theorem selectWord_seed (r : ReceiverContext code) (branch : Fin 4)
    (hw : r.original = seedQ6Word code hcode hseed branch) :
    r.selectWord.bits = R5SelectPayload.rowWord code hcode (false, false)
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
      ((nativeSeedInput code hseed).tileId + 1) (MacroSeedR5Lane.sideIdx branch) := by
  have h15 : (MacroSeedR5Word.seedCB code.tiles.length).length = 15 :=
    (R5SeedInput.seed_framed code hcode code.tiles.length).1
  show (q6Run .head r.original.bits).1 = _
  rw [hw]
  have h := q6Run_rowWord code hcode (false, false) (MacroSeedR5Word.seedCB code.tiles.length)
    (MacroSeedR5Word.seedProbe code.tiles.length) ((nativeSeedInput code hseed).tileId + 1)
    (MacroSeedR5Lane.sideIdx branch) h15
  rw [q6RestoreCB_seedCB] at h
  change (q6Run .head (R5SelectPayload.rowWord code hcode (false, false)
    (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
    ((nativeSeedInput code hseed).tileId + 1) (MacroSeedR5Lane.sideIdx branch))).1 = _
  rw [h]

/-! ## 3. The seed witness -/

/-- The native seed holds, at the centre of its own block, a tile that the prime decoder's seed
table reads as the seed tile. -/
theorem seed_centre :
    ∃ τ : TileType 3 (GluePort String),
      (simulator code hcode hseed).seed
        (cellPos (nativeSeedInput code hseed).origin
          (R5StarConstruction.layout code hcode hseed 0 []).center) = some τ ∧
      (R5StarConstruction.layout code hcode hseed 0 []).seedOf τ =
        some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hrep := R5StarConstruction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Paper.GridLayout.slice
    (simulator code hcode hseed).seed = (code.system hcode).seed at hrep
  have hR : representation code hcode hseed =
      (R5StarConstruction.layout code hcode hseed 0 []).toRepresentation (targetDim := 2) :=
    R5StarConstruction.representation_eq code hcode hseed 0 []
  rw [hR] at hrep
  have hdec : (R5StarConstruction.layout code hcode hseed 0 []).decode
      (Blocks.extract (ReprR5.blockScale code.tiles.length) (simulator code hcode hseed).seed
        (Paper.GridLayout.slice.embed (nativeSeedInput code hseed).origin)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
    have := congrFun hrep (nativeSeedInput code hseed).origin
    rw [R5StarSeedReceiver.target_seed_origin code hcode hseed] at this
    exact this
  obtain ⟨τ, hc, hbranch⟩ :=
    (CommitDecoder.CommitLayout.decode_eq_some_iff _ _ _).mp hdec
  rw [Blocks.extract_apply] at hc
  refine ⟨τ, hc, ?_⟩
  rcases hbranch with hs | ⟨-, d, k, -, ⟨-, ⟨tt, htp, hcls⟩, -⟩, -⟩
  · exact hs
  · exfalso
    rw [Blocks.extract_apply] at htp
    rw [R5StarConstruction.take_iff] at hcls
    exact R5StarTakeClassification.seedNoTakePrime code hcode hseed _ tt d k htp hcls

/-- **The seed witness**: in the final assembly of any history, the seed block holds the `.seed`
witness of the seed tile, whose one cell is a native seed cell. -/
theorem seed_witness {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (branch : Fin 4) :
    ∃ hp : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
        (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length,
      Position.translate (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)).step
          (seedQ6Receiver code hseed branch) = (nativeSeedInput code hseed).origin ∧
      ∃ w : ExactDecoderWitness code hcode hseed finish (nativeSeedInput code hseed).origin
          (CarriedWordSelection.recTile code ((nativeSeedInput code hseed).tileId + 1) hp),
        ∀ cell ∈ w.cells,
          (simulator code hcode hseed).seed (cellPos (nativeSeedInput code hseed).origin cell) ≠
            none := by
  have hlt := R5StarSeedReceiver.seed_tileId_lt code hcode hseed
  have hp : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
      (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length := ⟨by omega, by omega⟩
  obtain ⟨τ, hτ, hseedOf⟩ := seed_centre (code := code) (hcode := hcode) (hseed := hseed)
  have hsub : Configuration.IsSubconfiguration (simulator code hcode hseed).seed finish.1 :=
    System.Produces.isSubconfiguration (simulator code hcode hseed) history.producible
  have hpos := R5StarSeedReceiver.parent_of_destination
    ((nativeSeedInput code hseed).origin, MacroSeedR5Lane.sideIdx branch)
  refine ⟨hp, hpos, .seed τ ?_ ?_, ?_⟩
  · rw [Blocks.extract_apply]
    exact hsub _ _ hτ
  · rw [hseedOf, R5StarSeedReceiver.seed_recTile code hcode hseed hp]
  · intro cell hcell
    simp only [ExactDecoderWitness.cells, Finset.mem_singleton] at hcell
    rw [hcell, hτ]
    exact Option.some_ne_none τ

/-! ## 4. The chosen record of a dispatch root is the TAKE's site record -/

/-- **ChosenTie.** If the stage-0 word of the root (`stage (p, s) j n 0`) reads `true` at the site
bit of site `k`, then `k % n = j`: the T mark sits at ordinal `j` of the LIVE segment and the
written bit at site `k` is set iff `k`'s record, side and ordinal are `(p, s, j)`. -/
theorem chosen_of_site (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (j k : ℕ)
    (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hbit : (true :: bits (render
      (CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB code.tiles.length)
        (MacroSeedR5Word.seedProbe code.tiles.length))
      (stage (p, s) j code.tiles.length 0)))[R5SelectSites.siteBit code.tiles.length
        (ScaleR5.widths code.tiles.length).1 k]? = some true) :
    k % code.tiles.length = j := by
  set n := code.tiles.length with hn
  set c := CarriedWordSelection.codeContent code hcode dig (MacroSeedR5Word.seedCB n)
    (MacroSeedR5Word.seedProbe n) with hc
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hk; simp [R5SelectSites.siteCount] at hk
    · exact h0
  set a := k / n / 4 with ha
  set b := k / n % 4 with hb
  set j' := k % n with hj'
  have h1 : k = n * (k / n) + j' := (Nat.div_add_mod k n).symm
  have h2 : k / n = 4 * a + b := (Nat.div_add_mod (k / n) 4).symm
  have h3 : k / (4 * n) = a := by
    rw [ha, Nat.div_div_eq_div_mul, mul_comm]
  have hb4 : b < 4 := Nat.mod_lt _ (by norm_num)
  have hjn : j' < n := Nat.mod_lt _ hn0
  have han : a < n := by
    rw [← h3]
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold R5SelectSites.siteCount at hk
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring
  have hkey : 4 * n * (a + 1 - 1) + n * (⟨b, hb4⟩ : Fin 4).val + j' = k := by
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]; ring
  have hW := R5SelectSiteIndex.written_site c (CarriedWordSelection.codeContent_wf code hcode _ _ _)
    (ScaleR5.widths n).1 (framed_seed (code := code) (hcode := hcode) dig).1
    (seedCB_widths n) (stage (p, s) j n 0) (a + 1) ⟨by omega, by
      show a + 1 ≤ code.tiles.length; omega⟩ ⟨b, hb4⟩ j' hjn
  have hcn : c.n = n := rfl
  rw [hcn, hkey, hbit] at hW
  have hW' := Option.some.inj hW
  have ht : (stage (p, s) j n 0).t = some j := by
    simp [stage, CarriedWord.cursorMarks]
  rw [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ht] at hW'
  exact (Option.some.inj hW'.2).symm

/-! ## 5. The chain interface -/

/-- **The transport facts of the outgoing chain** (transport proof §2.3 `O[ρ, bay]`, §1.6):
the root-indexed static invariant `O`, created at an anchored canonical root's FAN gate,
preserved along outgoing source edges, and at the TDN.12 → Q6 handoff delivering the spent
`outMarks` word of the root's record `chosen + 1` on the root's side into a receiver whose block
is one `segDir` step from the sender block.  Instance: `R5StarOutgoingEnvelope` (an earlier draft TWD). -/
structure ChainFacts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  O : R5StarOutgoingSource.Dispatch.Root → ℕ → R5StarOutgoingSource.Occurrence → Prop
  entry : ∀ (φ : R5StarOutgoingSource.Dispatch.Occurrence) (x : R5StarOutgoingSource.Occurrence),
    R5StarOutgoingSource.Dispatch.OutgoingSuccessor φ x →
    R5StarDispatchAnchor.AnchoredRoot code hcode hseed φ.source.root →
    R5StarDispatchAnchor.CanonicalRoot code hcode φ.source.root → ∃ bay, O φ.source.root bay x
  step : ∀ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ)
    (x y : R5StarOutgoingSource.Occurrence),
    R5StarOutgoingSource.SourceSuccessor x y → O ρ bay x → O ρ bay y
  owner : ∀ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ) (x : R5StarOutgoingSource.Occurrence),
    O ρ bay x → x.owner = ρ.word.sender
  envelope : ∀ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ)
    (x : R5StarOutgoingSource.Occurrence), O ρ bay x →
    R5StarRootOwnership.EnvelopeAt code.tiles.length x.owner True x.position
  handoff : ∀ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ)
    (x : R5StarOutgoingSource.Occurrence) (r : ReceiverContext code),
    O ρ bay x →
    x.source.handoff x.frame = some (.q6 r.original true r.firstFrame) →
    ∃ (dig : Bool × Bool) (k : ℕ),
      r.original.bits = true :: bits (render (R5ChainWord.spentContent k
        (CarriedWordSelection.codeContent code hcode dig
          (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)))
        (outMarks ρ.side (CarriedWordSelection.codeContent code hcode dig
          (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length))
          (ρ.chosen.val + 1))) ∧
      Position.translate (CarriedWordSelection.segDir (outSide ρ.side (digVal dig))).step
        r.receiver = ρ.word.sender

/-! ## 6. The invariant -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Backed below `o`**: every cell is a seed cell or is placed by a strict raw ancestor of `o`. -/
def BackedBelow (raw : RawSkeleton history) (o : history.NonseedOccurrence) {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) : Prop :=
  ∀ cell ∈ w.cells,
    (simulator code hcode hseed).seed (cellPos block cell) ≠ none ∨
    ∃ a : history.NonseedOccurrence,
      (history.placement a).position = cellPos block cell ∧ Anc raw a o ∧
        history.rank a < history.rank o

theorem BackedBelow.of_backed {a o : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : Backed raw a w) (hanc : Anc raw a o) (hlt : history.rank a < history.rank o) :
    BackedBelow raw o w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx.trans hanc, lt_of_le_of_lt (anc_rank_le hx) hlt⟩

theorem BackedBelow.trans {o o' : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : BackedBelow raw o w) (hanc : Anc raw o o') : BackedBelow raw o' w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx, hlt⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx.trans hanc, lt_of_lt_of_le hlt (anc_rank_le hanc)⟩

theorem BackedBelow.toBacked {o : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : BackedBelow raw o w) : Backed raw o w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx, -⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx⟩

/-- **(ii) `SrcEnc`**: the receiver's input encodes a row, Q6 restores the pristine counters,
and the source tile has an exact witness one `segDir` step away, backed by ancestors of `head`. -/
def SrcEnc (raw : RawSkeleton history) (head : history.NonseedOccurrence)
    (r : ReceiverContext code) : Prop :=
  ∃ (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length),
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1 r.original.bits p s ∧
    r.selectWord.bits = R5SelectPayload.rowWord code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
      p s ∧
    ∃ b : Position 2, b = Position.translate (CarriedWordSelection.segDir s).step r.receiver ∧
      ∃ w : ExactDecoderWitness code hcode hseed finish b (CarriedWordSelection.recTile code p hp),
        BackedBelow raw head w

/-- **(i), (iii) at a dispatch root**: anchored, canonical, and the sender's Commit of the record
`chosen + 1` at the sender block, backed by ancestors of `o`. -/
def DispatchInv (raw : RawSkeleton history) (o : history.NonseedOccurrence)
    (ρ : R5StarOutgoingSource.Dispatch.Root) : Prop :=
  R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ ∧
  R5StarDispatchAnchor.CanonicalRoot code hcode ρ ∧
  ∃ (a : ℕ) (ha : 1 ≤ a ∧ a ≤ code.tiles.length), a = ρ.chosen.val + 1 ∧
    ∃ b : Position 2, b = ρ.word.sender ∧
      ∃ w : ExactDecoderWitness code hcode hseed finish b (CarriedWordSelection.recTile code a ha),
        BackedBelow raw o w

/-- The invariant at a registered source. -/
def InvAt (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (o : history.NonseedOccurrence) : AuthSource code hcode hseed → Prop
  | .receiver r _ =>
      ∃ head : history.NonseedOccurrence, Anc raw head o ∧
        (∃ (col : Fin r.original.bits.length) (idx : Fin (r.q6Moves col).length),
          (ancestry.registration head).source = .receiver r (.q6 col idx) ∧
          col.val = 0 ∧ idx.val = 0) ∧
        SrcEnc raw head r
  | .selectStation _ _ => True
  | .selectReturn _ _ => True
  | .dispatch d => DispatchInv raw o d.source.root
  | .outgoing x =>
      ∃ (ρ : R5StarOutgoingSource.Dispatch.Root) (bay : ℕ) (φ : history.NonseedOccurrence)
        (φd : R5StarOutgoingSource.Dispatch.Occurrence),
        (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ o ∧
        F.O ρ bay x

/-! ## 7. The induction -/

/-- **The joint sender induction, setting A.** -/
theorem inv_all (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw) :
    ∀ o : history.NonseedOccurrence, InvAt F ancestry o (ancestry.registration o).source := by
  intro o
  induction hn : history.rank o using Nat.strong_induction_on generalizing o with
  | _ n ih =>
  rcases ancestry.source_edge o with hinit | ⟨parent, href, hedge⟩
  · -- the seed anchor
    generalize hs : (ancestry.registration o).source = s at hinit ⊢
    cases s with
    | receiver r role =>
      cases role with
      | q6 col idx =>
        obtain ⟨anchor, hword, hrecv, -, -, -, -, -, hcol, hidx⟩ := hinit
        refine ⟨o, Relation.ReflTransGen.refl, ⟨col, idx, hs, hcol, hidx⟩, ?_⟩
        obtain ⟨hp, hpos, w, hcells⟩ := seed_witness (hcode := hcode) history anchor.branch
        refine ⟨(false, false), (nativeSeedInput code hseed).tileId + 1,
          MacroSeedR5Lane.sideIdx anchor.branch, hp, ?_, selectWord_seed r anchor.branch hword,
          (nativeSeedInput code hseed).origin, ?_, w, ?_⟩
        · rw [hword]; exact R5StarSeedReceiver.seed_word_encodes code hcode hseed anchor.branch
        · rw [hrecv]; exact hpos.symm
        · intro cell hcell
          exact Or.inl (hcells cell hcell)
      | _ => simp only [AuthSource.Initial] at hinit
    | _ => simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent o := href
    have hlt := parentOf_rank_lt hpc
    have ihp := ih _ (hn ▸ hlt) parent rfl
    have hedge0 := hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge hedge0 ihp
    generalize hs : (ancestry.registration o).source = s at hedge hedge0 ⊢
    cases hedge with
    | receiver r before after edge =>
      obtain ⟨head, hanc, hhead, henc⟩ := ihp
      exact ⟨head, hanc.tail hpc, hhead, henc⟩
    | receiverSelect => trivial
    | selectStation => trivial
    | selectReset => trivial
    | selectReturn => trivial
    | selectDispatch before choice after root phase column trace piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      -- the SELECT return and its receiver
      obtain ⟨src, context, index, hrs, hsrc, hwctx, hsctx, hodd, hfctx⟩ :=
        R5StarSelectInput.select_return_input ancestry parent before choice hps
      have hA : R5StarDispatchAnchor.AnchoredRoot code hcode hseed after.source.root :=
        R5StarDispatchAnchor.anchoredRoot_entry hedge0 ⟨context, hwctx, hsctx, hodd, hfctx⟩
      have ihs := ih _ (by omega) src rfl
      rw [hsrc] at ihs
      obtain ⟨head, -, -, dig, p, s, hp, hEnc, hsel, -⟩ := ihs
      have hw : before.word.bits = R5SelectPayload.rowWord code hcode dig
          (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length)
          p s := by
        rw [hwctx]; exact hsel
      obtain ⟨hRE, -, hout⟩ := R5StarSelectOutput.rootContent_of_output code hcode root before.exit
        hodd dig p s hp hw word
      have hroot : after.source.root = root := by rw [piece]; rfl
      show DispatchInv raw o after.source.root
      rw [hroot] at hA ⊢
      refine ⟨hA, ⟨dig, hRE⟩, ?_⟩
      -- the sender's Commit at the TAKE of this SELECT row
      have hEncSel : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
          before.word.bits p s := by
        rw [hwctx]
        exact q6Run_head_encodes code hcode _ context.original.bits p s hEnc
      obtain ⟨tk, sr, c, hancTk, hregTk, htake, hsrw, hsrodd, hbit⟩ :=
        return_take_anc ancestry parent before choice hps hodd _ p s hEncSel
      have hEncSr : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
          sr.word.bits p s := by
        rw [hsrw]; exact hEncSel
      obtain ⟨ctx', hw', -, -, k, hk, t, hcol, hcand, -, w', hback'⟩ :=
        take_commit ancestry hregTk htake hsrodd hEncSr
      obtain ⟨hr, ht⟩ := cand_eq_recTile rfl (2 + ctx'.side) hk hcand
      subst ht
      -- the chosen record is the TAKE's site record
      have htie : k % code.tiles.length = root.chosen.val := by
        apply chosen_of_site dig p s root.chosen.val k hk
        rw [← hout, ← hcol]
        exact hbit
      have hblock : ctx'.receiver = root.word.sender := by
        have h1 : sr.word.sender = ctx'.receiver := by rw [hw']; rfl
        rw [← h1, hsrw, sender]
      exact ⟨k % code.tiles.length + 1, hr, by omega, ctx'.receiver, hblock, w',
        BackedBelow.of_backed hback' (hancTk.tail hpc)
          (lt_of_le_of_lt (anc_rank_le hancTk) hlt)⟩
    | dispatch before after edge =>
      obtain ⟨hA, hC, a, ha, haeq, b, hb, w, hw⟩ := ihp
      show DispatchInv raw o after.source.root
      rw [← R5StarDispatchAnchor.root_of_successor edge]
      exact ⟨hA, hC, a, ha, haeq, b, hb, w, hw.trans (Relation.ReflTransGen.single hpc)⟩
    | dispatchOutgoing before after edge =>
      obtain ⟨hA, hC, -⟩ := ihp
      obtain ⟨bay, hO⟩ := F.entry before after edge hA hC
      exact ⟨before.source.root, bay, parent, before, hps, rfl, Relation.ReflTransGen.single hpc,
        hO⟩
    | outgoing before after edge =>
      obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := ihp
      exact ⟨ρ, bay, φ, φd, hφ, hroot, hanc.tail hpc, F.step ρ bay before after edge hO⟩
    | outgoingReceiver before context column index target last gate firstColumn first =>
      obtain ⟨ρ, bay, φ, φd, hφ, hroot, hancφ, hO⟩ := ihp
      obtain ⟨dig, k, hbits, hgeo⟩ := F.handoff ρ bay before context hO target
      have hφlt : history.rank φ < n := by
        have := anc_rank_le hancφ
        omega
      have ihφ := ih _ hφlt φ rfl
      rw [hφ] at ihφ
      change DispatchInv raw φ φd.source.root at ihφ
      rw [hroot] at ihφ
      obtain ⟨-, -, a, ha, haeq, b, hb, w, hback⟩ := ihφ
      rw [← haeq] at hbits
      refine ⟨o, Relation.ReflTransGen.refl, ⟨column, index, hs, firstColumn, first⟩, dig, a,
        outSide ρ.side (digVal dig), ha, encodes_delivered dig k a ρ.side ha hbits,
        selectWord_delivered context dig k a ρ.side hbits, b, hb.trans hgeo.symm, w, ?_⟩
      exact hback.trans (hancφ.tail hpc)

/-! ## 8. Consumers -/

/-- An occurrence not at the event's position is present in the BEFORE state. -/
theorem present_before {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} (x : history.NonseedOccurrence)
    (hne : (history.placement x).position ≠ event.position) :
    before.1 (history.placement x).position = some (history.placement x).tile := by
  have h := history.nodeAtFinal x
  rw [Tile.Section4.K7.event_after_raw_eq_place event, Configuration.place_of_ne _ _ hne] at h
  exact h

/-- **The residual of `first_decode_legality`** (`R5StarFirstDecodeReduced.TravelSourceEncoded`)
from the sender induction: every receiver of the AFTER history fed by an earlier TRAVEL route has an
encoded source whose exact witness is already in the BEFORE state. -/
theorem travelSourceEncoded (F : ChainFacts code hcode hseed) (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate) :
    R5StarFirstDecodeReduced.TravelSourceEncoded code hcode hseed := by
  intro before after event hbefore history raw ancestry _materials src context index hsrc _htravel
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨head, hanc, ⟨col, idx, hhead, -, -⟩, dig, p, s, hp, hEnc, -, b, hb, w, hback⟩ := hinv
  refine ⟨p, s, hEnc, ?_⟩
  have hsub : Configuration.IsSubconfiguration before.1 after.1 := by
    intro q t h
    rw [Tile.Section4.K7.event_after_raw_eq_place event]
    by_cases hq : q = event.position
    · subst hq; rw [event.canAttach.2.1] at h; exact absurd h (by simp)
    · rw [Configuration.place_of_ne _ _ hq]; exact h
  -- a present occurrence below `src` of which `head` is an ancestor
  have hchild : ∃ child : history.NonseedOccurrence, Anc raw head child ∧
      before.1 (history.placement child).position = some (history.placement child).tile := by
    by_cases hne : (history.placement src).position = event.position
    · have hne' : head ≠ src := by
        intro heq
        rw [heq, hsrc] at hhead
        cases hhead
      rcases hanc.cases_tail with heq | ⟨c, hhc, hcs⟩
      · exact absurd heq.symm hne'
      · refine ⟨c, hhc, present_before event c ?_⟩
        intro hcpos
        have hadj := (raw.parent src).adjacent
        obtain ⟨hp', -⟩ := parentOf_node raw hcs
        rw [hp', hcpos, ← hne] at hadj
        have hstep : (raw.parent src).direction.step = 0 := by
          have := congrArg (fun q => q - (history.placement src).position) hadj
          simpa [Position.translate] using this
        exact Direction.step_ne_zero _ hstep
    · exact ⟨src, hanc, present_before event src hne⟩
  obtain ⟨child, hhc, hpres⟩ := hchild
  have hpres : ∀ cell ∈ w.cells, before.1 (cellPos b cell) ≠ none := by
    intro cell hcell
    rcases hback cell hcell with hseedc | ⟨a, hapos, haanc, -⟩
    · intro hnone
      cases hsc : (simulator code hcode hseed).seed (cellPos b cell) with
      | none => exact hseedc hsc
      | some τ =>
        have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore _ _ hsc
        rw [hnone] at this
        cases this
    · have := ancestor_present_producible htemp valid raw before hbefore hsub (haanc.trans hhc) hpres
      rw [hapos] at this
      rw [this]
      exact Option.some_ne_none _
  rw [← hb]
  exact (w.of_present before hsub hpres).represented_eq

/-- **`CdInputEncoded`** (consumer 2). -/
theorem cdInputEncoded (F : ChainFacts code hcode hseed) :
    R5StarTakeDecode.CdInputEncoded code hcode hseed := by
  intro st placements run raw ancestry _materials src context index hsrc
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, -, p, s, -, hEnc, -⟩ := hinv
  exact ⟨p, s, hEnc⟩

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    R5StarDispatchAnchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

#print axioms seedCB_widths
#print axioms encodes_delivered
#print axioms selectWord_delivered
#print axioms selectWord_seed
#print axioms seed_witness
#print axioms chosen_of_site
#print axioms inv_all
#print axioms travelSourceEncoded
#print axioms cdInputEncoded
#print axioms rootsCanonical

end Tile.Section4.Round3.R5StarSenderPrime
