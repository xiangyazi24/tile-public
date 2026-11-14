/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5DeliveryPayload
import Tile.Section4.Round3.R5StarSenderPrime
import Tile.Section4.Round3.R5StarReceiverCube

/-!
# The receiver context of a delivered word (transport proof §2.4, `deliveredContext`)

The delivery half of `colored_one_step` ends with a fresh odd HEAD at the block `y` on the side
facing the sender.  The receiver half runs the receiver program of the context that this HEAD
roots.  This module builds that context as an actual `R5StarSource.ReceiverContext`:

* `completedInput_shape`: the completed TDN.12 input (`R5DeliveryPayload.completedInput`) has the
  R5 shape at target size `n` (the delivered-context shape lemma, the source analysis §6);
* `castInput`: a `DeliveredInput` moved along equalities of its two size parameters, with
  definitionally unchanged data;
* `deliveredContext y side gate head job version w dig u`: receiver `y`, side `side`, original
  word the completed artifact `completedWord n w dig u` sent from `(incoming y side).1`;
* its word facts: `deliveredContext_original_bits`, `deliveredContext_encodes` (the input
  encodes the record `tileIdx u + 1` on `outSide (-w) (digVal dig)`), and
  `deliveredContext_selectWord` (Q6 restores the pristine counters:
  `selectWord.bits = rowWord dig (seedCB n) (seedProbe n) (tileIdx u + 1) (outSide (-w) (digVal dig))`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarDeliveredContext

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Side)
open CarriedWord (render digVal outMarks outSide)
open CarriedWordSelection (codeContent)
open MacroSeedR5Word (seedCB seedProbe)
open R5SelectSiteIndex (bits)
open Q6serChainJoin (DeliveredInput)
open R5PayloadScale (r5C r5M R5Shape)
open R5StarSource (ReceiverContext receiverC receiverM receiverProbe)

noncomputable section

/-! ## 1. The R5 shape of the completed input -/

/-- The data fields of the completed input, by unfolding only `completedInput`. -/
theorem completedInput_counter0 (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (R5DeliveryPayload.completedInput code hcode n hn w dig u).counter0 =
      (R5DeliveryPayload.completedContent code hcode n dig).cb.headD [] := by
  unfold R5DeliveryPayload.completedInput; rfl

theorem completedInput_fields (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (R5DeliveryPayload.completedInput code hcode n hn w dig u).fields =
      (R5DeliveryPayload.completedContent code hcode n dig).cb.tail.map fun x => (false, x) := by
  unfold R5DeliveryPayload.completedInput; rfl

theorem completedInput_ds (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (R5DeliveryPayload.completedInput code hcode n hn w dig u).ds = seedProbe n := by
  unfold R5DeliveryPayload.completedInput; rfl

/-- **Delivered shape.** The completed TDN.12 input has the R5 shape at target size `n`: a first
counter and fourteen further counters of the native width, the body of `4n² + 5n + 1` symbols and
the native probe. The body count is read off the proved full length. -/
theorem completedInput_shape (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    R5Shape n (R5DeliveryPayload.completedInput code hcode n hn w dig u).counter0
      (R5DeliveryPayload.completedInput code hcode n hn w dig u).fields
      (R5DeliveryPayload.completedInput code hcode n hn w dig u).body
      (R5DeliveryPayload.completedInput code hcode n hn w dig u).ds := by
  -- the counters of the completed content
  have hcb : ∀ x ∈ (R5DeliveryPayload.completedContent code hcode n dig).cb,
      x.length = (ScaleR5.widths n).1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := R5RawOffered.spend_len hx
    exact hxy.trans (R5RawOffered.seedCB_width n hy)
  have hlen : (R5DeliveryPayload.completedContent code hcode n dig).cb.length = 15 := by
    simp only [R5DeliveryPayload.completedContent, R5ChainWord.spentContent, codeContent,
      R5ChainWord.length_spend]
    exact (R5SeedInput.seed_framed code hcode n).1
  have hc0 : (R5DeliveryPayload.completedInput code hcode n hn w dig u).counter0.length =
      (ScaleR5.widths n).1 := by
    rw [completedInput_counter0]
    cases hc : (R5DeliveryPayload.completedContent code hcode n dig).cb with
    | nil => rw [hc] at hlen; simp at hlen
    | cons x xs =>
      exact hcb x (by rw [hc]; exact List.mem_cons_self)
  have hfw : ∀ f ∈ (R5DeliveryPayload.completedInput code hcode n hn w dig u).fields,
      f.2.length = (ScaleR5.widths n).1 := by
    intro f hf
    rw [completedInput_fields] at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact hcb x (List.mem_of_mem_tail hx)
  have hds : (R5DeliveryPayload.completedInput code hcode n hn w dig u).ds.length =
      (ScaleR5.widths n).2 := by
    rw [completedInput_ds, seedProbe, R5Params.paddedBitsLE_length]
  have hfc := (R5DeliveryPayload.completedInput code hcode n hn w dig u).fields_length
  have hfull := (R5DeliveryPayload.completedInput code hcode n hn w dig u).full_length
  rw [R5PayloadScale.deliveredWord_length _ _ _ _ _ _ _ _ hfw, hc0, hfc, hds,
    R5PayloadScale.r5C_add_two] at hfull
  unfold ScaleR5.wordLengthR5 ScaleR5.wordLength at hfull
  refine ⟨hc0, hfc, hfw, ?_, hds⟩
  omega

/-! ## 2. Moving a delivered input along its size parameters -/

/-- The same delivered input at equal size parameters; every data field is literally kept. -/
def castInput {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M) :
    DeliveredInput C' M' where
  d0 := I.d0
  d1 := I.d1
  mark := I.mark
  counter0 := I.counter0
  fields := I.fields
  body := I.body
  ds := I.ds
  fields_length := I.fields_length
  digits_nonempty := I.digits_nonempty
  full_length := hC ▸ I.full_length
  probe_length := hM ▸ I.probe_length

theorem castInput_word {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M) :
    (castInput hC hM I).word = I.word := rfl

section CastFields
variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)
theorem castInput_counter0 : (castInput hC hM I).counter0 = I.counter0 := rfl
theorem castInput_fields : (castInput hC hM I).fields = I.fields := rfl
theorem castInput_body : (castInput hC hM I).body = I.body := rfl
theorem castInput_ds : (castInput hC hM I).ds = I.ds := rfl
end CastFields

theorem receiverC_eq (n : ℕ) : receiverC n = r5C n := by unfold receiverC; rfl

theorem receiverM_eq (n : ℕ) : receiverM n = r5M n := by unfold receiverM; rfl

/-! ## 3. The delivered context -/

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- The completed input at the receiver's size parameters. -/
def deliveredInput (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    DeliveredInput (receiverC code.tiles.length) (receiverM code.tiles.length) :=
  castInput (receiverC_eq code.tiles.length).symm (receiverM_eq code.tiles.length).symm
    (R5DeliveryPayload.completedInput code hcode code.tiles.length rfl w dig u)

theorem deliveredInput_eq (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    deliveredInput hcode w dig u =
      castInput (receiverC_eq code.tiles.length).symm (receiverM_eq code.tiles.length).symm
        (R5DeliveryPayload.completedInput code hcode code.tiles.length rfl w dig u) := by
  unfold deliveredInput; rfl

theorem deliveredInput_word (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    (deliveredInput hcode w dig u).word =
      R5DeliverySource.completedWord code hcode code.tiles.length w dig u := by
  rw [deliveredInput_eq, castInput_word]
  have h := R5DeliveryPayload.completedPayload_val code hcode code.tiles.length rfl w dig u
  unfold R5DeliveryPayload.completedPayload R5ServiceInstallLayout.Payload.ofInput at h
  exact h

theorem deliveredInput_shape (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    R5Shape code.tiles.length (deliveredInput hcode w dig u).counter0
      (deliveredInput hcode w dig u).fields (deliveredInput hcode w dig u).body
      (deliveredInput hcode w dig u).ds := by
  rw [deliveredInput_eq, castInput_counter0, castInput_fields, castInput_body, castInput_ds]
  exact completedInput_shape code hcode code.tiles.length rfl w dig u

theorem deliveredInput_ds (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    (deliveredInput hcode w dig u).ds = receiverProbe code.tiles.length := by
  rw [deliveredInput_eq, R5StarReceiverCube.receiverProbe_eq, castInput_ds]
  exact completedInput_ds code hcode code.tiles.length rfl w dig u

/-- **`deliveredContext`** (transport proof §2.4): the receiver context rooted at a fresh HEAD of
`y` on side `side`, whose original word is the completed artifact `completedWord n w dig u` sent
by the incoming neighbour `(incoming y side).1`, retained with anchor `gate`, job `job` and
version `version`; `head` is the HEAD's reference. -/
def deliveredContext (y : Position 2) (side : Fin 4) (gate head : R5StarOutgoingSource.EntryRef)
    (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    ReceiverContext code where
  receiver := y
  side := side
  original := ⟨(R5ServiceInstallLayout.incoming y side).1, gate, job, version,
    R5DeliverySource.completedWord code hcode code.tiles.length w dig u⟩
  gate := gate
  head := head
  fields := deliveredInput hcode w dig u
  word_eq := (deliveredInput_word hcode w dig u).symm
  sender_eq := rfl
  shape := deliveredInput_shape hcode w dig u
  probe_eq := deliveredInput_ds hcode w dig u

variable (y : Position 2) (side : Fin 4) (gate head : R5StarOutgoingSource.EntryRef)
  (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))

theorem deliveredContext_receiver :
    (deliveredContext hcode y side gate head job version w dig u).receiver = y := rfl

theorem deliveredContext_side :
    (deliveredContext hcode y side gate head job version w dig u).side = side := rfl

theorem deliveredContext_sender :
    (deliveredContext hcode y side gate head job version w dig u).original.sender =
      (R5ServiceInstallLayout.incoming y side).1 := rfl

theorem deliveredContext_original_bits :
    (deliveredContext hcode y side gate head job version w dig u).original.bits =
      R5DeliverySource.completedWord code hcode code.tiles.length w dig u := rfl

/-- The HEAD reader site of the delivered context is the lane cell `(-1,1,1)` of the incoming
edge `incoming y side`. -/
theorem deliveredContext_headPosition :
    (deliveredContext hcode y side gate head job version w dig u).headPosition =
      R5LaneR5.laneCell code.tiles.length (R5ServiceInstallLayout.incoming y side)
        (Tile.Checker.TreeStock.pos (-1) 1 1) := rfl

/-- The original word of the delivered context, as the spent `outMarks` word of the pristine
content. -/
theorem deliveredContext_bits_render :
    (deliveredContext hcode y side gate head job version w dig u).original.bits =
      true :: bits (render (R5ChainWord.spentContent (digVal dig)
        (codeContent code hcode dig (seedCB code.tiles.length) (seedProbe code.tiles.length)))
        (outMarks (-w) (codeContent code hcode dig (seedCB code.tiles.length)
          (seedProbe code.tiles.length)) (R5WordCodec.tileIdx code u + 1))) := by
  rw [deliveredContext_original_bits, R5DeliverySource.completedWord_eq]

/-- **The delivered input encodes its record.** For `u` in the inventory, the original word
encodes the record `tileIdx u + 1` on the OUT LIVE segment `outSide (-w) (digVal dig)`. -/
theorem deliveredContext_encodes (hu : u ∈ code.tileFinset) :
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      (deliveredContext hcode y side gate head job version w dig u).original.bits
      (R5WordCodec.tileIdx code u + 1) (outSide (-w) (digVal dig)) := by
  have hlt := (R5WordCodec.tileOfId_tileIdx code hu).1
  exact R5StarSenderPrime.encodes_delivered (code := code) (hcode := hcode) dig (digVal dig)
    (R5WordCodec.tileIdx code u + 1) (-w) ⟨by omega, by omega⟩
    (deliveredContext_bits_render hcode y side gate head job version w dig u)

/-- **Q6 restoration on the delivered context** (the source analysis §6, `selectWord_rowWord` for the
delivered word): the normalized SELECT word is the pristine row word. -/
theorem deliveredContext_selectWord :
    (deliveredContext hcode y side gate head job version w dig u).selectWord.bits =
      R5SelectPayload.rowWord code hcode dig (seedCB code.tiles.length)
        (seedProbe code.tiles.length) (R5WordCodec.tileIdx code u + 1)
        (outSide (-w) (digVal dig)) :=
  R5StarSenderPrime.selectWord_delivered (hcode := hcode) _ dig (digVal dig)
    (R5WordCodec.tileIdx code u + 1) (-w)
    (deliveredContext_bits_render hcode y side gate head job version w dig u)

end

#print axioms completedInput_shape
#print axioms castInput
#print axioms deliveredInput
#print axioms deliveredInput_word
#print axioms deliveredContext
#print axioms deliveredContext_headPosition
#print axioms deliveredContext_bits_render
#print axioms deliveredContext_encodes
#print axioms deliveredContext_selectWord

end Tile.Section4.Round3.R5StarDeliveredContext
