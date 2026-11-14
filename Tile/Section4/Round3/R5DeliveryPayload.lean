/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5DeliverySource

@[expose] public section


/-!
# Typed payloads for normalized completed chain artifacts

The construction preserves the copy's D bits, spends the actual chain counter
range, and retains OUT's LIVE record. The existing rendered-word length formula
and counter-width preservation establish both delivered-input length couplings.
This constructs a payload witness, not a world publication or running job.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5DeliveryPayload

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side)
open CarriedWord
open CarriedWordSelection (codeContent)
open MacroSeedR5Word (seedCB seedProbe)
open R5SelectSiteIndex (bits bits_cons bits_append bits_nil)
open PassDriverSelect (enc encF)
open Q6serWord (bitSym sepSym pairsIn fieldsIn)
open Q6serTriggerWord
open Q6serChainJoin (DeliveredInput)
open R5ServiceInstallLayout (Payload)
open R5PayloadScale
open R5SeedInput (toBody BodyOK bits_body recsFrom_body bits_cnts bits_cbSyms_none)

/-- Clear counter marks permit the delivered-word decomposition with arbitrary D bits. -/
theorem bits_render_eq_digits (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hb : mk.bstar = none) (hd : mk.bdag = none)
    {c₀ : List (Bool × Bool)} {cs : List (List (Bool × Bool))} (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      deliveredWord c.dig.1 c.dig.2 false c₀ (cs.map fun x => (false, x))
        ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) c.probe := by
  have hbody : bits (Sym.B false false :: recsFrom c mk 1 c.n) =
      bodyBits ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) := by
    apply bits_body
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
    · exact recsFrom_body c mk 1 c.n x hx
  have hP : bits (c.probe.map Sym.P) = probeBits c.probe := by
    induction c.probe with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, bits_cons, ih]; simp [probeBits, encF, bitSym]
  have hcbits : bits (cbSyms none 0 c.cb) =
      sepSym false ++ pairsIn c₀ ++ fieldsIn (cs.map fun x => (false, x)) := by
    rw [hcb, cbSyms, bits_cons, bits_append, bits_cnts, bits_cbSyms_none]
    simp [encF, sepSym]
  simp only [render, preSyms, postSyms, hs, hb, hd, bits_append, bits_cons, bits_nil,
    List.cons_append, List.nil_append, hcbits, hP, deliveredWord, deliveredTail, counterBlock,
    probeTail, List.append_assoc, List.cons.injEq, true_and]
  rw [← hbody, bits_cons]
  simp [encF, enc, dirSym, sepSym, endSym]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)

/-- The completed chain's content, including its retained D bits. -/
def completedContent (dig : Bool × Bool) : Content :=
  R5ChainWord.spentContent (digVal dig) (codeContent code hcode dig (seedCB n) (seedProbe n))

/-- OUT's actual LIVE mark, before and after spending the counters. -/
def completedMarks (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : Marks :=
  outMarks (-w) (codeContent code hcode dig (seedCB n) (seedProbe n))
    (R5WordCodec.tileIdx code u + 1)

theorem cb_length (dig : Bool × Bool) :
    (completedContent code hcode n dig).cb.length = 15 := by
  simp [completedContent, R5ChainWord.spentContent, codeContent,
    R5ChainWord.length_spend, seedCB, MacroSeedR5Word.seedCounters_length]

private theorem cb_cons (dig : Bool × Bool) :
    (completedContent code hcode n dig).cb =
      (completedContent code hcode n dig).cb.headD [] ::
        (completedContent code hcode n dig).cb.tail := by
  have h := cb_length code hcode n dig
  cases hc : (completedContent code hcode n dig).cb with
  | nil => rw [hc] at h; simp at h
  | cons x xs => simp

/-- Spending counter digits and retaining arbitrary D bits preserve the full R5 length. -/
theorem completedWord_length (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (R5DeliverySource.completedWord code hcode n w dig u).length = ScaleR5.wordLengthR5 n := by
  have hwf : (completedContent code hcode n dig).WF :=
    CarriedWordSelection.codeContent_wf code hcode dig (seedCB n) (seedProbe n)
  have h := R5SelectFits.len_render (completedContent code hcode n dig) hwf
    (ScaleR5.widths n).1 (cb_length code hcode n dig)
    (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := R5RawOffered.spend_len hx
      exact hxy.trans (R5RawOffered.seedCB_width n hy))
    (completedMarks code hcode n w dig u)
  have hp : (completedContent code hcode n dig).probe.length = (ScaleR5.widths n).2 := by
    simp [completedContent, R5ChainWord.spentContent, codeContent, seedProbe]
  have hc : (completedContent code hcode n dig).n = n := by
    simp [completedContent, R5ChainWord.spentContent, codeContent, hn]
  rw [hp, hc] at h
  rw [R5DeliverySource.completedWord_eq]
  change (true :: bits (render (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u))).length = _
  simp only [List.length_cons]
  rw [ScaleR5.wordLengthR5]
  omega

/-- The normalized completed word has the exact delivered-word grammar. -/
theorem completedWord_eq_delivered (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    let c := completedContent code hcode n dig
    let mk := completedMarks code hcode n w dig u
    R5DeliverySource.completedWord code hcode n w dig u =
      deliveredWord dig.1 dig.2 false (c.cb.headD []) (c.cb.tail.map fun x => (false, x))
        ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) (seedProbe n) := by
  dsimp only
  rw [R5DeliverySource.completedWord_eq]
  exact bits_render_eq_digits (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u) rfl rfl rfl (cb_cons code hcode n dig)

/-- Concrete delivered input for the completed artifact, with both length couplings proved. -/
def completedInput (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : DeliveredInput (r5C n) (r5M n) where
  d0 := dig.1
  d1 := dig.2
  mark := false
  counter0 := (completedContent code hcode n dig).cb.headD []
  fields := (completedContent code hcode n dig).cb.tail.map fun x => (false, x)
  body := (Sym.B false false :: recsFrom (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u) 1
    (completedContent code hcode n dig).n).map toBody
  ds := seedProbe n
  fields_length := by simp [cb_length]
  digits_nonempty := (R5SeedInput.seedInput code hcode n 1 0 hn).digits_nonempty
  full_length := by
    rw [← completedWord_eq_delivered, completedWord_length code hcode n hn, r5C_add_two]
  probe_length := (R5SeedInput.seedInput code hcode n 1 0 hn).probe_length

/-- The actual normalized completed artifact as a model payload. -/
def completedPayload (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : Payload (r5C n) (r5M n) :=
  Payload.ofInput (completedInput code hcode n hn w dig u)

/-- The constructed payload retains the exact physical word, not its canonical replacement. -/
theorem completedPayload_val (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (completedPayload code hcode n hn w dig u).1 =
      R5DeliverySource.completedWord code hcode n w dig u := by
  unfold completedPayload Payload.ofInput
  change (completedInput code hcode n hn w dig u).word = _
  unfold DeliveredInput.word
  dsimp only [completedInput]
  exact (completedWord_eq_delivered code hcode n w dig u).symm

/-- Every inventory tile and installed slot have a concrete completed-chain payload witness.
This is artifact inhabitation; no world publication or reachability is asserted. -/
theorem completedPayload_source (hn : code.tiles.length = n) (b : Macro) (w : Side)
    (j : Fin 3) (dig : Bool × Bool)
    (hdig : digVal dig = (RetentionR5Commit.faceIdx (R5ServiceInstallLayout.slotSite j)).val)
    {u : TileType 2 (GluePort code.Label)} (hu : u ∈ code.tileFinset) :
    R5DeliverySource.CompletedChain code hcode n (b, R5ServiceInstallLayout.exitSide w j) u
      (completedPayload code hcode n hn w dig u) :=
  ⟨hu, w, j, dig, hdig, rfl, completedPayload_val code hcode n hn w dig u⟩

end Tile.Section4.Round3.R5DeliveryPayload

#print axioms Tile.Section4.Round3.R5DeliveryPayload.bits_render_eq_digits
#print axioms Tile.Section4.Round3.R5DeliveryPayload.completedWord_length
#print axioms Tile.Section4.Round3.R5DeliveryPayload.completedWord_eq_delivered
#print axioms Tile.Section4.Round3.R5DeliveryPayload.completedPayload_val
#print axioms Tile.Section4.Round3.R5DeliveryPayload.completedPayload_source
