/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Program
public import Tile.Section4.Round3.MacroSeedR5Word
public import Tile.Section4.Round3.R5PayloadScale
public import Tile.Section4.Round3.R5SelectPubSound
public import Tile.Section4.Round3.R5SelectPayload

@[expose] public section


/-!
# P13: the seed words as model payloads, and `SeedInputSound`

* `seedWord_eq_delivered`: the seed word (`MacroSeedR5Word.seedWord`) is the delivered
  Q6SER word `deliveredWord false false false c₀ fs body P` of its own fields: the first
  counter, the fourteen further counters with unmarked separators, the record symbols as
  `BodySymbol`s and the probe digits.  So it is a model payload:
  `seedInput code hcode n r d hn : DeliveredInput (r5C n) (r5M n)` and
  `seedPayload … : Payload (r5C n) (r5M n)` with `(seedPayload …).1 = seedWord …`,
  for a code with `n` tiles.
* `r5SeedWords code hcode n i₀ : Fin 4 → List Bool`: branch `k` carries the word of
  record `i₀ + 1` with `LIVE` on segment `sideIdx k` (the source analysis §1.3: segment `d_k = -k`),
  so `r5SeedWords … (sideIdx s)` is the word with `LIVE` on segment `s`
  (`r5SeedWords_sideIdx`), every word of length `L` (`r5SeedWords_length`).
  `neighbourResidue_r5_words` is A5's `NeighbourResidue` for the program built on them.
* `seedWord_encodes`: the seed word is A7's `rowWord` and `Encodes` its `LIVE` mark;
  `R5SeedCertsR5` adds A7's `seedWord_encodes` field to `R5SeedCerts`,
  `seedInputSound_of_certs` gives `SeedInputSound` for A7's `decodePayload` (the one
  decoder), and `seedWord_encodes_of_words` discharges the field from (i) the seed block
  `y₀` decoding to `code.tileOfId i₀` and (ii) every pre-delivered intake being sent by
  `y₀` with a seed word of record `i₀ + 1`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedInput

open Tile.Simulation
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.CarriedWordSelection (codeContent)
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_cons bits_append bits_nil)
open Tile.Section4.Round3.PassDriverSelect (enc encF)
open Tile.Section4.Round3.Q6serWord (bitSym sepSym pairsIn fieldsIn)
open Tile.Section4.Round3.Q6serTriggerWord
open Tile.Section4.Round3.Q6serChainJoin (DeliveredInput)
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload PayloadWords)
open Tile.Section4.Round3.R5PayloadScale
open Tile.Section4.Round3.MacroSeedR5Word
open Tile.Section4.Paper.SideEncoder (Mark)

/-! ## 1. Symbols as delivered-word pieces -/

/-- A record-part symbol as a `BodySymbol`. -/
def toBody : Sym → BodySymbol
  | Sym.B st dg => .boundary st dg
  | Sym.SEG l => .segment l
  | Sym.flag m em t => .flag (decide (m ≠ Mark.n)) (decide (m = Mark.f)) em t
  | Sym.D x => .direction x
  | _ => .segment false

/-- The symbol encodes as its `BodySymbol`. -/
def BodyOK (x : Sym) : Prop := encF x = bodySymbolBits (toBody x)

theorem bits_body (l : List Sym) (h : ∀ x ∈ l, BodyOK x) : bits l = bodyBits (l.map toBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [bits_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [bodyBits]

theorem flagSyms_body (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark), ∀ x ∈ flagSyms L em t i ms, BodyOK x
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
      · exact flagSyms_body L em t (i + 1) ms x hx

theorem recsFrom_body (c : Content) (mk : Marks) :
    ∀ (a k : ℕ), ∀ x ∈ recsFrom c mk a k, BodyOK x
  | _, 0 => by simp [recsFrom]
  | a, k + 1 => by
      intro x hx
      simp only [recsFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [recSyms, List.mem_cons, segsOf, List.mem_append, segSyms] at hx
        rcases hx with rfl | (((hx | hx) | hx) | hx)
        · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
        all_goals
          rcases hx with rfl | hx
          · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
          · exact flagSyms_body _ _ _ 0 _ x hx
      · exact recsFrom_body c mk (a + 1) k x hx

theorem bits_cnts (c : List (Bool × Bool)) :
    bits (c.map fun x => Sym.cnt x.1 x.2) = pairsIn c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [pairsIn, encF, bitSym]

theorem bits_cbSyms_none : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    bits (cbSyms none i cs) = fieldsIn (cs.map fun c => (false, c))
  | _, [] => by simp [cbSyms, fieldsIn]
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, bits_cnts, bits_cbSyms_none (i + 1) cs]
      simp [fieldsIn, encF, sepSym]

/-- **A rendered word with clear counter marks is a delivered word.** -/
theorem bits_render_eq (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hb : mk.bstar = none) (hd : mk.bdag = none) (hdig : c.dig = (false, false))
    {c₀ : List (Bool × Bool)} {cs : List (List (Bool × Bool))} (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      deliveredWord false false false c₀ (cs.map fun x => (false, x))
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
  simp only [render, preSyms, postSyms, hs, hb, hd, hdig, bits_append, bits_cons, bits_nil,
    List.cons_append, List.nil_append, hcbits, hP, deliveredWord, deliveredTail, counterBlock,
    probeTail, List.append_assoc, List.cons.injEq, true_and]
  rw [← hbody, bits_cons]
  simp [encF, enc, dirSym, sepSym, endSym]

/-! ## 2. The seed word as a payload -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The seed's first counter. -/
def seedC0 (n : ℕ) : List (Bool × Bool) := (seedCB n).headD []

/-- The seed's fourteen further counter fields. -/
def seedFields (n : ℕ) : List (Bool × List (Bool × Bool)) :=
  (seedCB n).tail.map fun x => (false, x)

/-- The seed word's `BodySymbol`s. -/
def seedBody (n r : ℕ) (d : Fin 4) : List BodySymbol :=
  (Sym.B false false :: recsFrom (seedContent code hcode n) (seedMarks r d) 1
    code.tiles.length).map toBody

theorem seedCB_cons (n : ℕ) : seedCB n = seedC0 n :: (seedCB n).tail := by
  have h : (seedCB n).length = 15 := by simp [seedCB, seedCounters_length]
  cases hc : seedCB n with
  | nil => rw [hc] at h; simp at h
  | cons x xs => simp [seedC0, hc]

/-- **The seed word is a delivered Q6SER word.** -/
theorem seedWord_eq_delivered (n r : ℕ) (d : Fin 4) :
    seedWord code hcode n r d =
      deliveredWord false false false (seedC0 n) (seedFields n) (seedBody code hcode n r d)
        (seedProbe n) :=
  bits_render_eq (seedContent code hcode n) (seedMarks r d) rfl rfl rfl rfl (seedCB_cons n)

theorem seedFields_length (n : ℕ) : (seedFields n).length = 14 := by
  simp [seedFields, seedCB, seedCounters_length]

/-- **The seed word as a delivered input** at the R5 parameters, for a code with `n`
tiles. -/
def seedInput (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) :
    DeliveredInput (r5C n) (r5M n) where
  d0 := false
  d1 := false
  mark := false
  counter0 := seedC0 n
  fields := seedFields n
  body := seedBody code hcode n r d
  ds := seedProbe n
  fields_length := seedFields_length n
  digits_nonempty := by
    have := (widths_pos n).2
    intro h
    have h' := congrArg List.length h
    simp [seedProbe] at h'
    omega
  full_length := by
    rw [← seedWord_eq_delivered, seedWord_length code hcode n r d hn, r5C_add_two]
  probe_length := by
    rw [show ProbeWord.rowWord (seedProbe n) 0 = seedProbe n from rfl, ProbeWord.probeWord_length]
    simp [seedProbe, r5M]
    omega

/-- **The seed word as a model payload.** -/
def seedPayload (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) : Payload (r5C n) (r5M n) :=
  Payload.ofInput (seedInput code hcode n r d hn)

theorem seedPayload_val (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) :
    (seedPayload code hcode n r d hn).1 = seedWord code hcode n r d :=
  (seedWord_eq_delivered code hcode n r d).symm

/-! ## 3. The four branch words -/

open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)

/-- **The branch words**: branch `k` carries record `i₀ + 1` with `LIVE` on segment
`sideIdx k` (`d_k = -k`). -/
def r5SeedWords (n i₀ : ℕ) : Fin 4 → List Bool :=
  fun k => seedWord code hcode n (i₀ + 1) (sideIdx k)

theorem sideIdx_sideIdx (s : Fin 4) : sideIdx (sideIdx s) = s := by
  fin_cases s <;> rfl

theorem r5SeedWords_sideIdx (n i₀ : ℕ) (s : Fin 4) :
    r5SeedWords code hcode n i₀ (sideIdx s) = seedWord code hcode n (i₀ + 1) s := by
  simp [r5SeedWords, sideIdx_sideIdx]

theorem r5SeedWords_length (n i₀ : ℕ) (hn : code.tiles.length = n) (k : Fin 4) :
    (r5SeedWords code hcode n i₀ k).length = ScaleR5.wordLengthR5 n :=
  seedWord_length code hcode n _ _ hn

/-- **The branch mask** (the source analysis §1.3): branch `k` is emitted iff segment `sideIdx k`
(`d_k = -k`) of record `i₀ + 1` has a binding mark, i.e. tile `i₀` binds on that side
and the neighbour there has something to read. -/
def r5Mask (i₀ : ℕ) : Fin 4 → Bool :=
  fun k => (CarriedWordSelection.codeTab code hcode (i₀ + 1) (sideIdx k)).any (· != Mark.n)

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {hcode' : code.Valid}

open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.MacroSeedR5Program
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)

/-- **A5's `NeighbourResidue` for the program on the branch words**: the residue word of
side `s` is the seed word of record `i₀ + 1` with `LIVE` on segment `s`. -/
theorem neighbourResidue_r5_words (D : R5CodeData platform index code hcode') {y₀ : Tile.Geometry.Position 2}
    {i₀ tidC : ℕ} {tid : Tile.Geometry.Position 3 → ℕ} (hn : code.tiles.length = D.n)
    (hprog : D.program.seed =
      r5SeedList D.n y₀ (r5Mask code hcode i₀) (r5SeedWords code hcode D.n i₀) tidC tid) :
    R5SeedLaneVacant.NeighbourResidue D.n (slice.embed y₀) D.simulator
      (fun s => seedWord code hcode D.n (i₀ + 1) s) := by
  have h := neighbourResidue_r5 D hprog (r5SeedWords_length code hcode D.n i₀ hn)
  simpa only [r5SeedWords_sideIdx] using h

end Program

/-! ## 4. `SeedInputSound` in A7's form -/

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Tile3 Edge)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice incoming)


open Tile.Section4.Round3.R5SelectPayload (Encodes rowWord decodePayload decodeTile_of_encodes)
open Tile.Section4.Round3.PassDriverSelect (Framed)

/-- The seed word is A7's SELECT-input row (`R5SelectPayload.rowWord`). -/
theorem seedWord_eq_rowWord (n r : ℕ) (d : Fin 4) :
    seedWord code hcode n r d =
      rowWord code hcode (false, false) (seedCB n) (seedProbe n) r d := rfl

/-- The seed probe is `R5Params.probeDs` (the probe `pass_fits_r5` reads). -/
theorem seedProbe_eq (n : ℕ) : seedProbe n = (R5Params.ofTargetSize n).probeDs := rfl

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

/-- **The seed word encodes its `LIVE` mark** (A7's `Encodes`, width `(widths n).1`). -/
theorem seedWord_encodes (n r : ℕ) (d : Fin 4) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) :
    Encodes code hcode (ScaleR5.widths n).1 (seedWord code hcode n r d) r d := by
  refine ⟨hr, (false, false), seedCB n, seedProbe n, seed_framed code hcode n, ?_, rfl⟩
  intro x hx
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-! ## 5. The concrete seed data of the macroseed

The seed block `y₀` sends on side `s` (towards `y₀ + sideStep s`) iff branch
`sideIdx s` is emitted (`r5Mask`).  The edge `(y₀, s)` is `incoming b s'` for exactly one
`(b, s')` (`R5ServiceInstallLayout.eq_incoming_iff`), so the intake of `(b, s')` is
pre-delivered iff `(incoming b s').1 = y₀` and branch `sideIdx (incoming b s').2` is
emitted; its argument carries the seed word of record `i₀ + 1` with `LIVE` on segment
`(incoming b s').2`.

The intake argument type is `(P.fam.intake b s).Args`, abstract in `R5Params`.  The data
take an embedding `toArgs` of payloads into it with `word (toArgs v) = v`; for the concrete
families (`R5FamiliesConcrete.r5Families`, `r5Intake`: `Args := Payload C M`,
`word := id`) it is `fun _ _ v => v` and `hword` is `rfl` (`r5Families_word`). -/

section Data

open Tile.Section4.Round3.R5ServiceInstallLayout (sideStep opp destination receivingSide
  destination_incoming incoming_destination)
open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)

local instance : DecidableEq Macro := fun p q => Fintype.decidablePiFintype p q

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

/-- The pre-delivered intake condition of `(b, s)`: its incoming edge leaves the seed
block `y₀` on an emitted side. -/
def SeedFed (y₀ : Macro) (i₀ : ℕ) (b : Macro) (s : Side) : Prop :=
  (incoming b s).1 = y₀ ∧ r5Mask code hcode i₀ (sideIdx (incoming b s).2) = true

instance (y₀ : Macro) (i₀ : ℕ) (b : Macro) (s : Side) : Decidable (SeedFed code hcode y₀ i₀ b s) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {code hcode}

/-- **`hdec` for the emitted program**: the seed block of `r5SeedList` decodes to the tile
the seed table assigns to `SEEDC`. -/
theorem seedDecode_r5 {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
    {index : PlatformTileIndex platform} (D : R5Witness.R5CodeData platform index code hcode)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) = ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    {y₀ : Macro} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool} {tidC : ℕ}
    {tid : Tile.Geometry.Position 3 → ℕ} {t₀ : TileType 2 (GluePort code.Label)}
    (hprog : D.program.seed = MacroSeedR5Program.r5SeedList D.n y₀ mask words tidC tid)
    (htable : D.seedOf (index.decodeTileId tidC) = some t₀) :
    D.representation.represented slice D.simulator.seedState.1 y₀ = some t₀ := by
  have h := MacroSeedR5Decode.represented_seed_eq
    (MacroSeedR5Program.census_r5 D hcenter hprog htable) y₀
  have hs : D.simulator.seedState.1 = D.simulator.seed := rfl
  rw [hs]
  simpa using h

end Data

/-! ## 6. The codec fact

The model's `WordCodec` (`R5Witness.codec`, the word a parent tile offers on an edge) is not
defined in this file.  The seed side needs one fact of it, stated here as a named
hypothesis: the word the seed tile `code.tileOfId i₀` offers on side `s` is the seed word
of record `i₀ + 1` with `LIVE` on segment `s` (the exit side; `CarriedWordSelection.segDir`).
The concrete codec `R5WordCodec.r5Codec` satisfies it on every side
(`R5WordCodec.seedCodecFact_holds`; `R5SeedCertsR5.seedCodecFact_r5`). -/


end Tile.Section4.Round3.R5SeedInput

#print axioms Tile.Section4.Round3.R5SeedInput.bits_render_eq
#print axioms Tile.Section4.Round3.R5SeedInput.seedWord_eq_delivered
#print axioms Tile.Section4.Round3.R5SeedInput.seedPayload_val
#print axioms Tile.Section4.Round3.R5SeedInput.r5SeedWords_sideIdx
#print axioms Tile.Section4.Round3.R5SeedInput.neighbourResidue_r5_words
#print axioms Tile.Section4.Round3.R5SeedInput.seedWord_encodes
#print axioms Tile.Section4.Round3.R5SeedInput.seedDecode_r5