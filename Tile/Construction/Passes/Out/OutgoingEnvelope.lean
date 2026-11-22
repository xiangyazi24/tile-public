/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingLegs
import Tile.Construction.Transport.BayWord
import Tile.Construction.Passes.Out.Word
import Tile.Construction.Passes.Out.OutgoingParity
import Tile.Construction.Transport.PieceBoxTD
import Tile.Construction.Passes.Lift.Word

/-! # The static outgoing invariant `O` and the outgoing envelope

`docs/r5-transport-proof.md` §2.3: the root-indexed static invariant `O[ρ,bay]` of an outgoing
occurrence, its entry and step lemmas, the envelope (consumer 4,
`Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch`) and ParityOdd.

**The invariant.** `At n ρ bay s idx i ctx frame` says that a run context `ctx` at native frame
`frame` is pass `i` of leg `idx` of the chain of bay `bay` of the root `ρ` (side `s`), with
(O1) the sender of `ρ`, (O2) the leg frame `legFrame n (embed b) s (legAt n bay idx) i` (DELAY:
the entry frame is pass `0`, `i` is the generation), (O3) `i` in the leg's pass range, (O4) the
word of §1 and the control metadata, (O5) the word length `L`, (O6) the DELAY bound, (O7) the
parity `runBit = !ρ.fanParity ⊕ [φ odd]`. The words (§1):

* OUT: `wOut` (W1, `Tile.Construction.Transport.BayWord.bayWord_bits`);
* LIFT₁: `wLift0 = render c_k (outMarks d c_k a)` (W2,
  `Tile.Construction.Passes.Out.Word.bterm_output`);
* LIFT₂, LIFT₃: `wLift` (star on `sTarget k`; W3), copies keep the word, `mode = false`;
* TRAVEL stage `j` pass `q`: `Tile.Construction.Travel.Word.stageWord c_k mk₀ n k j q`, mode `modeAt
  V_j q` (W4: `travel_step`, `travel_exit`, `travel_last`);
* DELAY entering stage `j`: `original = stageWord … j 0`, `mode = D`, generation `≤ G`;
* TDM: `stageWord … j 0`, `mode = false`; TDN: `wFin = render (spentContent k c_k) mk₀`.

**Premise.** W3 (LiftDomain, `docs/r5-transport-proof.md` §1.3, TWB's
`Tile.Construction.Passes.Lift.Word`) is not yet in master; it enters as the two explicit hypotheses
`Lift1Output`, `Lift1Key`. FirstModeD is proved here (`firstModeD`). Every other step is proved. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Select.Select (Framed)
open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame
  SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)
open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)
open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)
open Tile.Construction.Travel.RouteOK (modeAt)
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

/-! ## 1. The words of the chain of bay `bay` -/

/-- The chain content `c_k`: the root content with the chain digits of the bay. -/
def cK (ρ : Root) (bay : Fin 3) : Content := { ρ.content with dig := chainDigits bay }

/-- The OUT marks `mk₀ = outMarks d c_k a`, `a = chosen + 1`. -/
def mk0 (ρ : Root) (bay : Fin 3) : Marks := outMarks ρ.side (cK ρ bay) (ρ.chosen.val + 1)

/-- The OUT word (W1). -/
def wOut (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (cK ρ bay) (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)))

/-- The LIFT₁ word: the OUT output (W2). -/
def wLift0 (ρ : Root) (bay : Fin 3) : List Bool := true :: bits (render (cK ρ bay) (mk0 ρ bay))

/-- The LIFT₂/LIFT₃ word: the LIFT₁ output, star on the chain's first slot (W3). -/
def wLift (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (cK ρ bay) { mk0 ρ bay with sstar := some (sTarget (chainId bay)) })

/-- The TRAVEL word of pass `q` of stage `j` (W4). -/
def wTrv (n : ℕ) (ρ : Root) (bay : Fin 3) (j q : ℕ) : List Bool :=
  stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j q

/-- The delivered word `W_fin` (§1.6). -/
def wFin (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (Tile.Construction.Chain.Word.spentContent (chainId bay) (cK ρ bay))
    { mk0 ρ bay with sstar := none })

/-! ## 2. The parity count `φ` -/

/-- The flipping handoffs of one leg. -/
def segFlips (n : ℕ) (bay : Fin 3) : Seg → ℕ
  | .out => 1
  | .lift => 3
  | .trv j => stageVal n (chainId bay) j + 1
  | .dly _ => 0
  | .tdm _ => 3
  | .tdn => 0

/-- The flipping handoffs before leg `idx`. -/
def phiBase (n : ℕ) (bay : Fin 3) (idx : ℕ) : ℕ :=
  (((segs bay).take idx).map (segFlips n bay)).sum

/-- The pass offset of `φ` inside a leg (DELAY generations do not flip). -/
def passFlips : Seg → ℕ → ℕ
  | .dly _, _ => 0
  | _, i => i

/-- `φ_k(row, i)`: the flipping handoffs before pass `i` of leg `idx` (§2.3 O7). -/
def phi (n : ℕ) (bay : Fin 3) (idx i : ℕ) : ℕ := phiBase n bay idx + passFlips (segAt bay idx) i

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

/-! ## 3. The invariant -/

/-- The leg frame of pass `i` of leg `idx`. -/
def fr (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) : NativeFrame :=
  legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s (legAt n bay idx)
      (i : ℤ)

/-- The per-leg clause of `O` (O2–O4, O6). -/
def Clause (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) (ctx : RunContext) (frame : NativeFrame) :
    Seg → Prop
  | .out => i = 0 ∧ frame = fr n ρ bay s idx i ∧ ctx.kind = .out ρ.side (!ρ.fanParity) ∧
      ctx.word.bits = wOut ρ bay
  | .lift => frame = fr n ρ bay s idx i ∧
      ((i = 0 ∧ (∃ p, ctx.kind = .lift1 p) ∧ ctx.word.bits = wLift0 ρ bay) ∨
       (i = 1 ∧ (∃ p, ctx.kind = .copy p 0 false) ∧ ctx.word.bits = wLift ρ bay) ∨
       (i = 2 ∧ (∃ p, ctx.kind = .copy p 1 false) ∧ ctx.word.bits = wLift ρ bay))
  | .trv j => frame = fr n ρ bay s idx i ∧ i ≤ stageVal n (chainId bay) j ∧
      (∃ p, ctx.kind = .travel p (modeAt (stageVal n (chainId bay) j) i)) ∧
      ctx.word.bits = wTrv n ρ bay j i
  | .dly j => ∃ run : DelayRun, ctx = ⟨run.word, .delay run⟩ ∧ frame = run.frame ∧
      run.entryFrame = fr n ρ bay s idx 0 ∧ run.generation = i ∧ run.mode = .D ∧
      run.original.bits = wTrv n ρ bay j 0 ∧
      run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits
  | .tdm j => frame = fr n ρ bay s idx i ∧ ∃ (h : i < 3) (p : Bool),
      ctx.kind = .tdm ⟨i, h⟩ false p ∧ ctx.word.bits = wTrv n ρ bay j 0
  | .tdn => frame = fr n ρ bay s idx i ∧ ∃ (h : tdnOff bay + i < 12) (p : Bool),
      ctx.kind = .tdn ⟨tdnOff bay + i, h⟩ p ∧ ctx.word.bits = wFin ρ bay

/-- **`At`**: `ctx` at `frame` is pass `i` of leg `idx` of the chain of bay `bay` of `ρ`. -/
def At (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) (ctx : RunContext) (frame : NativeFrame) :
    Prop :=
  idx < len bay ∧ ctx.word.sender = ρ.word.sender ∧
    ctx.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n ∧
    runBit ctx.kind = xor (!ρ.fanParity) (oddB (phi n bay idx i)) ∧
    Clause n ρ bay s idx i ctx frame (segAt bay idx)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`O[ρ,bay]`** (§2.3, O0–O7) on an outgoing occurrence. -/
def O_at (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (ρ : Root) (bay : Fin 3) (x : Occurrence) : Prop :=
  Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ ∧
    Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ ∧
    ∃ s : ℕ, ρ.frame.turn.val = s % 4 ∧
      ∃ idx i, At code.tiles.length ρ bay s idx i x.source.context x.frame

/-- `O x := ∃ ρ bay, O[ρ,bay] x`. -/
def O (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (x : Occurrence) : Prop :=
  ∃ ρ bay, O_at code hcode hseed ρ bay x

/-! ## 4. Facts about a canonical root -/

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem canonical_cb {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode
    ρ) :
    ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.2.2.1

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_cb (ρ : Root) (bay : Fin 3) : (cK ρ bay).cb = ρ.content.cb := rfl

theorem cK_n (ρ : Root) (bay : Fin 3) : (cK ρ bay).n = ρ.content.n := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem anchored_parity {ρ : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ) :
    ρ.parity = false := by
  obtain ⟨_, before, -, -, hodd, -, -, -, -, hp, -⟩ := h
  rw [hp, hodd]

/-- **FirstModeD** (§1.3): the first counter of every chain has a working digit set. -/
theorem firstModeD (n : ℕ) (bay : Fin 3) :
    ((Tile.Construction.Seed.MacroSeedWord.seedCB n).getD (sTarget (chainId bay)) []).any Prod.snd =
        true := by
  have hj : 0 < (chainVals n (chainId bay)).length := by
    rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
  have hs : slot (chainId bay) 0 < 15 := Tile.Construction.Travel.Word.slot_lt n _ 0 hj
  have hslot : slot (chainId bay) 0 = sTarget (chainId bay) := by simp [slot]
  have hany : ∀ c : List (Bool × Bool), c.any Prod.snd =
      Tile.Construction.Travel.RouteOK.anyW c := by
    intro c; induction c with
    | nil => rfl
    | cons x c ih => simp [Tile.Construction.Travel.RouteOK.anyW, ih]
  have hfit : stageVal n (chainId bay) 0 < 2 ^ (Tile.Construction.Travel.Word.pbOf n (chainId bay)
      0).length :=
    (Tile.Construction.Travel.Word.stageOK_canonical ρc mkc n _ 0 hj).fits
  rw [← hslot, Tile.Construction.Travel.Word.seedCB_slot n _ 0 hs, hany,
      Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hfit]
  simpa using (Tile.Construction.Travel.Word.stageVal_pos n _ 0 hj).ne'
where
  ρc : Content := ⟨0, (false, false), [], fun _ _ => [], []⟩
  mkc : Marks := ⟨none, none, none, none, none, none⟩


/-! ## 5. The W3 premise -/

/-- **W3 (Lift1Word), output half** (`docs/r5-transport-proof.md` §1.3, TWB's
`Tile.Construction.Passes.Lift.Word`): LIFT₁ stars the chain's first slot. -/
def Lift1Output : Prop :=
  ∀ (c : Content) (mk : Marks), Framed c → mk.sstar = none →
    (digVal c.dig = 0 ∨ digVal c.dig = 1 ∨ digVal c.dig = 3) →
    Engine.output .lift1 (true :: bits (render c mk)) =
      true :: bits (render c { mk with sstar := some (sTarget (digVal c.dig)) })

/-- **W3 (Lift1Word), key half**: LIFT₁ ends in route key `D` iff the chain's first counter has
a working digit. -/
def Lift1Key : Prop :=
  ∀ (c : Content) (mk : Marks), Framed c → mk.sstar = none →
    (digVal c.dig = 0 ∨ digVal c.dig = 1 ∨ digVal c.dig = 3) →
    Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 (true :: bits (render c mk))) =
      some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T)

/-! ## 6. Small source facts -/

theorem copy_bitRun (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    ∀ (st : (Engine.copy j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.copy j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [copy_bitRun j _ w]
    rfl

theorem copy_output (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  copy_bitRun j _ w

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ (st : (Engine.tdn j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.tdn j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [tdn_bitRun j _ w]
    rfl

theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w :=
  tdn_bitRun j _ w

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem word_write_sender (w : WordVersion) (b : List Bool) : (w.write b).sender = w.sender := rfl
theorem word_write_bits (w : WordVersion) (b : List Bool) : (w.write b).bits = b := rfl

/-- The bay word has the root word's length. -/
theorem fanRun_length : ∀ (st : Tile.Construction.Passes.Fan.Core.State) (w : List Bool),
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun st w).1.length = w.length
  | _, [] => rfl
  | st, b :: w => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun, fanRun_length _ w]

theorem bayWord_length (ρ : Root) (bay : Fin 3) (fork :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    (ρ.bayWord bay fork).bits.length = ρ.word.bits.length := by
  show ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.map
    (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)).length = _
  rw [List.length_map, fanRun_length]
  exact Tile.Construction.Dispatch.Cube.rawPhaseWord_length ρ _

theorem render_len (c : Content) (mk mk' : Marks) :
    (true :: bits (render c mk)).length = (true :: bits (render c mk')).length := by
  simp only [List.length_cons, Tile.Construction.Dispatch.Cube.len_render c mk mk']

theorem stoppable_of_render (c : Content) (mk : Marks) :
    Tile.Construction.Passes.Delay.Generation.Stoppable (true :: bits (render c mk)) := by
  refine ⟨rfl, ?_⟩
  have := Tile.Construction.Dispatch.Cube.six_n_le_render c mk
  simp only [List.length_cons]
  have h6 : 6 ≤ (bits (render c mk)).length := by
    simp only [render, Tile.Construction.Select.SiteIndex.bits_append,
        Tile.Construction.Select.SiteIndex.bits_cons,
      List.length_append]
    have : ∀ a b : Bool, (Tile.Construction.Select.Select.encF
        (Tile.Construction.Passes.Out.CarriedWord.Sym.B a b)).length = 6 := by
      intro a b; cases a <;> cases b <;> rfl
    have := this (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))
    omega
  omega


/-! ## 7. Entry (§2.3 Entry) -/

open Tile.Construction.Chain.Footprint (chain0 chain1 chain3) in
theorem legAt_zero (n : ℕ) (bay : Fin 3) : legAt n bay 0 =
    Tile.Construction.Passes.Out.OutgoingFrames.bayLeg n bay := by
  fin_cases bay <;>
    simp [legAt, chainLegAt, Tile.Construction.Passes.Out.OutgoingLegs.chainOf, chain0, chain1,
        chain3,
      Tile.Construction.Passes.Out.OutgoingFrames.bayLeg,
          Tile.Construction.Passes.Fan.Core.bayZ] <;> norm_num

theorem phi_zero (n : ℕ) (bay : Fin 3) : phi n bay 0 0 = 0 := by
  simp [phi, phiBase, passFlips, Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]

theorem phi_one (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 1 i = 1 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_one, passFlips]
  congr 1
  fin_cases bay <;> rfl

theorem phi_two (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 2 i = 4 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_two, passFlips]
  congr 1
  fin_cases bay <;> rfl

/-- **Entry**: the OUT occurrence started by an `OutgoingSuccessor` of an anchored canonical
root is pass `0` of leg `0` of the bay's chain. -/
theorem o_entry {before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {after : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after)
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed before.source.root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode before.source.root) :
    ∃ bay, O_at code hcode hseed before.source.root bay after := by
  have hg := h.graph
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hg
  split at hg
  next root live bay word side odd column trace hb ha' =>
    obtain ⟨hw, hside, hodd, -, -, hframe, -⟩ := hg
    have hroot : before.source.root = root := by rw [hb]; rfl
    rw [hroot] at ha hc ⊢
    refine ⟨bay, ha, hc, ?_⟩
    obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
    have hturn : root.frame.turn.val = s % 4 := by
      have := congrArg (fun f : NativeFrame => f.turn.val) hs
      simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
      exact this
    have hctx : after.source.context = ⟨root.bayWord bay before.parent, .out root.side
        (!root.fanParity)⟩ := by
      rw [ha']; show (⟨word, .out side odd⟩ : RunContext) = _; rw [hw, hside, hodd]
    refine ⟨s, hturn, 0, 0, ?_⟩
    rw [hctx]
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
    · show (root.bayWord bay before.parent).bits.length = _
      rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
          Tile.Construction.Model.PayloadScale.r5C_add_two]
    · rw [phi_zero]; simp [runBit, oddB]
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
      refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits root bay _⟩
      rw [hframe, hs]
      unfold fr; rw [legAt_zero]; rfl
  next => exact hg.elim

/-! ## 8. Handoffs -/

section Handoff
variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h
theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h
theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h
theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

/-- **OUT → LIFT₁** (`bterm`), with W2. -/
theorem handoff_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    At n ρ bay s 1 0 ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨rfl, hfr, hkind, hbits⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
  cases piece
  case bterm word side odd exit =>
    simp only [SourcePiece.context, RunKind.out.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hout := Tile.Construction.Passes.Out.Word.bterm_output (side := ρ.side)
        (odd := !ρ.fanParity) word (cK ρ bay)
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hbits
      (framed_cK ρ bay) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ ρ.chosen.isLt)
      (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ ρ.chosen.isLt) (Nat.succ_pos _)
          ρ.chosen.isLt exit
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend, ?_, ?_,
        ?_⟩
    · rw [word_write_bits, hout, ← hlen, hbits]; exact render_len _ _ _
    · rw [phi_one]
      simp only [runBit, Tile.Construction.Passes.Out.OutgoingParity.toBool_ofBool]
      cases ρ.fanParity <;> rfl
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one]
      refine ⟨?_, Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩⟩
      · rw [hfr]
        exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                    bay; omega)
          (not_dly_out hseg) hhi hdz
      · rw [word_write_bits, hout]; rfl
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

theorem stageVal_pos' (n : ℕ) (bay : Fin 3) {j : ℕ} (hj : j < (chainVals n (chainId bay)).length) :
    modeAt (stageVal n (chainId bay) j) 0 = .D := by
  simp [modeAt, Tile.Construction.Travel.Word.stageVal_pos n _ j hj]

/-- **LIFT₁ → LIFT₂ → LIFT₃ → TRAVEL**, with W3 and FirstModeD. -/
theorem handoff_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hcases⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg
  rw [phi_one] at hbit
  rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩
  · cases piece
    case lift1 word p' key live =>
      simp only [SourcePiece.context, RunKind.lift1.injEq] at hkind hsend hlen hbits hbit
      subst hkind
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho := W3o (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      have hk := W3k (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      rw [digVal_cK] at ho hk
      rw [cK_cb, hcb, firstModeD, if_pos rfl] at hk
      have hbits' : word.bits = true :: bits (render (cK ρ bay) (mk0 ρ bay)) := hbits
      rw [hbits', hk] at live
      have hkey : key = .D := (Option.some.inj live).symm
      subst hkey
      refine ⟨1, 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output .lift1 word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 0 hdz
        · show Engine.output .lift1 word.bits = _
          rw [hbits', ho]; rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_zero, if_true, Option.some.injEq,
        HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, 2, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 0) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 1 hdz
        · show Engine.output (.copy 0) word.bits = _
          rw [copy_output]; exact hbits
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_one, one_ne_zero, if_false,
        Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : 0 < (chainVals n (chainId bay)).length := by
        rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
      refine ⟨2, 0, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend,
          ?_, ?_, ?_⟩
      · show (Engine.output (.copy 1) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_two]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_two]
        refine ⟨?_, Nat.zero_le _, ⟨p'.flip, ?_⟩, ?_⟩
        · rw [hfr]
          exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                      bay; omega)
            (not_dly_lift hseg) hhi hdz
        · rw [stageVal_pos' n bay hj]; rfl
        · show Engine.output (.copy 1) word.bits = _
          rw [copy_output, hbits]
          unfold wTrv
          rw [Tile.Construction.Travel.Word.stageWord_first _ _ _ _ (by rw [cK_cb, hcb])]
          rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)

theorem phi_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .trv j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_succ_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) :
    phi n bay (idx + 1) 0 = phi n bay idx (stageVal n (chainId bay) j) + 1 := by
  rw [phi_trv hseg]
  simp only [phi, phiBase_succ n bay hidx, hseg, segFlips]
  cases segAt bay (idx + 1) <;> simp [passFlips] <;> omega

/-- The DELAY run started at generation `0` by a handoff. -/
theorem dly_entry_clause {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx j : ℕ} (run : DelayRun)
    (hg : run.generation = 0) (hm : run.mode = .D) (hF : run.entryFrame = fr n ρ bay s idx 0)
    (hw : run.original.bits = wTrv n ρ bay j 0) :
    Clause n ρ bay s idx 0 ⟨run.word, .delay run⟩ run.entryFrame (.dly j) :=
  ⟨run, rfl, (run_frame_zero run hg).symm, hF, hg, hm, hw, by rw [hg]; exact Nat.zero_le _⟩

/-- **TRAVEL route handoffs** (W4): the next pass of the stage, or the next leg. -/
theorem handoff_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
  obtain ⟨hj, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  cases piece
  case travelRoute word p' mode key live =>
    simp only [SourcePiece.context, RunKind.travel.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    have hbits' : word.bits = stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i := hbits
    have hout : (SourcePiece.travelRoute word p' (modeAt (stageVal n (chainId bay) j) i) key
        live).output =
        Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i)) word.bits := rfl
    rw [hout] at h
    rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
    · -- a decrement pass
      obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j i hj hq
      rw [← hbits'] at ho hk
      rw [hk] at live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at live
      subst live
      rw [phi_trv hseg] at hbit
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i))
          word.bits).length =
          Tile.Construction.Model.Scale.wordLengthR5 n := by
              rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      split_ifs at h with hne
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_neg (by omega)]
    · -- the exit pass
      obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j)
          (stageVal n (chainId bay) j))) word.bits).length =
              Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      have hflip : ∀ x : Bool, x = p'.flip.toBool →
          x = xor (!ρ.fanParity) (oddB (phi n bay (idx + 1) 0)) := by
        intro x hx; rw [hx, toBool_flip', phi_succ_trv hidx hseg]; exact bit_flip hbit
      obtain ⟨hidx1, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 0) = fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_trv hseg) hhi hdz
      rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, hsegn, pk, hpk, htdn, hoff, hrec⟩
      · rcases hpk with ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          refine ⟨hfr', Nat.zero_le _, ⟨p'.flip, ?_⟩, ho⟩
          rw [stageVal_pos' n bay hj1]
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
          · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
            rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact hlen'
          · rw [hsegn]
            exact dly_entry_clause _ rfl rfl hfr' ho
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          exact ⟨hfr', by norm_num, p'.flip.toBool, rfl, ho⟩
      · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j
          hcb' hjl pk hpk htdn
        rw [← hbits'] at ho hk
        rw [hk] at live
        simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
            at live
        subst live
        unfold travelReceiver at h
        rw [hrec] at h
        simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

/-- **DELAY handoffs**: the next generation, or the final deposit's TRAVEL relaunch. -/
theorem handoff_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨run, hctx, hfr, hF, hg, hm, hw, hG⟩ := hcl
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hw]; exact stoppable_of_render _ _
  have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
    have h1 := hlen; rw [hctx] at h1
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
        _ at h1
    rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at h1
  rw [hctx] at hsend hbit
  rw [phi_dly hseg] at hbit
  simp only [runBit] at hbit
  cases piece
  case delayIdle run' phase key =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_idle run' hstop hG key
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayTail run' dep cont =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run' hstop hG cont
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayNew run' dep =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff] at h
    split at h
    next phase b f hk =>
      simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch run' hk hstop hG
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hidx hseg
      obtain ⟨-, hturnj, hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hidx
          hseg
      obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx1 hsegn
      have hF0 : run'.entryFrame = legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed
          ρ.word.sender) s
          (legAt n bay idx) 0 := by rw [hF]; unfold fr; simp
      have hturn : run'.turnedFrame = fr n ρ bay s (idx + 1) 0 := by
        rw [Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run' hF0 (by rw [holen]; rfl)
            hturnj hplace]
        unfold fr; simp
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show run'.original.bits.length = _; exact holen
      · show (Tile.Construction.Passes.Delay.Control.uniformLaunch run'.parity phase).toBool = _
        rw [hl, hbit]
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
      · rw [hsegn]
        refine ⟨hturn, Nat.zero_le _, ⟨Tile.Construction.Passes.Delay.Control.uniformLaunch
            run'.parity phase, ?_⟩, hw⟩
        rw [hm, stageVal_pos' n bay hj]; rfl
    next => simp at h
  all_goals first
    | (simp [SourcePiece.context] at hctx; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDM route handoffs**: the next TDM pass, or the DELAY entry after the third. -/
theorem handoff_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hi3, p, hkind, hbits⟩ := hcl
  obtain ⟨hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg
  rw [phi_tdm hseg] at hbit
  cases piece
  case tdmRoute word pass mode p' =>
    simp only [SourcePiece.context, RunKind.tdm.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · rw [phi_tdm hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by simp at hlt; omega, !p', rfl, ?_⟩
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi2 : i = 2 := by simp at hlt; omega
      subst hi2
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_tdm bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
          fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_tdm hseg) (by rw [hhi]; rfl) hdz
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
        rw [Tile.Construction.Passes.Delay.Word.stageRow_length]
        show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · show (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p')).toBool = _
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
        have hb := bit_flip hbit
        rw [show phiBase n bay idx + 3 = phiBase n bay idx + 2 + 1 by omega, ← hb]
        cases p' <;> rfl
      · rw [hsegn]
        refine dly_entry_clause _ rfl rfl hfr' ?_
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDN route handoffs**: the next TDN pass (pass `11` leaves the outgoing graph). -/
theorem handoff_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hoff, p, hkind, hbits⟩ := hcl
  obtain ⟨-, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg
  rw [phi_tdn hseg] at hbit
  cases piece
  case tdnRoute word pass p' =>
    simp only [SourcePiece.context, RunKind.tdn.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdn _) word.bits).length = _
        rw [tdn_output, hlen]
      · rw [phi_tdn hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz,
          by first | omega | (simp at hlt; omega), !p', rfl, ?_⟩
        show Engine.output (.tdn _) word.bits = _
        rw [tdn_output]; exact hbits
    · simp at h
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

end Handoff


/-! ## 9. Step (§2.3 Step) -/

/-- **Every outgoing handoff keeps `At`.** -/
theorem handoff_at (W3o : Lift1Output) (W3k : Lift1Key) {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact ⟨1, 0, handoff_out hA hseg h⟩
  | lift => exact handoff_lift W3o W3k hcb hA hseg h
  | trv j => exact handoff_trv hcb hA hseg h
  | dly j => exact handoff_dly hA hseg h
  | tdm j => exact handoff_tdm hA hseg h
  | tdn => exact handoff_tdn hA hseg h

/-- **Step**: every `SourceSuccessor` keeps `O[ρ,bay]`. Serial, pending and join edges keep the
run context and the frame; handoffs are `handoff_at`. -/
theorem o_step (W3o : Lift1Output) (W3k : Lift1Key) {before after : Occurrence}
    (e : Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after) {ρ : Root}
        {bay : Fin 3}
    (h : O_at code hcode hseed ρ bay before) : O_at code hcode hseed ρ bay after := by
  obtain ⟨ha, hc, s, hs, idx, i, hA⟩ := h
  refine ⟨ha, hc, s, hs, ?_⟩
  cases e.graph with
  | serial source frame _ _ => exact ⟨idx, i, by rw [← source, ← frame]; exact hA⟩
  | pending frame _ refine _ =>
      refine ⟨idx, i, ?_⟩
      have hctx : before.source.context = after.source.context := by
        unfold Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement at refine
        split at refine
        next w d p _ _ w' d' p' _ _ hb hc' =>
          obtain ⟨hw, hd, hp, -⟩ := refine
          rw [hb, hc']; subst hw; subst hd; subst hp; rfl
        next => exact refine.elim
      rw [← hctx, ← frame]; exact hA
  | join join frame _ _ _ => exact ⟨idx, i, by rw [← join.context_eq, ← frame]; exact hA⟩
  | handoff target _ _ _ => exact handoff_at W3o W3k (canonical_cb hc) hA target

/-! ## 10. The envelope (consumer 4) -/

/-- The box-valued crossing templates: every point of the R1 pass box. -/
def boxTpl (n : ℕ) : Tile.Construction.Chain.RetentionHome.PassTemplates n :=
  ⟨fun _ _ => {u | Tile.Construction.Chain.Footprint.stdBox n u}, fun _ _ _ h => h⟩

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

/-- **The envelope of one standard-leg pass cell**: in the sender cube, or a transit cell across
a horizontal face at depth `≤ 122` (`chain_split`, `transit_depth_le` with `boxTpl`). -/
theorem env_std (n : ℕ) (B : Position 2) (s : ℕ) {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
        (hlo : l.leg.lo ≤ i)
    (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
        (hu : Tile.Construction.Chain.Footprint.stdBox n u) :
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt n B True
      (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) := by
  by_cases hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
      (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
      Tile.Construction.Encoding.GridLayout.slice.embed B
  · exact Or.inl hb
  right
  refine ⟨trivial, ?_⟩
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · exfalso; apply hb
    rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  · have ht : Tile.Construction.Chain.RetentionHome.r5Transit n (boxTpl n)
      (Tile.Construction.Encoding.GridLayout.slice.embed B)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) := by
      refine ⟨⟨⟨s % 4, hsd⟩, s', i, h1, h2, u, hu, ?_⟩, hb⟩
      rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place, place_mod]
    obtain ⟨f, hf1, hf2⟩ := Tile.Construction.Model.ServiceModel.transit_depth_le ht
    exact ⟨f, hf1, by rw [hf1]; exact hf2⟩

/-- PieceBox on every non-DELAY source piece. -/
theorem std_piece_box (piece : SourcePiece) (hk : ∀ run, piece.context.kind ≠ .delay run)
    (hL : 1 ≤ piece.context.word.bits.length) (j : Fin 4)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ piece.moves j) :
    Tile.Construction.Transport.PieceBoxRoutes.StdBox piece.context.word.bits.length
      (Tile.Construction.Passes.Out.OutgoingFrames.ptOf m.1) := by
  cases piece with
  | outStation word side odd c trace =>
      exact Tile.Construction.Transport.PieceBoxRoutes.outStation_box _ _ _ _ _ j hm
  | outExtra word side odd exit => exact Tile.Construction.Transport.PieceBoxRoutes.outExtra_box _ _
                                      _ _ j hm
  | bterm word side odd exit => exact Tile.Construction.Transport.PieceBoxRoutes.bterm_box _ _ _ _ j
                                  hm
  | lift1 word p key live => exact Tile.Construction.Transport.PieceBoxStations.lift1_box _ _ _ live
                              hL j hm
  | copy word p pass mode => exact Tile.Construction.Transport.PieceBoxStations.copy_box _ _ _ _ hL
                              j hm
  | travelStation word p mode c =>
      exact Tile.Construction.Transport.PieceBoxStations.travelStation_box _ _ _ _ j hm
  | travelRoute word p mode key live =>
      exact Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box _ _ _ _ live hL j hm
  | tdmStation word pass mode p c => exact Tile.Construction.Transport.PieceBoxTD.tdmStation_box _ _
                                      _ _ _ j hm
  | tdmRoute word pass mode p => exact Tile.Construction.Transport.PieceBoxRoutes.tdmRoute_box _ _ _
                                  _ hL j hm
  | tdnStation word pass p c => exact Tile.Construction.Transport.PieceBoxTD.tdnStation_box _ _ _ _
                                  j hm
  | tdnRoute word pass p => exact Tile.Construction.Transport.PieceBoxRoutes.tdnRoute_box _ _ _ hL j
                              hm
  | delayStation run c => exact absurd rfl (hk run)
  | delayIdle run phase key => exact absurd rfl (hk run)
  | delayNew run dep => exact absurd rfl (hk run)
  | delayTail run dep cont => exact absurd rfl (hk run)

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

/-- **The outgoing envelope** (consumer 4, `OutgoingFromDispatch.outgoing_envelope`): every
outgoing occurrence satisfying `O` lies in its owner's cube or crosses into a horizontal
neighbour at depth `≤ 122`. -/
theorem o_envelope {x : Occurrence} (h : O code hcode hseed x) :
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length x.owner True
        x.position := by
  obtain ⟨ρ, bay, -, -, s, -, idx, i, hidx, hsend, hlen, -, hcl⟩ := h
  have howner : x.owner = ρ.word.sender := hsend
  rw [howner]
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  -- the non-DELAY legs
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤
          (legAt code.tiles.length bay idx).hi →
      Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length ρ.word.sender True
          x.position := by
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
    refine env_std code.tiles.length ρ.word.sender s
      (Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt_mem code.tiles.length bay hidx)
      (Tile.Construction.Passes.Out.OutgoingLegs.kind_std code.tiles.length bay hidx hd) ?_ hhi hbox
    show (legAt code.tiles.length bay idx).lo ≤ _
    rw [Tile.Construction.Passes.Out.OutgoingLegs.legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
      rw [hseg] at hcl
      obtain ⟨hfr, hc3⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg code.tiles.length bay
          hidx hseg
      refine hstd (not_dly_lift hseg) hfr ?_
      rw [hhi]
      rcases hc3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hiV, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hiV)
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hi3, -⟩ := hcl
      obtain ⟨hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨hfr, hoff, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg code.tiles.length bay
          hidx hseg
      refine hstd (fun j h => by rw [hseg] at h; cases h) hfr ?_
      rw [hhi]; omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, hF, hg, -, hw, hG⟩ := hcl
      obtain ⟨-, hdz, hmem⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg code.tiles.length
          bay hidx hseg
      have hk : x.source.context.kind = .delay run := by rw [hctx]
      have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hlen, hctx]
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hrl]; exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
      have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
          (by rw [hrl]; have := two_le_L code.tiles.length; omega)
        x.frame.turn hm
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
        have hG' : (run.generation : ℤ) ≤ (Tile.Construction.Passes.Delay.Generation.lastGeneration
            run.original.bits : ℤ) := by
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

/-- **The outgoing half** `OutgoingFromDispatch` (consumer 4), from the two W3 statements. -/
def outgoingFromDispatch_of (W3o : Lift1Output) (W3k : Lift1Key) :
    Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed where
  O := O code hcode hseed
  outgoing_entry := fun _ _ h ha hc => by
    obtain ⟨bay, hb⟩ := o_entry h ha hc
    exact ⟨_, bay, hb⟩
  outgoing_step := fun _ _ e ⟨ρ, bay, h⟩ => ⟨ρ, bay, o_step W3o W3k e h⟩
  outgoing_envelope := fun _ h => o_envelope h


/-! ## 11. ParityOdd (§2.3, from O7) -/

/-- `φ` at the last TDN pass is the flip count of the chain's schedule. -/
theorem phi_last (n : ℕ) (bay : Fin 3) :
    phi n bay (len bay - 1) (11 - tdnOff bay) =
      Tile.Construction.Passes.Out.OutgoingParity.flips
          (Tile.Construction.Passes.Out.OutgoingParity.schedule 0 0 0 (chainId bay)
        (Tile.Construction.Model.Scale.counters n (Tile.Construction.Model.Scale.widths n).1
            (Tile.Construction.Model.Scale.widths n).2 (chainId bay))) := by
  have hk : chainId bay ∈ Tile.Construction.Model.Scale.chains := by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.chains]
  rw [Tile.Construction.Passes.Out.OutgoingParity.flips_schedule 0 0 0 _ _ hk (by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.counters])]
  have hv : ∀ j, j < (chainVals n (chainId bay)).length →
      stageVal n (chainId bay) j = (chainVals n (chainId bay)).getD j 0 :=
    fun j hj => Tile.Construction.Travel.Word.stageVal_eq_chain n _ j hj
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  fin_cases bay
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h3 := hv 3 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h4 := hv 4 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2 h3 h4
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2, h3, h4]
    omega

/-- **ParityOdd**: the TDN route of pass `11` of an outgoing occurrence in `O[ρ,bay]` has parity
`false`, so its Q6 handoff has HEAD parity `true` (`tdn11_handoff`). -/
theorem o_parityOdd {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x)
    {w : WordVersion} {p : Bool} (ht : x.source = .tdnRoute w 11 p) : p = false := by
  obtain ⟨ha, hc, s, -, idx, i, hidx, -, -, hbit, hcl⟩ := h
  have hkind : x.source.context.kind = .tdn 11 p := by rw [ht]; rfl
  rw [hkind] at hbit
  simp only [runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl; obtain ⟨-, -, hq, -⟩ := hcl; rw [hkind] at hq; cases hq
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨q, hq⟩, -⟩ | ⟨-, ⟨q, hq⟩, -⟩ | ⟨-, ⟨q, hq⟩, -⟩ <;> rw [hkind] at hq <;>
        cases hq
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨q, hq⟩, -⟩ := hcl; rw [hkind] at hq; cases hq
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -⟩ := hcl
      rw [hctx] at hkind; cases hkind
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, q, hq, -⟩ := hcl; rw [hkind] at hq; cases hq
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, q, hq, -⟩ := hcl
      rw [hkind] at hq
      simp only [RunKind.tdn.injEq, Fin.mk.injEq] at hq
      obtain ⟨h11, rfl⟩ := hq
      obtain ⟨hlast, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg code.tiles.length
          bay hidx hseg
      have hidx' : idx = len bay - 1 := by omega
      have hi : i = 11 - tdnOff bay := by
        have : (11 : Fin 12).val = tdnOff bay + i := congrArg Fin.val h11
        simp at this; omega
      rw [hidx', hi, phi_last, Tile.Construction.Passes.Out.OutgoingParity.fanParity_eq ρ
          (anchored_parity ha),
        canonical_n hc] at hbit
      rw [hbit]
      have hk : chainId bay ∈ Tile.Construction.Model.Scale.chains := by
        rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.chains]
      exact Tile.Construction.Passes.Out.OutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk


/-! ## 12. W3 from `Tile.Construction.Passes.Lift.Word`, and the unconditional outgoing half -/

theorem dig_ne (d : Bool × Bool) (hd : digVal d = 0 ∨ digVal d = 1 ∨ digVal d = 3) :
    d ≠ (true, false) := by
  rintro rfl; simp [digVal] at hd

theorem sTarget_lt (c : Content) (hc : Framed c) (hd : digVal c.dig = 0 ∨ digVal c.dig = 1 ∨
    digVal c.dig = 3) :
    sTarget (digVal c.dig) < c.cb.length := by
  rw [hc.1]; rcases hd with h | h | h <;> rw [h] <;> decide

/-- **W3, output half** (`Tile.Construction.Passes.Lift.Word.lift1_word`). -/
theorem lift1Output : Lift1Output := fun c mk hc hs hd =>
  (Tile.Construction.Passes.Lift.Word.lift1_word c mk hs (dig_ne _ hd) (sTarget_lt c hc hd)).1

/-- **W3, key half** (`Tile.Construction.Passes.Lift.Word.lift1_routeKey`). -/
theorem lift1Key : Lift1Key := fun c mk hc hs hd =>
  Tile.Construction.Passes.Lift.Word.lift1_routeKey c mk hs (dig_ne _ hd) (sTarget_lt c hc hd)

/-- **`OutgoingFromDispatch`** (consumer 4): the static outgoing invariant `O` with its entry,
step and envelope, for every value; no premise. -/
def outgoingFromDispatch : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode
    hseed :=
  outgoingFromDispatch_of lift1Output lift1Key

/-! ## 13. The registration envelope (E1–E4) -/

/-- **`RegistrationEnvelope`** from `RootsCanonical` (and W3): the dispatch half is the checked
`Tile.Construction.Dispatch.Cube.dispatchCube`, the outgoing clause E4 is `outgoingFromDispatch`. -/
theorem registrationEnvelope_of_roots
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode hseed :=
  Tile.Construction.Dispatch.Anchor.registrationEnvelope_of_static
      Tile.Construction.Dispatch.Cube.dispatchCube
    outgoingFromDispatch roots

end Tile.Construction.Passes.Out.OutgoingEnvelope

#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.firstModeD
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.o_entry
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.handoff_at
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.o_step
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.o_envelope
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.lift1Output
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.lift1Key
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.o_parityOdd
#print axioms Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
