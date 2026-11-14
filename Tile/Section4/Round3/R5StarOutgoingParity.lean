/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDelayGeneration
import Tile.Section4.Round3.R5StarDispatchAnchor
import Tile.Section4.Round3.ScaleR5

/-!
# ParityOdd: the parity along the outgoing handoff chain

`docs/r5-transport-proof.md` §3.2 (ParityOdd) claims that the TDN route of
pass 11 reached from an anchored dispatch root has parity `false`, so that its
Q6 handoff `.q6 _ (!p) _` (`SourcePiece.handoff`, `R5StarOutgoingSource`) has
the odd HEAD parity `true`.  This module checks the claim against the actual
handoff arms.

**Per-arm accounting** (`handoff_bit`, read off `SourcePiece.handoff` and
`travelReceiver`).  Write `runBit` for the parity parameter of a run
(for DELAY: the retained `entryParity`, which every generation keeps).

* `bterm → lift1`: `odd ↦ !odd` (one flip);
* `lift1 → copy 0`, `copy 0 → copy 1`, `copy 1 → travel`: one flip each;
* `travelRoute → travelReceiver`: one flip in each of the four receiver arms
  (TRAVEL, DELAY entry `entryParity := p.flip`, TDM, TDN);
* `delayIdle`, `delayTail → run.next`: no change (same `entryParity`);
* `delayNew → travel (uniformLaunch run.parity phase)`: no change, because
  the final deposit happens at generation `G = lastGeneration` with phase
  `G % 32` (`R5StarDelayGeneration.key_last`, `stage_stop`), so
  `uniformLaunch (flip^G e) (G % 32) = e` (`delayNew_launch`);
* `tdmRoute`: one flip (`!p`, and `delayParity (!p)` at pass 2, which is
  `ofBool`, no hidden flip);
* `tdnRoute`: one flip (`!p`), also into `.q6`.

So the paper's displayed count, which adds a separate `+#DELAY` term, is wrong
(its chain 1 and 3 totals `2h+22−R`, `2h+42−R` are `≡ R`, not `R+1`); the
correct count has no DELAY term (review the source analysis §1).  With it, the parity at
`tdnRoute _ 11 p` is `!fanParity ⊕ [c odd]`, `c = 4 + Σ_j (V_j+1) + 3·[k=3] +
(11 − off_k)`, and for every `n` and chain `k ∈ {0,1,3}` this is `false`
(`tdn11_parity_false`, `parityOdd`).

**Scope.** `Walk` is any chain of actual source edges (`SourceGraph` steps:
context-preserving local steps and literal handoffs).  That the rooted
outgoing path of chain `k` performs exactly the handoffs `schedule k` (the
§2.1 piece/leg/pass table, i.e. stage `j` makes `V_j + 1` TRAVEL route
handoffs) is the outgoing invariant `O`'s content and is a hypothesis here.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOutgoingParity

open Tile.Section4.U4
open Tile.Checker.TreeStock
open Tile.Section4.Round3.R5StarOutgoingSource
open Tile.Section4.Round3.R5StarDelayGeneration
open DelayStructuralControl (Parity uniformLaunch)

/-! ### Parity bookkeeping -/

/-- `true` iff `m` is odd. -/
def oddB (m : ℕ) : Bool := m % 2 == 1

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

/-- `parAt p m = p ⊕ [m odd]`. -/
theorem parAt_eq (p : Bool) (m : ℕ) : PassDriverFupStage.parAt p m = xor p (oddB m) := by
  induction m generalizing p with
  | zero => simp [PassDriverFupStage.parAt, oddB]
  | succ m ih =>
      rw [PassDriverFupStage.parAt, ih, oddB_succ]
      cases p <;> cases oddB m <;> rfl

@[simp] theorem toBool_flip (p : Parity) : p.flip.toBool = !p.toBool := by
  cases p <;> rfl

@[simp] theorem toBool_ofBool (b : Bool) : (Parity.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- The parity parameter of a run.  For DELAY it is the retained entry
parity; the generation parity `DelayRun.parity` is derived from it. -/
def runBit : RunKind → Bool
  | .out _ odd => odd
  | .lift1 p => p.toBool
  | .copy p _ _ => p.toBool
  | .travel p _ => p.toBool
  | .delay run => run.entryParity.toBool
  | .tdm _ _ p => p
  | .tdn _ p => p

/-- The parity parameter carried by a handoff target. -/
def targetBit : HandoffTarget → Bool
  | .outgoing context _ => runBit context.kind
  | .q6 _ p _ => p

/-- The handoff arms of the outgoing source. -/
inductive Arm where
  | bterm | lift1 | copy0 | copy1 | travel | delayGen | delayExit | tdm | tdn
  deriving DecidableEq, Repr

/-- Whether an arm flips the parity parameter. -/
def Arm.flip : Arm → Bool
  | .delayGen | .delayExit => false
  | _ => true

/-- The arm a handoff from this piece takes (`none`: the piece has no handoff). -/
def Arm.ofPiece : SourcePiece → Option Arm
  | .bterm .. => some .bterm
  | .lift1 .. => some .lift1
  | .copy _ _ pass _ => some (if pass.val = 0 then .copy0 else .copy1)
  | .travelRoute .. => some .travel
  | .delayIdle .. | .delayTail .. => some .delayGen
  | .delayNew .. => some .delayExit
  | .tdmRoute .. => some .tdm
  | .tdnRoute .. => some .tdn
  | _ => none

/-- The hypothesis under which the DELAY exit is a parity-neutral arm: the
original word is stoppable and the generation is within the stage bound
(both established along source edges in `R5StarDelayGeneration`). -/
def DelayExitReady : SourcePiece → Prop
  | .delayNew run _ => Stoppable run.original.bits ∧
      run.generation ≤ lastGeneration run.original.bits
  | _ => True

/-- **UNIFORM relaunch.**  The final DELAY deposit relaunches TRAVEL at the
entry parity. -/
theorem delayNew_launch (run : DelayRun) {phase : ℕ} {b f : Bool}
    (hk : run.key = .deposit phase b f true) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) :
    uniformLaunch run.parity phase = run.entryParity := by
  have hG : run.generation = lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · exfalso
      obtain ⟨ph, hph⟩ := (DelayStructuralWord.stage_stop _ hw.1 hw.2).1 _ hlt
      rw [← run_key_eq, hk] at hph
      rcases hph with h | ⟨_, _, h⟩ <;> cases h
    · exact heq
  have hk' := key_last run hw hG
  rw [hk] at hk'
  injection hk' with hph
  have hmod : lastGeneration run.original.bits % 32 % 2 =
      lastGeneration run.original.bits % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold uniformLaunch DelayRun.parity
  rw [hph, hmod, hG]
  rcases Nat.mod_two_eq_zero_or_one (lastGeneration run.original.bits) with h | h <;>
    simp [h]

/-- **Every handoff arm**, read off `SourcePiece.handoff`: the target's parity
parameter is the source's, flipped exactly when the arm flips. -/
theorem handoff_bit {frame : NativeFrame} {piece : SourcePiece} {t : HandoffTarget}
    (h : piece.handoff frame = some t) (hd : DelayExitReady piece) :
    ∃ arm, Arm.ofPiece piece = some arm ∧ targetBit t = xor (runBit piece.context.kind) arm.flip := by
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq] at h
      subst h
      exact ⟨.bterm, rfl, by simp [targetBit, runBit, SourcePiece.context, Arm.flip]⟩
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq] at h
      subst h
      exact ⟨.lift1, rfl, by simp [targetBit, runBit, SourcePiece.context, Arm.flip]⟩
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      by_cases hp : pass.val = 0
      · rw [if_pos hp, Option.some.injEq] at h
        subst h
        refine ⟨.copy0, by simp [Arm.ofPiece, hp], ?_⟩
        simp [targetBit, runBit, SourcePiece.context, Arm.flip]
      · rw [if_neg hp, Option.some.injEq] at h
        subst h
        refine ⟨.copy1, by simp [Arm.ofPiece, hp], ?_⟩
        simp [targetBit, runBit, SourcePiece.context, Arm.flip]
  | travelRoute word p mode key live =>
      simp only [SourcePiece.handoff, Option.some.injEq] at h
      subst h
      refine ⟨.travel, rfl, ?_⟩
      unfold travelReceiver
      split <;> simp [targetBit, runBit, SourcePiece.context, Arm.flip]
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq] at h
      subst h
      exact ⟨.delayGen, rfl, by
        simp [targetBit, runBit, SourcePiece.context, Arm.flip, DelayRun.next]⟩
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq] at h
      subst h
      exact ⟨.delayGen, rfl, by
        simp [targetBit, runBit, SourcePiece.context, Arm.flip, DelayRun.next]⟩
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      next phase b f hk =>
        rw [Option.some.injEq] at h
        subst h
        refine ⟨.delayExit, rfl, ?_⟩
        simp only [targetBit, runBit, SourcePiece.context, Arm.flip,
          Bool.xor_false]
        rw [delayNew_launch run hk hd.1 hd.2]
      next => cases h
  | tdmRoute word pass mode p =>
      simp only [SourcePiece.handoff] at h
      refine ⟨.tdm, rfl, ?_⟩
      split at h
      · rw [Option.some.injEq] at h
        subst h
        simp [targetBit, runBit, SourcePiece.context, Arm.flip]
      · rw [Option.some.injEq] at h
        subst h
        cases p <;> rfl
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      refine ⟨.tdn, rfl, ?_⟩
      split at h
      · rw [Option.some.injEq] at h
        subst h
        simp [targetBit, runBit, SourcePiece.context, Arm.flip]
      · rw [Option.some.injEq] at h
        subst h
        simp [targetBit, SourcePiece.context, runBit, Arm.flip]
  | outStation => cases h
  | outExtra => cases h
  | travelStation => cases h
  | delayStation => cases h
  | tdmStation => cases h
  | tdnStation => cases h

/-- The TDN route of pass 11 hands off to Q6 at the flipped parity. -/
theorem tdn11_handoff (frame : NativeFrame) (word : WordVersion) (p : Bool) :
    (SourcePiece.tdnRoute word 11 p).handoff frame =
      some (.q6 (word.write (SourcePiece.tdnRoute word 11 p).output) (!p)
        (frame.shift (pos 0 17 (-7)))) := by
  simp [SourcePiece.handoff]

/-! ### Walks along actual source edges -/

/-- The parity parameter of an occurrence's run. -/
def bit (o : Occurrence) : Bool := runBit o.source.context.kind

/-- A walk along source edges, recording the handoff arms it takes.  Local
steps keep the run context (serial, pending and join edges do:
`SourceGraph.local_or_handoff`). -/
inductive Walk : Occurrence → Occurrence → List Arm → Prop
  | refl (o : Occurrence) : Walk o o []
  | local {a b c : Occurrence} {arms : List Arm} (w : Walk a b arms)
      (ctx : b.source.context = c.source.context) : Walk a c arms
  | handoff {a b c : Occurrence} {arms : List Arm} (w : Walk a b arms)
      (target : b.source.handoff b.frame = some (.outgoing c.source.context c.frame))
      (ready : DelayExitReady b.source) (arm : Arm) (harm : Arm.ofPiece b.source = some arm) :
      Walk a c (arms ++ [arm])

/-- The number of flipping arms. -/
def flips (arms : List Arm) : ℕ := (arms.map fun a => if a.flip then 1 else 0).sum

theorem flips_append (l l' : List Arm) : flips (l ++ l') = flips l + flips l' := by
  simp [flips]

theorem flips_replicate (n : ℕ) (a : Arm) :
    flips (List.replicate n a) = n * (if a.flip then 1 else 0) := by
  simp [flips, List.map_replicate, List.sum_replicate]

/-- **Parity along a walk**: the parity changes exactly by the parity of the
number of flipping arms. -/
theorem Walk.bit_eq {a b : Occurrence} {arms : List Arm} (w : Walk a b arms) :
    bit b = xor (bit a) (oddB (flips arms)) := by
  induction w with
  | refl => simp [flips, oddB]
  | «local» w ctx ih => rw [bit, ← ctx]; exact ih
  | handoff w target _ arm harm ih =>
      rename_i b c arms' ready
      obtain ⟨arm', harm', hbit⟩ := handoff_bit target ready
      rw [harm] at harm'
      cases harm'
      have hc : bit c = xor (bit b) arm.flip := hbit
      rw [hc, ih, flips_append, oddB_add, Bool.xor_assoc]
      congr 2
      cases arm <;> rfl

/-- Every source edge is a context-preserving local step or a literal handoff. -/
theorem sourceGraph_local_or_handoff {b c : Occurrence} (g : SourceGraph b c) :
    b.source.context = c.source.context ∨
      b.source.handoff b.frame = some (.outgoing c.source.context c.frame) := by
  cases g with
  | serial source _ _ _ => exact Or.inl (by rw [source])
  | pending _ _ refine _ =>
      left
      unfold PendingRefinement at refine
      split at refine
      next w d p _ _ w' d' p' _ _ hb hc =>
        obtain ⟨hw, hd, hp, -⟩ := refine
        rw [hb, hc]; subst hw; subst hd; subst hp; rfl
      next => exact refine.elim
  | join join _ _ _ _ => exact Or.inl join.context_eq
  | handoff target _ _ _ => exact Or.inr target

/-- Extending a walk by one source edge. -/
theorem Walk.extend {a b c : Occurrence} {arms : List Arm} (w : Walk a b arms)
    (g : SourceGraph b c) (ready : DelayExitReady b.source) :
    Walk a c arms ∨ ∃ arm, Arm.ofPiece b.source = some arm ∧ Walk a c (arms ++ [arm]) := by
  rcases sourceGraph_local_or_handoff g with hctx | ht
  · exact Or.inl (w.local hctx)
  · obtain ⟨arm, harm, -⟩ := handoff_bit ht ready
    exact Or.inr ⟨arm, harm, w.handoff ht ready arm harm⟩

/-! ### The chain schedules (the §2.1 piece/leg/pass table) -/

/-- The TDN key ending chain `k`'s last TRAVEL stage. -/
def tdnKey : ℕ → TravelTrvR5Key.Key
  | 0 => .tdn0
  | 1 => .tdn1
  | _ => .tdn3

/-- The TDN pass offset of chain `k`. -/
def tdnOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 9

theorem receiver_tdnKey (k : ℕ) :
    ∃ h : tdnOffset k < 12, TravelTrvR5Key.receiver (tdnKey k) = .tdn ⟨tdnOffset k, h⟩ := by
  rcases k with _ | _ | k
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by show (9 : ℕ) < 12; decide, rfl⟩

/-- A DELAY stage of `g` generations: `g` generation handoffs, then the exit. -/
def delayArms (g : ℕ) : List Arm := List.replicate g .delayGen ++ [.delayExit]

/-- A TRAVEL stage with counter `v`: `v + 1` route handoffs. -/
def travelArms (v : ℕ) : List Arm := List.replicate (v + 1) .travel

/-- OUT/BTERM to the first TRAVEL station. -/
def liftArms : List Arm := [.bterm, .lift1, .copy0, .copy1]

/-- TDN passes from offset `off` to pass 11: `11 − off` route handoffs. -/
def tdnArms (off : ℕ) : List Arm := List.replicate (11 - off) .tdn

/-- **The handoff arms of chain `k`** from the OUT root to `tdnRoute _ 11 _`,
for counters `V` and DELAY generation counts `g₁ g₂ g₃`
(`docs/r5-transport-proof.md` §2.1 table; `ScaleR5.counters`, `turnAt`). -/
def schedule (g₁ g₂ g₃ : ℕ) : ℕ → List ℕ → List Arm
  | 0, [a, b] => liftArms ++ travelArms a ++ travelArms b ++ tdnArms (tdnOffset 0)
  | 1, [a, b, c] => liftArms ++ travelArms a ++ delayArms g₁ ++ travelArms b ++ travelArms c ++
      tdnArms (tdnOffset 1)
  | 3, [a, b, c, d, e] => liftArms ++ travelArms a ++ delayArms g₁ ++ travelArms b ++
      List.replicate 3 .tdm ++ delayArms g₂ ++ travelArms c ++ delayArms g₃ ++
      travelArms d ++ travelArms e ++ tdnArms (tdnOffset 3)
  | _, _ => []

theorem flips_delayArms (g : ℕ) : flips (delayArms g) = 0 := by
  simp [delayArms, flips_append, flips_replicate, Arm.flip, flips]

theorem flips_travelArms (v : ℕ) : flips (travelArms v) = v + 1 := by
  simp [travelArms, flips_replicate, Arm.flip]

theorem flips_tdnArms (off : ℕ) : flips (tdnArms off) = 11 - off := by
  simp [tdnArms, flips_replicate, Arm.flip]

theorem flips_liftArms : flips liftArms = 4 := by
  simp [liftArms, flips, Arm.flip]

/-- The source-correct flip count from OUT to `tdnRoute _ 11 _`. -/
theorem flips_schedule (g₁ g₂ g₃ : ℕ) (k : ℕ) (V : List ℕ) (hk : k ∈ ScaleR5.chains)
    (hV : V.length = (ScaleR5.counters 0 0 0 k).length) :
    flips (schedule g₁ g₂ g₃ k V) =
      4 + (V.map (· + 1)).sum + (if k = 3 then 3 else 0) + (11 - tdnOffset k) := by
  simp only [ScaleR5.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · match V, hV with
    | [a, b], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms]
        simp; omega
  · match V, hV with
    | [a, b, c], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms]
        simp; omega
  · match V, hV with
    | [a, b, c, d, e], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms, flips_replicate]
        simp [Arm.flip]; omega

/-- **The arithmetic of ParityOdd**: on the solved counters, for every `n`,
widths and chain, the parity reached at `tdnRoute _ 11 _` from OUT parity
`!parAt false (n+11)` is `false`. -/
theorem tdn11_parity_false (n w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ ScaleR5.chains) :
    xor (!PassDriverFupStage.parAt false (n + 11))
      (oddB (flips (schedule g₁ g₂ g₃ k (ScaleR5.counters n w wh k)))) = false := by
  have hR := ScaleR5.passRows_add_le_height n w wh
  have key : ∀ t : ℕ, t % 2 = n % 2 →
      xor (!PassDriverFupStage.parAt false (n + 11)) (oddB t) = false := by
    intro t ht
    rw [parAt_eq]
    unfold oddB
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 11) % 2 = 1 := by omega
      simp [h1, ht, hn]
    · have h1 : (n + 11) % 2 = 0 := by omega
      simp [h1, ht, hn]
  apply key
  simp only [ScaleR5.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [ScaleR5.passRows] at hR
  rcases hk with rfl | rfl | rfl
  · simp only [ScaleR5.counters, schedule, flips_append, flips_liftArms, flips_travelArms,
      flips_tdnArms, tdnOffset, ScaleR5.passRows]
    omega
  · simp only [ScaleR5.counters, schedule, flips_append, flips_liftArms, flips_travelArms,
      flips_tdnArms, flips_delayArms, tdnOffset, ScaleR5.passRows]
    omega
  · simp only [ScaleR5.counters, schedule, flips_append, flips_liftArms, flips_travelArms,
      flips_tdnArms, flips_delayArms, flips_replicate, tdnOffset, ScaleR5.passRows]
    simp only [Arm.flip, if_true, mul_one]
    omega

/-! ### ParityOdd on the actual source -/

/-- The FAN parity of an even root is `parAt false (n+11)`. -/
theorem fanParity_eq (root : Dispatch.Root) (h : root.parity = false) :
    root.fanParity = PassDriverFupStage.parAt false (root.content.n + 11) := by
  simp only [Dispatch.Root.fanParity, Dispatch.Root.fupFirstParity, h, parAt_eq]
  rw [Bool.xor_assoc, ← oddB_add]

/-- **ParityOdd.**  Along any walk of actual source edges from an OUT
occurrence of an even dispatch root (`odd = !root.fanParity`, as fixed by
`Dispatch.OutgoingJoin`) to a `tdnRoute _ 11 p` occurrence whose handoffs are
chain `k`'s schedule on the root's solved counters, `p = false`, and the
literal Q6 handoff has HEAD parity `true`. -/
theorem parityOdd (root : Dispatch.Root) (hpar : root.parity = false)
    (w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ ScaleR5.chains)
    {o t : Occurrence} (ho : o.source.context.kind = .out root.side (!root.fanParity))
    (walk : Walk o t (schedule g₁ g₂ g₃ k (ScaleR5.counters root.content.n w wh k)))
    {word : WordVersion} {p : Bool} (ht : t.source = .tdnRoute word 11 p) :
    p = false ∧
      t.source.handoff t.frame =
        some (.q6 (word.write (SourcePiece.tdnRoute word 11 p).output) true
          (t.frame.shift (pos 0 17 (-7)))) := by
  have hb := walk.bit_eq
  have hp : p = false := by
    have h1 : bit t = p := by simp [bit, ht, SourcePiece.context, runBit]
    have h2 : bit o = !root.fanParity := by simp [bit, ho, runBit]
    rw [h1, h2, fanParity_eq root hpar] at hb
    rw [hb]
    exact tdn11_parity_false _ w wh g₁ g₂ g₃ k hk
  refine ⟨hp, ?_⟩
  rw [ht, tdn11_handoff, hp]
  rfl

/-- ParityOdd for an anchored root (its parity is SELECT's, `false`). -/
theorem parityOdd_anchored {code : Tile.Simulation.CanonicalTargetCode 2}
    {hcode : code.Valid} {hseed : code.seed.length = 1} (root : Dispatch.Root)
    (hroot : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
    (w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ ScaleR5.chains)
    {o t : Occurrence} (ho : o.source.context.kind = .out root.side (!root.fanParity))
    (walk : Walk o t (schedule g₁ g₂ g₃ k (ScaleR5.counters root.content.n w wh k)))
    {word : WordVersion} {p : Bool} (ht : t.source = .tdnRoute word 11 p) :
    p = false ∧
      t.source.handoff t.frame =
        some (.q6 (word.write (SourcePiece.tdnRoute word 11 p).output) true
          (t.frame.shift (pos 0 17 (-7)))) := by
  have hpar : root.parity = false := by
    obtain ⟨_, before, -, -, hodd, -, -, -, -, hp, -⟩ := hroot
    rw [hp, hodd]
  exact parityOdd root hpar w wh g₁ g₂ g₃ k hk ho walk ht

end Tile.Section4.Round3.R5StarOutgoingParity

#print axioms Tile.Section4.Round3.R5StarOutgoingParity.delayNew_launch
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.handoff_bit
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.Walk.bit_eq
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.sourceGraph_local_or_handoff
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.flips_schedule
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.tdn11_parity_false
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.parityOdd
#print axioms Tile.Section4.Round3.R5StarOutgoingParity.parityOdd_anchored
