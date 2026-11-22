/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.Generation
import Tile.Construction.Dispatch.Anchor
import Tile.Construction.Model.Scale

/-!
# ParityOdd: the parity along the outgoing handoff chain

`docs/r5-transport-proof.md` §3.2 (ParityOdd) claims that the TDN route of
pass 11 reached from an anchored dispatch root has parity `false`, so that its
Q6 handoff `.q6 _ (!p) _` (`SourcePiece.handoff`, `Tile.Construction.Passes.Out.OutgoingSource`) has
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
  `G % 32` (`Tile.Construction.Passes.Delay.Generation.key_last`, `stage_stop`), so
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

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Delay.Generation
open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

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
theorem parAt_eq (p : Bool) (m : ℕ) : Tile.Construction.Passes.Fup.Stage.parAt p m =
    xor p (oddB m) := by
  induction m generalizing p with
  | zero => simp [Tile.Construction.Passes.Fup.Stage.parAt, oddB]
  | succ m ih =>
      rw [Tile.Construction.Passes.Fup.Stage.parAt, ih, oddB_succ]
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
(both established along source edges in `Tile.Construction.Passes.Delay.Generation`). -/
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
      obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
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

/-! ### The chain schedules (the §2.1 piece/leg/pass table) -/

/-- The TDN key ending chain `k`'s last TRAVEL stage. -/
def tdnKey : ℕ → Tile.Construction.Travel.TrvKey.Key
  | 0 => .tdn0
  | 1 => .tdn1
  | _ => .tdn3

/-- The TDN pass offset of chain `k`. -/
def tdnOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 9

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
(`docs/r5-transport-proof.md` §2.1 table; `Tile.Construction.Model.Scale.counters`, `turnAt`). -/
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
theorem flips_schedule (g₁ g₂ g₃ : ℕ) (k : ℕ) (V : List ℕ)
    (hk : k ∈ Tile.Construction.Model.Scale.chains)
    (hV : V.length = (Tile.Construction.Model.Scale.counters 0 0 0 k).length) :
    flips (schedule g₁ g₂ g₃ k V) =
      4 + (V.map (· + 1)).sum + (if k = 3 then 3 else 0) + (11 - tdnOffset k) := by
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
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
theorem tdn11_parity_false (n w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ Tile.Construction.Model.Scale.chains) :
    xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11))
      (oddB (flips (schedule g₁ g₂ g₃ k (Tile.Construction.Model.Scale.counters n w wh k)))) =
          false := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n w wh
  have key : ∀ t : ℕ, t % 2 = n % 2 →
      xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11)) (oddB t) = false := by
    intro t ht
    rw [parAt_eq]
    unfold oddB
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 11) % 2 = 1 := by omega
      simp [h1, ht, hn]
    · have h1 : (n + 11) % 2 = 0 := by omega
      simp [h1, ht, hn]
  apply key
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Tile.Construction.Model.Scale.passRows] at hR
  rcases hk with rfl | rfl | rfl
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, flips_replicate, tdnOffset,
          Tile.Construction.Model.Scale.passRows]
    simp only [Arm.flip, if_true, mul_one]
    omega

/-! ### ParityOdd on the actual source -/

/-- The FAN parity of an even root is `parAt false (n+11)`. -/
theorem fanParity_eq (root : Dispatch.Root) (h : root.parity = false) :
    root.fanParity = Tile.Construction.Passes.Fup.Stage.parAt false (root.content.n + 11) := by
  simp only [Dispatch.Root.fanParity, Dispatch.Root.fupFirstParity, h, parAt_eq]
  rw [Bool.xor_assoc, ← oddB_add]

end Tile.Construction.Passes.Out.OutgoingParity

#print axioms Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch
#print axioms Tile.Construction.Passes.Out.OutgoingParity.sourceGraph_local_or_handoff
#print axioms Tile.Construction.Passes.Out.OutgoingParity.flips_schedule
#print axioms Tile.Construction.Passes.Out.OutgoingParity.tdn11_parity_false
