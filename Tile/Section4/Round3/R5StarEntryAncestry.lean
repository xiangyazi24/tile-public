/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarBirthStep

/-!
# Registered ancestors of a stage entry on the corrected tower

`docs/r5-sender-fibre-proof.md` §2.4 (Lemma MC, item PathAnc) and review the source analysis §4.2.  A
writer of a stage-entry need must be the source of a registration strictly earlier than the
entry `c`.  On a tower `T : Tower raw n` with `rank c = n`, every registration of `T` is strictly
earlier than `c`, so it suffices that the writer is *registered in `T`* (`Reg T s`).

* `back`: the `EdgeData` of every tower registration (seed `Initial` entry, or a source edge
  from the registration of its raw parent).
* `seen_of_reg`: a registered source is `SeenBefore`-earlier than `c` (unfolded form).
* Receiver PathAnc (`receiver_pathAnc`): the receiver roles of one context are linearly ordered
  (`RBefore`: Q6 column/index, CHAIN, PROBE row `r`, RESET row `r`, …, APEX, claim, RET, C′/D′);
  every `ReceiverEdge` is a cover of that order (`edge_cover`), the only other edges into a
  receiver role enter `q6 0 0` (the order's minimum), so every role earlier than a registered
  role is registered.
* `receiver_root`: every registered receiver role has a registered `q6 0 0` of its context,
  whose own registration is the seed `Initial` entry or the `outgoingReceiver` handoff of a
  registered outgoing gate.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-! ### Registered sources of a tower -/

/-- `s` is the source of a registration of the tower `T`. -/
def Reg (T : Tower raw n) (s : AuthSource code hcode hseed) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < n), (T.1 a ha).source = s

/-- A source registered in a tower of height `rank c` is the source of a registration strictly
earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem seen_of_reg (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    {s : AuthSource code hcode hseed} (h : Reg T s) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = s := by
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨a, hc ▸ ha, hs⟩

/-- The parent of `c` with its `EdgeData` source edge is registered in the tower. -/
theorem reg_prev (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c) :
    Reg T (prevOf T c hc p hp).source :=
  ⟨p, hc ▸ hp, rfl⟩

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

/-! ### The linear order of receiver roles -/

section Receiver

variable {ctx : ReceiverContext code}

/-- The phase key: Q6, CHAIN, PROBE row `r` (`2+2r`), RESET row `r` (`3+2r`), APEX, claim,
RET, C′/D′. -/
def rPhase : ReceiverRole hcode hseed ctx → Nat
  | .q6 _ _ => 0
  | .chain _ => 1
  | .probe r _ => 2 + 2 * r.val
  | .reset r _ => 3 + 2 * r.val
  | .apex _ => 2 * ctx.height + 3
  | .claim => 2 * ctx.height + 4
  | .ret _ => 2 * ctx.height + 5
  | .cd _ => 2 * ctx.height + 6

/-- The column key (Q6 only). -/
def rCol : ReceiverRole hcode hseed ctx → Nat
  | .q6 c _ => c.val
  | _ => 0

/-- The index key. -/
def rIdx : ReceiverRole hcode hseed ctx → Nat
  | .q6 _ i => i.val
  | .chain i => i.val
  | .probe _ i => i.val
  | .reset _ i => i.val
  | .apex i => i.val
  | .claim => 0
  | .ret i => i.val
  | .cd i => i.val

/-- The lexicographic source order of the receiver roles of one context. -/
def RBefore (R' R : ReceiverRole hcode hseed ctx) : Prop :=
  rPhase R' < rPhase R ∨
    (rPhase R' = rPhase R ∧ (rCol R' < rCol R ∨ (rCol R' = rCol R ∧ rIdx R' < rIdx R)))

/-- Phase bounds: probe rows are at most `height`, reset rows below it. -/
theorem rPhase_bound (R : ReceiverRole hcode hseed ctx) :
    (∀ r i, R = .probe r i → r.val ≤ ctx.height) ∧ (∀ r i, R = .reset r i → r.val < ctx.height) := by
  refine ⟨fun r i _ => Nat.lt_succ_iff.mp r.isLt, fun r i _ => r.isLt⟩

/-- **The keys determine the role.** -/
theorem key_inj {R R' : ReceiverRole hcode hseed ctx} (hp : rPhase R' = rPhase R)
    (hc : rCol R' = rCol R) (hi : rIdx R' = rIdx R) : R' = R := by
  have hb' := rPhase_bound R'
  have hb := rPhase_bound R
  cases R' with
  | q6 c' i' =>
    cases R with
    | q6 c i =>
      simp only [rCol, rIdx] at hc hi
      obtain rfl : c' = c := Fin.ext hc
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | chain i' =>
    cases R with
    | chain i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | probe r' i' =>
    have hr' := hb'.1 r' i' rfl
    cases R with
    | probe r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | reset r' i' =>
    have hr' := hb'.2 r' i' rfl
    cases R with
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | _ => (try simp only [rPhase] at hp) <;> omega
  | apex i' =>
    cases R with
    | apex i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | claim =>
    cases R with
    | claim => rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | ret i' =>
    cases R with
    | ret i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | cd i' =>
    cases R with
    | cd i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega

/-- `q6 0 0` is the minimum of the order. -/
theorem not_before_q6_zero {R' : ReceiverRole hcode hseed ctx}
    {c : Fin ctx.original.bits.length} {i : Fin (ctx.q6Moves c).length}
    (hc : c.val = 0) (hi : i.val = 0) : ¬ RBefore R' (.q6 c i) := by
  intro h
  (try simp only [RBefore, rPhase, rCol, rIdx, hc, hi, true_and, and_true, true_or, or_true] at h) <;> omega

/-- A role whose phase is that of a list, with index below that list's last index or equal. -/
theorem le_last_of_lt_succ {a b : Nat} (h : a < b + 1) : a < b ∨ a = b := by omega

set_option hygiene false in
/-- Unfold the order keys and close by linear arithmetic. -/
local macro "ord_tac" : tactic =>
  `(tactic| ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢) <;> omega))

/-- **Every receiver edge is a cover of the source order.** -/
theorem edge_cover {R₀ R : ReceiverRole hcode hseed ctx} (e : ReceiverEdge R₀ R)
    (R' : ReceiverRole hcode hseed ctx) (h : RBefore R' R) : R' = R₀ ∨ RBefore R' R₀ := by
  have hb := rPhase_bound R'
  -- keys equal ⇒ equal
  suffices hk : (rPhase R' = rPhase R₀ ∧ rCol R' = rCol R₀ ∧ rIdx R' = rIdx R₀) ∨
      RBefore R' R₀ by
    rcases hk with ⟨h1, h2, h3⟩ | hk
    · exact Or.inl (key_inj h1 h2 h3)
    · exact Or.inr hk
  cases e with
  | q6 c i j next =>
    ord_tac
  | q6Column c d i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ord_tac
  | q6Chain c i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have := c'.isLt
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ord_tac
  | chain i j next =>
    cases R' <;> ord_tac
  | chainProbe i row j last zero first =>
    cases R' with
    | chain i' =>
      have := i'.isLt
      ord_tac
    | probe r i' =>
      ord_tac
    | reset r i' =>
      ord_tac
    | _ => ord_tac
  | probe row i j next =>
    cases R' with
    | probe r i' =>
      ord_tac
    | reset r i' =>
      ord_tac
    | _ => ord_tac
  | probeReset row reset i j same last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      ord_tac
    | _ => ord_tac
  | reset row i j next =>
    cases R' with
    | probe r i' =>
      ord_tac
    | reset r i' =>
      ord_tac
    | _ => ord_tac
  | resetProbe reset row i j next last first =>
    cases R' with
    | probe r i' =>
      ord_tac
    | reset r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = reset.val
      · obtain rfl : r = reset := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | _ => ord_tac
  | probeApex row i apex terminal last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have hr := hb.1 r i' rfl
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      have hr := hb.2 r i' rfl
      ord_tac
    | apex i' =>
      ord_tac
    | _ => ord_tac
  | apex i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | _ => ord_tac
  | claim i tip =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | apex i' =>
      have := i'.isLt
      ord_tac
    | _ => ord_tac
  | claimRet i first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | _ => ord_tac
  | ret i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | _ => ord_tac
  | retCd i j last first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | ret i' =>
      have := i'.isLt
      ord_tac
    | _ => ord_tac
  | cd i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ord_tac
    | reset r i' => have hr := hb.2 r i' rfl; ord_tac
    | _ => ord_tac

/-- The parent registration of a registered receiver role other than `q6 0 0` is a receiver
role of the same context along a `ReceiverEdge`. -/
theorem receiver_parent (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R) :
    (∃ (c : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves c).length),
      c.val = 0 ∧ i.val = 0 ∧ R = .q6 c i) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a)
      (R₀ : ReceiverRole hcode hseed ctx),
      (T.1 p (lt_trans hp ha)).source = .receiver ctx R₀ ∧ ReceiverEdge R₀ R := by
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · left
    rw [hs] at hinit
    cases R with
    | q6 c i =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := hinit
      exact ⟨c, i, hc, hi, rfl⟩
    | _ => exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiver _ before _ edge => exact Or.inr ⟨p, hp, before, hps, edge⟩
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact Or.inl ⟨column, index, firstColumn, first, rfl⟩

/-- **Receiver PathAnc.** Every role earlier than a registered role of the same receiver
context is registered. -/
theorem receiver_pathAnc_aux (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : ReceiverRole hcode hseed ctx), (T.1 a ha).source = .receiver ctx R →
      ∀ R' : ReceiverRole hcode hseed ctx, RBefore R' R → Reg T (.receiver ctx R') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R hs R' hR'
  rcases receiver_parent T a ha R hs with ⟨c, i, hc, hi, rfl⟩ | ⟨p, hp, R₀, hp0, edge⟩
  · exact (not_before_q6_zero hc hi hR').elim
  · rcases edge_cover edge R' hR' with rfl | hlt
    · exact ⟨p, _, hp0⟩
    · exact ih (history.rank p) (hk ▸ hp) p _ rfl R₀ hp0 R' hlt

theorem receiver_pathAnc (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R)
    (R' : ReceiverRole hcode hseed ctx) (hR' : RBefore R' R) : Reg T (.receiver ctx R') :=
  receiver_pathAnc_aux T _ a ha rfl R hs R' hR'

/-- `Reg` form of PathAnc. -/
theorem receiver_pathAnc' (T : Tower raw n) {R : ReceiverRole hcode hseed ctx}
    (h : Reg T (.receiver ctx R)) (R' : ReceiverRole hcode hseed ctx) (hR' : RBefore R' R) :
    Reg T (.receiver ctx R') := by
  obtain ⟨a, ha, hs⟩ := h
  exact receiver_pathAnc T a ha R hs R' hR'

/-- **Receiver root.** Every registered receiver role has, at or below it, a registered
`q6 0 0` of its context (its HEAD registration). -/
theorem receiver_root (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : ReceiverRole hcode hseed ctx), (T.1 a ha).source = .receiver ctx R →
      ∃ (b : history.NonseedOccurrence) (hb : history.rank b < n)
        (c : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves c).length),
        history.rank b ≤ history.rank a ∧ c.val = 0 ∧ i.val = 0 ∧
        (T.1 b hb).source = .receiver ctx (.q6 c i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R hs
  rcases receiver_parent T a ha R hs with ⟨c, i, hc, hi, rfl⟩ | ⟨p, hp, R₀, hp0, -⟩
  · exact ⟨a, ha, c, i, le_rfl, hc, hi, hs⟩
  · obtain ⟨b, hb, c, i, hle, hc, hi, hbs⟩ := ih (history.rank p) (hk ▸ hp) p _ rfl R₀ hp0
    exact ⟨b, hb, c, i, by omega, hc, hi, hbs⟩

/-- The registration of a `q6 0 0` is the seed `Initial` entry or the `outgoingReceiver`
handoff of a registered outgoing gate. -/
theorem q6_zero_parent (T : Tower raw n) (b : history.NonseedOccurrence)
    (hb : history.rank b < n) {c : Fin ctx.original.bits.length} {i : Fin (ctx.q6Moves c).length}
    (hc : c.val = 0) (hi : i.val = 0) (hs : (T.1 b hb).source = .receiver ctx (.q6 c i)) :
    (∃ ref self, (AuthSource.receiver ctx (.q6 c i) : AuthSource code hcode hseed).Initial ref self) ∨
    ∃ before : R5StarOutgoingSource.Occurrence,
      Reg T (.outgoing before) ∧
      before.source.handoff before.frame = some (.q6 ctx.original true ctx.firstFrame) ∧
      before.index.val+1 = (before.source.moves before.frame.turn).length ∧
      ctx.gate = before.ref := by
  rcases back T b hb with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact Or.inl ⟨_, _, hinit⟩
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp hb)).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      cases edge with
      | q6 c' i' j next => omega
      | q6Column c' d i' j column last first => omega
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact Or.inr ⟨before, ⟨p, _, hps⟩, target, last, gate⟩

/-- **Entry PathAnc.** For the next occurrence `c` (rank `n`, not yet in the tower) with a
receiver registration and its `EdgeData`, every role earlier than its role is the source of a
registration strictly earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem entry_receiver_seen (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (R' : ReceiverRole hcode hseed ctx)
    (hR' : RBefore R' R) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = .receiver ctx R' := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed x =>
    have hinit := hseedC x href
    rw [hreg] at hinit
    cases R with
    | q6 col i =>
      obtain ⟨-, -, -, -, -, -, -, -, hcol, hi⟩ := hinit
      exact (not_before_q6_zero hcol hi hR').elim
    | _ => exact (hinit : False).elim
  | birth m =>
    obtain ⟨p, hp, -, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      rcases edge_cover edge R' hR' with rfl | hlt
      · exact ⟨p, hp, hps⟩
      · exact seen_of_reg T c hc (receiver_pathAnc T p (hc ▸ hp) before hps R' hlt)
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact (not_before_q6_zero firstColumn first hR').elim

end Receiver

end

#print axioms seen_of_reg
#print axioms back
#print axioms key_inj
#print axioms edge_cover
#print axioms receiver_parent
#print axioms receiver_pathAnc
#print axioms receiver_root
#print axioms q6_zero_parent
#print axioms entry_receiver_seen

end Tile.Section4.Round3.R5StarEntryAncestry
