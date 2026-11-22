/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Travel.TrvCodebook
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Chain.Word

@[expose] public section


/-!
# TRAVEL words along an outgoing chain (W4 of `docs/r5-transport-proof.md` §1.4)

The installed TRAVEL table (`Tile.Construction.Travel.TrvControl`, read by `Engine.travel`) on the
words of an outgoing chain whose counter block is the canonical `seedCB N`.

* **TravelSymBridge-1** `engine_travel_eq_tRun`: `Engine.output/finalState (.travel μ)` is the
  run `tRun (initial μ)` of `Tile.Construction.Travel.RouteOK` (same recursion).
* **TravelSymBridge-2** `toT`, `symBits_toT`: carried-word symbols as TRAVEL six-bit symbols,
  with the same bits (`bits = flatMap encF`).
* `render_toT_star`, `render_toT_none`: a rendered word whose counter block is
  `pre ++ ctr :: post` is, symbol for symbol, `trvWord` (star on `ctr`) or `trvWord0` (no star),
  with tail `trvTail c mk`; `tailOK_trvTail`: that tail is accepted by TRAVEL's `post` phase.
* **StageWord / StageOK.**  For chain `k` and stage `j` (slot `slot k j = sTarget k + j`, value
  `stageVal N k j = seedCounters N` at that slot) `stageOf c mk N k j` is the `Stage` of
  `Tile.Construction.Travel.RouteOK` and `stageWord c mk N k j q` the word of pass `q`:
  slots `sTarget k ‥ slot-1` spent, the current slot holding `stageVal - q`, the star on it.
  `stageWord_eq` identifies it with `Stage.word`; `stageOK_canonical` proves `StageOK`.
  `stageWord_first`: for `c.cb = seedCB N` the first stage word at `q = 0` is
  `render c {mk with sstar := some (sTarget k)}` (LIFT₁'s output, §1.3).
* **W4** (from the proved `Tile.Construction.Travel.TrvCodebook.codebook`):
  `travel_step` (`q < V`: output the next pass's word, key `contD`/`contT`),
  `travel_exit` (`q = V`, not the last stage: output the next stage's first word, key
  `exitKey pk true`), `travel_last` (`q = V`, last stage: output
  `render (spentContent k c) {mk with sstar := none}`, key `exitKey pk false`, a TDN key);
  `prog_move`/`prog_last` give the program key `pk` of each exit.

Change against the paper (§1.4): the stage values are read from the slots of `seedCounters N`
(`stageVal`), and `stageVal_eq_chain` identifies them with `counters N W WH k` (`V_j`).
The paper's `C(j,q)` is `stageCB N k j (V_j - q)`.  Nothing else changes.

No `sorry`, `axiom`, `native_decide`; no decision over a table or stock.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms
  flagSyms postSyms sTarget)
open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf
  anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Select.Select (encF enc)
open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)
open Tile.Construction.Travel.TrvKey (Key Mode)
open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)
open Tile.Construction.Passes.Out.OutgoingSource (Engine)

/-! ## 1. TravelSymBridge-1 -/

theorem bitRun_travel (μ : Mode) : ∀ (s : Tile.Construction.Travel.TrvControl.State)
    (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.travel μ)) s w = tRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_travel μ (Tile.Construction.Travel.TrvControl.step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tRun, Engine.delta]
      rw [ih]
      rfl

/-- **TravelSymBridge-1.** The installed TRAVEL engine is `tRun` from its header state. -/
theorem engine_travel_eq_tRun (μ : Mode) (w : List Bool) :
    Engine.output (.travel μ) w = (tRun (initial μ) w).1 ∧
      Engine.finalState (.travel μ) w = (tRun (initial μ) w).2 := by
  have h := bitRun_travel μ (initial μ) w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-! ## 2. TravelSymBridge-2 -/

/-- Carried-word symbols as TRAVEL symbols (§1.4, by cases; the last three are
`Tile.Construction.Select.Select.enc` read as six fields). -/
def toT : Tile.Construction.Passes.Out.CarriedWord.Sym → List Tile.Construction.Travel.RouteOK.Sym
  | .cnt b a => [bitS b, bitS a]
  | .S st => [sS st]
  | .P x => [bitS x]
  | .D x => [dS x]
  | .E => [eS]
  | .B st dg => [⟨false, false, true, true, st, dg⟩]
  | .SEG l => [⟨false, true, false, false, l, false⟩]
  | .flag m em t => [⟨true, decide (m ≠ Mark.n), decide (m = Mark.f), em, t, false⟩]

theorem symBits_toT_sym (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : symBits (toT s) =
    encF s := by
  cases s <;> rfl

theorem symBits_append (l₁ l₂ : List Tile.Construction.Travel.RouteOK.Sym) :
    symBits (l₁ ++ l₂) = symBits l₁ ++ symBits l₂ := by
  simp [symBits]

/-- **TravelSymBridge-2.** -/
theorem symBits_toT (l : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    symBits (l.flatMap toT) = bits l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.flatMap_cons, symBits_append, ih, symBits_toT_sym,
          Tile.Construction.Select.SiteIndex.bits_cons]

/-! ## 3. Rendered words as TRAVEL words -/

theorem cw_cbSyms_append (ss : Option ℕ) : ∀ (i : ℕ) (a b : List (List (Bool × Bool))),
    Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i (a ++ b) =
      Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i a ++
          Tile.Construction.Passes.Out.CarriedWord.cbSyms ss (i + a.length) b
  | i, [], b => by simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms]
  | i, c :: a, b => by
      simp only [List.cons_append, Tile.Construction.Passes.Out.CarriedWord.cbSyms,
          cw_cbSyms_append ss (i + 1) a b,
        List.length_cons, List.append_assoc]
      rw [show i + 1 + a.length = i + (a.length + 1) by omega]

theorem toT_cnts (c : List (Bool × Bool)) :
    (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2).flatMap toT =
        ctrSyms c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
      obtain ⟨b, a⟩ := x
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem toT_cbSyms_unstarred (ss : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → ss ≠ some j) →
    (Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs).flatMap toT =
        Tile.Construction.Travel.RouteOK.cbSyms cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hi : decide (ss = some i) = false := by
        simpa using h i le_rfl (by simp)
      have ih := toT_cbSyms_unstarred ss (i + 1) cs
        (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, hi, List.flatMap_cons,
          List.flatMap_append, toT_cnts, ih]
      rfl

/-- The TRAVEL tail of a rendered word: `B0 · records · S · P · S · E`. -/
def trvTail (c : Content) (mk : Marks) : List Tile.Construction.Travel.RouteOK.Sym :=
  ((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
    recsFrom c mk 1 c.n) ++ postSyms c).flatMap toT

theorem trvTail_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    trvTail { c with cb := x } { mk with sstar := y } = trvTail c mk := by
  simp only [trvTail, Tile.Construction.Chain.Word.recsFrom_cb,
      Tile.Construction.Chain.Word.recsFrom_sstar]
  rfl

/-- A rendered word with the star on the counter `ctr` is `trvWord`. -/
theorem render_toT_star (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = some pre.length) :
    (render c mk).flatMap toT = trvWord c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred (some pre.length) 0 pre (fun j _ h2 => by simp; omega)
  have h2 := toT_cbSyms_unstarred (some pre.length) (pre.length + 1) post
    (fun j h1 _ => by simp; omega)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    decide_true, Tile.Construction.Chain.Word.tailSyms, trvWord, trvTail, List.cons_append,
        List.append_assoc]
  rfl

/-- A rendered word with no star whose counter block is `pre ++ ctr :: post` is `trvWord0`. -/
theorem render_toT_none (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = none) :
    (render c mk).flatMap toT = trvWord0 c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred none 0 pre (fun j _ _ => by simp)
  have h2 := toT_cbSyms_unstarred none (pre.length + 1) post (fun j _ _ => by simp)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    Tile.Construction.Chain.Word.tailSyms, trvWord0, trvTail, List.cons_append, List.append_assoc]
  rfl

/-! ### The tail is post-safe -/

/-- Record-body symbols. -/
def RecSym : Tile.Construction.Passes.Out.CarriedWord.Sym → Prop
  | .B _ _ => True
  | .SEG _ => True
  | .flag _ _ _ => True
  | _ => False

theorem recSym_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    ∀ s ∈ flagSyms L em t i ms, RecSym s
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro s hs
      simp only [flagSyms, List.mem_cons] at hs
      rcases hs with rfl | hs
      · trivial
      · exact recSym_flagSyms L em t (i + 1) ms s hs

theorem recSym_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (d : Fin 4) : ∀ s ∈ segSyms c live em t r d, RecSym s := by
  intro s hs
  simp only [segSyms, List.mem_cons] at hs
  rcases hs with rfl | hs
  · trivial
  · exact recSym_flagSyms _ _ _ _ _ s hs

theorem recSym_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    ∀ s ∈ recsFrom c mk r k, RecSym s
  | 0, _ => by simp [recsFrom]
  | k + 1, r => by
      intro s hs
      simp only [recsFrom, recSyms, segsOf, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs) | hs
      · trivial
      · rcases hs with ((hs | hs) | hs) | hs <;> exact recSym_segSyms _ _ _ _ _ _ s hs
      · exact recSym_recsFrom c mk k (r + 1) s hs

theorem postSafe_toT (s : Tile.Construction.Passes.Out.CarriedWord.Sym) (h1 : s ≠ .E)
    (h2 : s ≠ .S true) :
    PostSafe (toT s) := by
  intro x hx
  cases s with
  | cnt b a =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> cases b <;> cases a <;> decide
  | S st =>
      cases st
      · simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; decide
      · exact absurd rfl h2
  | P y =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases y <;> decide
  | D y =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases y <;> decide
  | E => exact absurd rfl h1
  | B st dg =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases st <;> cases dg <;> decide
  | SEG l =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases l <;> decide
  | flag m em t =>
      simp only [toT, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; cases m <;> cases em <;> cases t <;> decide

theorem postSafe_flatMap (l : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (h : ∀ s ∈ l, s ≠ .E ∧ s ≠ .S true) :
    PostSafe (l.flatMap toT) := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  exact postSafe_toT s (h s hs).1 (h s hs).2 x hx

/-- **The tail is accepted by the `post` phase** (the `tail` field of `StageOK`). -/
theorem tailOK_trvTail (c : Content) (mk : Marks) : TailOK (trvTail c mk) := by
  refine ⟨((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
      recsFrom c mk 1 c.n) ++ Tile.Construction.Passes.Out.CarriedWord.Sym.S false ::
        (c.probe.map Tile.Construction.Passes.Out.CarriedWord.Sym.P ++
            [Tile.Construction.Passes.Out.CarriedWord.Sym.S false])).flatMap toT, [], ?_, ?_⟩
  · simp only [trvTail, postSyms, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · apply postSafe_flatMap
    intro s hs
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | ⟨y, _, rfl⟩ | rfl
    · exact ⟨by simp, by simp⟩
    · have := recSym_recsFrom c mk c.n 1 s hs
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact this
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩

/-! ## 4. The canonical stages of chain `k` -/

/-- The counter values of chain `k` (`Tile.Construction.Model.Scale.counters` at the fixed
widths). -/
def chainVals (N k : ℕ) : List ℕ :=
  Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
      (Tile.Construction.Model.Scale.widths N).2 k

/-- The zero-based slot of stage `j` of chain `k`. -/
def slot (k j : ℕ) : ℕ := sTarget k + j

/-- The stored value of stage `j` of chain `k` (the slot of `seedCounters`). -/
def stageVal (N k j : ℕ) : ℕ := (seedCounters N).getD (slot k j) 0

/-- A counter with its working digits spent. -/
def spentC (s : Ctr) : Ctr := s.map fun x => (x.1, false)

/-- The pristine digits of the current slot. -/
def pbOf (N k j : ℕ) : List Bool := ((seedCB N).getD (slot k j) []).map Prod.fst

/-- The counters before the current slot: those before the chain unchanged, the chain's
earlier stages spent. -/
def preCB (N k j : ℕ) : List Ctr :=
  (seedCB N).take (sTarget k) ++ (((seedCB N).drop (sTarget k)).take j).map spentC

/-- The counters after the current slot. -/
def postCB (N k j : ℕ) : List Ctr := (seedCB N).drop (slot k j + 1)

/-- The counter block of stage `j` with current value `u` (the paper's `C(j, V_j - u)`). -/
def stageCB (N k j u : ℕ) : List Ctr := preCB N k j ++ ctrOf (pbOf N k j) u :: postCB N k j

/-- The `Tile.Construction.Travel.RouteOK` stage of stage `j` of chain `k`. -/
def stageOf (c : Content) (mk : Marks) (N k j : ℕ) : Stage :=
  ⟨c.dig.1, c.dig.2, preCB N k j, pbOf N k j, postCB N k j, trvTail c mk⟩

/-- **The stage word `W_j(q)`** of pass `q` of stage `j`. -/
def stageWord (c : Content) (mk : Marks) (N k j q : ℕ) : List Bool :=
  true :: bits (render { c with cb := stageCB N k j (stageVal N k j - q) }
    { mk with sstar := some (slot k j) })

/-! ### Shape of the chains -/

theorem chain_shape (N k : ℕ) :
    (sTarget k = 0 ∧ (chainVals N k).length = 2 ∧ Tile.Construction.Chain.Word.chainLast k = 1) ∨
    (sTarget k = 5 ∧ (chainVals N k).length = 3 ∧ Tile.Construction.Chain.Word.chainLast k = 7) ∨
    (sTarget k = 10 ∧ (chainVals N k).length = 5 ∧ Tile.Construction.Chain.Word.chainLast k =
        14) := by
  rcases k with _ | _ | k
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem seedCB_length (N : ℕ) : (seedCB N).length = 15 := by
  simp [seedCB, Tile.Construction.Seed.MacroSeedWord.seedCounters_length]

theorem slot_lt (N k j : ℕ) (hj : j < (chainVals N k).length) : slot k j < 15 := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem slot_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    slot k j = Tile.Construction.Chain.Word.chainLast k := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

/-! ### Values -/

theorem stageVal_eq_chain (N k j : ℕ) (hj : j < (chainVals N k).length) :
    stageVal N k j = (chainVals N k).getD j 0 := by
  rcases k with _ | _ | k
  · have : j < 2 := hj
    interval_cases j <;> rfl
  · have : j < 3 := hj
    interval_cases j <;> rfl
  · have : j < 5 := hj
    interval_cases j <;> rfl

theorem stageVal_pos (N k j : ℕ) (hj : j < (chainVals N k).length) : 0 < stageVal N k j := by
  rw [stageVal_eq_chain N k j hj]
  have hh := Tile.Construction.Model.Scale.passRows_add_le_height N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2
  rcases k with _ | _ | k
  · have : j < 2 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega
  · have : j < 3 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega
  · have : j < 5 := hj
    interval_cases j <;> simp [chainVals, Tile.Construction.Model.Scale.counters] <;> omega

theorem mem_pad5 {l : List ℕ} {v : ℕ} (h : v ∈ pad5 l) : v ∈ l ∨ v = 0 := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_replicate.mp h).2

theorem counters_le (N v k : ℕ)
    (h : v ∈ Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 k) :
    v ≤ 2 * Tile.Construction.Model.Scale.height N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 + 1 - Tile.Construction.Model.Scale.passRows
        N := by
  have hh := Tile.Construction.Model.Scale.passRows_add_le_height N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2
  rcases k with _ | _ | k
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl <;> omega
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl | rfl <;> omega
  · simp only [Tile.Construction.Model.Scale.counters, List.mem_cons, List.not_mem_nil, or_false]
      at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem seedCounters_le (N v : ℕ) (hv : v ∈ seedCounters N) :
    v ≤ Tile.Construction.Model.Scale.maxCounter N (Tile.Construction.Model.Scale.widths N).1
        (Tile.Construction.Model.Scale.widths N).2 := by
  rw [Tile.Construction.Model.Scale.maxCounter_eq]
  have hv' : v ∈ pad5 (Tile.Construction.Model.Scale.counters N
      (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2 0) ++
      pad5 (Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 1) ++
      pad5 (Tile.Construction.Model.Scale.counters N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 3) := hv
  rcases List.mem_append.mp hv' with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases mem_pad5 h with h | rfl
      · exact counters_le N v 0 h
      · exact Nat.zero_le _
    · rcases mem_pad5 h with h | rfl
      · exact counters_le N v 1 h
      · exact Nat.zero_le _
  · rcases mem_pad5 h with h | rfl
    · exact counters_le N v 3 h
    · exact Nat.zero_le _

theorem seedCounters_lt (N i : ℕ) :
    (seedCounters N).getD i 0 < 2 ^ (Tile.Construction.Model.Scale.widths N).1 := by
  have hW := (Tile.Construction.Model.Scale.widths_spec N).1
  have hle : (seedCounters N).getD i 0 ≤
      Tile.Construction.Model.Scale.maxCounter N (Tile.Construction.Model.Scale.widths N).1
          (Tile.Construction.Model.Scale.widths N).2 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (seedCounters N)[i]? with
    | none => simp
    | some v => exact seedCounters_le N v (List.mem_of_getElem? h)
  calc (seedCounters N).getD i 0
      < 2 ^ Nat.size (Tile.Construction.Model.Scale.maxCounter N
          (Tile.Construction.Model.Scale.widths N).1 (Tile.Construction.Model.Scale.widths N).2) :=
        lt_of_le_of_lt hle (Nat.lt_size_self _)
    _ ≤ 2 ^ (Tile.Construction.Model.Scale.widths N).1 := by
        apply Nat.pow_le_pow_right (by norm_num)
        exact le_of_le_of_eq (le_max_right 1 _) hW.symm

/-! ### The canonical counters -/

theorem ctrOf_padded : ∀ (w v : ℕ),
    ctrOf (Tile.Construction.Model.Params.paddedBitsLE w v) v =
        (Tile.Construction.Model.Params.paddedBitsLE w v).map fun b => (b, b)
  | 0, _ => rfl
  | w + 1, v => by
      simp only [Tile.Construction.Model.Params.paddedBitsLE, ctrOf, List.map_cons,
          ctrOf_padded w (v / 2)]

theorem ctrOf_zero : ∀ (pb : List Bool), ctrOf pb 0 = pb.map fun b => (b, false)
  | [] => rfl
  | b :: pb => by simp [ctrOf, ctrOf_zero pb]

theorem seedCB_getD (N i : ℕ) (hi : i < 15) :
    (seedCB N).getD i [] =
      (Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths N).1
          ((seedCounters N).getD i 0)).map
        fun b => (b, b) := by
  have hl : i < (seedCounters N).length := by
      rw [Tile.Construction.Seed.MacroSeedWord.seedCounters_length]; exact hi
  simp only [seedCB, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some]

theorem pbOf_eq (N k j : ℕ) (hs : slot k j < 15) :
    pbOf N k j = Tile.Construction.Model.Params.paddedBitsLE
        (Tile.Construction.Model.Scale.widths N).1 (stageVal N k j) := by
  simp only [pbOf, seedCB_getD N _ hs, List.map_map, stageVal]
  conv_rhs => rw [← List.map_id (Tile.Construction.Model.Params.paddedBitsLE _ _)]
  rfl

/-- The current slot of `seedCB` is the counter of its stored value. -/
theorem seedCB_slot (N k j : ℕ) (hs : slot k j < 15) :
    (seedCB N).getD (slot k j) [] = ctrOf (pbOf N k j) (stageVal N k j) := by
  rw [pbOf_eq N k j hs, ctrOf_padded, seedCB_getD N _ hs]
  rfl

theorem spentC_slot (N k j : ℕ) (hs : slot k j < 15) :
    spentC ((seedCB N).getD (slot k j) []) = ctrOf (pbOf N k j) 0 := by
  rw [ctrOf_zero, pbOf, spentC, List.map_map]
  rfl

theorem preCB_length (N k j : ℕ) (hs : slot k j < 15) : (preCB N k j).length = slot k j := by
  have := seedCB_length N
  simp only [preCB, slot] at hs ⊢
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop, this]
  omega

theorem postCB_length (N k j : ℕ) : (postCB N k j).length = 15 - (slot k j + 1) := by
  simp [postCB, seedCB_length]

theorem getD_eq_getElem' {l : List Ctr} {i : ℕ} (h : i < l.length) : l.getD i [] = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem preCB_succ (N k j : ℕ) (hs : slot k j < 15) :
    preCB N k (j + 1) = preCB N k j ++ [ctrOf (pbOf N k j) 0] := by
  have hl := seedCB_length N
  have hd : j < ((seedCB N).drop (sTarget k)).length := by
    simp only [List.length_drop, hl]; unfold slot at hs; omega
  rw [← spentC_slot N k j hs, preCB, preCB, List.take_succ_eq_append_getElem hd, List.map_append,
    List.append_assoc, List.getElem_drop, getD_eq_getElem' (by rw [hl]; exact hs)]
  rfl

theorem postCB_succ (N k j : ℕ) (hs : slot k j + 1 < 15) :
    postCB N k j = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) := by
  have hs' : slot k (j + 1) < 15 := by unfold slot at hs ⊢; omega
  have hl := seedCB_length N
  rw [← seedCB_slot N k (j + 1) hs', postCB, postCB,
    List.drop_eq_getElem_cons (by rw [hl]; exact hs), getD_eq_getElem' (by rw [hl]; exact hs')]
  rfl

/-- The block of the first pass of stage `0` is the canonical block. -/
theorem stageCB_first (N k : ℕ) (hs : slot k 0 < 15) :
    stageCB N k 0 (stageVal N k 0) = seedCB N := by
  have hl := seedCB_length N
  rw [stageCB, ← seedCB_slot N k 0 hs, preCB, postCB, List.take_zero, List.map_nil,
    List.append_nil, getD_eq_getElem' (by rw [hl]; exact hs)]
  simp only [slot, Nat.add_zero]
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

/-- `spend` as take / spent middle / drop. -/
theorem spend_split (l : List Ctr) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi < l.length) :
    Tile.Construction.Chain.Word.spend lo hi l =
      l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC ++
        spentC (l.getD hi []) :: l.drop (hi + 1) := by
  rw [getD_eq_getElem' hhi]
  apply List.ext_getElem
  · simp [Tile.Construction.Chain.Word.length_spend]; omega
  · intro i h1 h2
    simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
    by_cases ha : i < lo
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
      simp [show ¬ (lo ≤ i) by omega]
    · by_cases hb : i < hi
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop]
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [Tile.Construction.Chain.Word.zeroW, spentC]
        congr 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hc : i = hi
        · subst hc
          simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
          rw [if_pos ⟨by omega, le_rfl⟩]
          have : i - (min lo l.length + min (i - lo) (l.length - lo)) = 0 := by omega
          simp only [this, List.getElem_cons_zero, Tile.Construction.Chain.Word.zeroW, spentC]
        · have hlen : (l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC).length = hi := by
            simp; omega
          obtain ⟨t, ht⟩ : ∃ t, i - hi = t + 1 := ⟨i - hi - 1, by omega⟩
          simp only [hlen, ht, List.getElem_cons_succ, List.getElem_drop]
          rw [if_neg (by omega)]
          congr 1
          omega

/-- The final block of the last stage is `spend (sTarget k) (chainLast k) (seedCB N)`. -/
theorem stageCB_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    preCB N k j ++ ctrOf (pbOf N k j) 0 :: postCB N k j =
      Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
          (seedCB N) := by
  have hs : slot k j < 15 := slot_lt N k j (by omega)
  have hlast := slot_last N k j hj
  have hl := seedCB_length N
  rw [spend_split _ _ _ (by rw [← hlast]; unfold slot; omega) (by rw [hl, ← hlast]; exact hs),
    ← hlast, ← spentC_slot N k j hs, preCB, postCB]
  simp only [slot, Nat.add_sub_cancel_left, List.append_assoc]

/-! ### StageWord and StageOK -/

/-- **StageWord.** -/
theorem stageWord_eq (c : Content) (mk : Marks) (N k j q : ℕ)
    (hj : j < (chainVals N k).length) :
    stageWord c mk N k j q =
      true :: symBits ((stageOf c mk N k j).word (stageVal N k j - q)) := by
  have hs := slot_lt N k j hj
  unfold stageWord
  rw [← symBits_toT, render_toT_star _ _ (preCB N k j) (ctrOf (pbOf N k j) (stageVal N k j - q))
    (postCB N k j) rfl (by simp [preCB_length N k j hs]), trvTail_eq]
  rfl

/-- **StageOK on canonical content.** -/
theorem stageOK_canonical (c : Content) (mk : Marks) (N k j : ℕ)
    (hj : j < (chainVals N k).length) : StageOK (stageOf c mk N k j) (stageVal N k j) := by
  have hs := slot_lt N k j hj
  refine ⟨?_, ?_, ?_, tailOK_trvTail c mk⟩
  · show (preCB N k j).length < 15
    rw [preCB_length N k j hs]; exact hs
  · show (preCB N k j).length + 1 + (postCB N k j).length = 15
    rw [preCB_length N k j hs, postCB_length]; omega
  · show stageVal N k j < 2 ^ (pbOf N k j).length
    rw [pbOf_eq N k j hs, Tile.Construction.Model.Params.paddedBitsLE_length]
    exact seedCounters_lt N _

/-- The first TRAVEL word of chain `k` is LIFT₁'s output word (§1.3). -/
theorem stageWord_first (c : Content) (mk : Marks) (N k : ℕ) (hcb : c.cb = seedCB N) :
    stageWord c mk N k 0 0 = true :: bits (render c { mk with sstar := some (sTarget k) }) := by
  have hs : slot k 0 < 15 := slot_lt N k 0 (by rcases chain_shape N k with h | h | h <;> omega)
  unfold stageWord
  rw [Nat.sub_zero, stageCB_first N k hs, ← hcb]
  rfl

/-! ## 5. W4: the TRAVEL countdown on the installed table -/

/-- **W4, decrement pass.** On pass `q < V_j` of stage `j` the installed TRAVEL engine (mode
`modeAt V_j q = D`) writes the word of pass `q + 1` and ends with `contD` (`V_j - q - 1 ≠ 0`)
or `contT`. -/
theorem travel_step (c : Content) (mk : Marks) (N k j q : ℕ) (hj : j < (chainVals N k).length)
    (hq : q < stageVal N k j) :
    Engine.output (.travel (modeAt (stageVal N k j) q)) (stageWord c mk N k j q) =
        stageWord c mk N k j (q + 1) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) q))
          (stageWord c mk N k j q)) =
        some (.live (if stageVal N k j - q - 1 ≠ 0 then .contD else .contT)) := by
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_keys_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS q hq
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS q hq.le
  have h1 := Tile.Construction.Travel.RouteOK.leg_run S V hS (q + 1) hq
  rw [h0, h1] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V q) (stageWord c mk N k j q)
  rw [eo, ef, stageWord_eq c mk N k j q hj, stageWord_eq c mk N k j (q + 1) hj]
  exact ⟨hout, hkey⟩

/-- **W4, exit to the next stage.** On pass `q = V_j` of a non-final stage `j` the engine (mode
`T`) writes the first word of stage `j + 1` and ends with `exitKey pk true`
(`nextD`/`delayD`/`tdmD`), `pk` the program key of the slot. -/
theorem travel_exit (c : Content) (mk : Marks) (N k j : ℕ) (hj : j + 1 < (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = false) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) = stageWord c mk N k (j + 1) 0 ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk true)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  have hs1 : slot k j + 1 < 15 := by
    have := slot_lt N k (j + 1) hj; unfold slot at this ⊢; omega
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hpost : S.post = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) :=
    postCB_succ N k j hs1
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_exit_move_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS
    pk _ _ hpost (by rw [hpre]; exact hpk) htdn
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS V le_rfl
  rw [h0] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  have hnz : anyW (ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1))) = true := by
    have hs' : slot k (j + 1) < 15 := slot_lt N k (j + 1) hj
    have hlt : stageVal N k (j + 1) < 2 ^ (pbOf N k (j + 1)).length :=
      (stageOK_canonical c mk N k (j + 1) hj).fits
    rw [Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hlt]
    simpa using (stageVal_pos N k (j + 1) hj).ne'
  rw [hnz] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', stageWord_eq c mk N k (j + 1) 0 hj, Nat.sub_zero]
  refine ⟨?_, hkey⟩
  rw [hout]
  show true :: symBits (trvWord c.dig.1 c.dig.2 (preCB N k j ++ [ctrOf (pbOf N k j) 0]) _ _ _) = _
  rw [← preCB_succ N k j hs]
  rfl

/-- **W4, the last exit.** On pass `q = V_j` of the last stage the engine (mode `T`) erases the
star and writes `render (spentContent k c) {mk with sstar := none}` (every working digit of the
chain's slots spent), ending with the TDN key `exitKey pk false`. -/
theorem travel_last (c : Content) (mk : Marks) (N k j : ℕ) (hcb : c.cb = seedCB N)
    (hj : j + 1 = (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = true) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) =
        true :: bits (render (Tile.Construction.Chain.Word.spentContent k c)
            { mk with sstar := none }) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk false)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hrun := Tile.Construction.Travel.RouteOK.term_pass_tdn S.x S.y S.pre (ctrOf S.pb 0) S.post
      S.tl pk
    hS.pre_lt (Tile.Construction.Travel.RouteOK.anyW_ctrOf_zero _) (by rw [hpre]; exact hpk) htdn
        hS.tail
  have hmT : modeAt V V = .T := by simp [modeAt]
  obtain ⟨hout, hkey⟩ := Tile.Construction.Travel.RouteOK.table_pass
      Tile.Construction.Travel.TrvCodebook.codebook .T
    (S.word 0) (exitKey pk false) (by rw [Tile.Construction.Travel.RouteOK.Stage.word, hrun])
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', Nat.sub_self, hmT]
  refine ⟨?_, hkey⟩
  have hcb' : (Tile.Construction.Chain.Word.spentContent k c).cb = S.pre ++ ctrOf S.pb 0 ::
      S.post := by
    simp only [Tile.Construction.Chain.Word.spentContent, hcb]
    exact (stageCB_last N k j hj).symm
  rw [hout, Tile.Construction.Travel.RouteOK.Stage.word, hrun]
  show true :: symBits (trvWord0 S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl) = _
  rw [← symBits_toT, render_toT_none _ _ S.pre (ctrOf S.pb 0) S.post hcb' rfl]
  have ht : trvTail (Tile.Construction.Chain.Word.spentContent k c) { mk with sstar := none } =
      trvTail c mk :=
    trvTail_eq c mk _ _
  rw [ht]
  rfl

end Tile.Construction.Travel.Word

#print axioms Tile.Construction.Travel.Word.engine_travel_eq_tRun
#print axioms Tile.Construction.Travel.Word.symBits_toT
#print axioms Tile.Construction.Travel.Word.render_toT_star
#print axioms Tile.Construction.Travel.Word.render_toT_none
#print axioms Tile.Construction.Travel.Word.tailOK_trvTail
#print axioms Tile.Construction.Travel.Word.stageWord_eq
#print axioms Tile.Construction.Travel.Word.stageOK_canonical
#print axioms Tile.Construction.Travel.Word.stageWord_first
#print axioms Tile.Construction.Travel.Word.stageVal_eq_chain
#print axioms Tile.Construction.Travel.Word.stageVal_pos
#print axioms Tile.Construction.Travel.Word.stageCB_last
#print axioms Tile.Construction.Travel.Word.travel_step
#print axioms Tile.Construction.Travel.Word.travel_exit
#print axioms Tile.Construction.Travel.Word.travel_last
