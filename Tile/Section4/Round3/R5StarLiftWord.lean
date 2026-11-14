/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarLftCodebook
public import Tile.Section4.Round3.R5StarTravelWord

@[expose] public section


/-!
# The LIFT₁ word of an outgoing chain (W3 of `docs/r5-transport-proof.md` §1.3)

The installed LIFT₁ table (`LiftLft1R5Control`, read by `Engine.lift1`) on the word OUT hands it,
`true :: bits (render c mk)`, with no `S*` (`mk.sstar = none`) and turn digits other than
`(true, false)` (`digVal c.dig ∈ {0, 1, 3}`):

* **W3** `lift1_word`: the engine writes `true :: bits (render c {mk with sstar := some (sTarget k)})`
  (`k = digVal c.dig`) and ends at a final row of key `D` if the working digits of counter
  `sTarget k` are not all zero, `T` otherwise; `lift1_routeKey` is the same key through
  `LiftLft1R5Shear.finalRouteKey` (the `live` field of a `lift1` piece).
* **FirstModeD** `seedCB_target_any`: on the canonical block `seedCB N` the target counter of every
  chain has a nonzero working digit, so the key is `D`; `lift1_canonical` combines both and
  identifies the output with the first TRAVEL word `R5StarTravelWord.stageWord c mk N k 0 0`.
* `copy_output`: the two COPY passes between LIFT₁ and TRAVEL write their input unchanged.

Change against the paper (§1.3): the paper's **LiftDomain** (the structural `sourceStep` run on the
word never reaches `.bad`, then transfer through `R5StarLftCodebook.Codebook`) is replaced by a
direct run of the installed rows, symbol by symbol, using the visited-row lemmas proved in
`R5StarLftCodebook` (`d00_digit`, `pre_sep_nonhit`, `pre_sep_hit`, `scan_bit`, `post_*`, ...).
This proves the same W3 conclusion with no codebook-applicability step.  The hypotheses
`Framed c`, `c.cb.length = 15`, nonempty counters and probe of the paper are not needed; only
`sTarget k < c.cb.length` is.

No `sorry`, `axiom`, `native_decide`; no decision over the table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLiftWord

open Tile.Section4.Paper.SideEncoder (Mark)
open Tile.Section4.Round3.CarriedWord (Content Marks render recsFrom postSyms sTarget digVal)
open Tile.Section4.Round3.R5SelectSiteIndex (bits)
open Tile.Section4.Round3.PassDriverSelect (encF enc)
open Tile.Section4.Round3.R5StarLftCodebook (tableRun phi preRow)
open Tile.Section4.Round3.R5StarOutgoingSource (Engine)
open _root_.Tile.Section4.U4.LiftLft1R5Control (State written step initial finalKey)
open Tile.Section4.Round3.MacroSeedR5Word (seedCB)

/-! ## 1. The engine is the table run -/

theorem bitRun_lift1 : ∀ (s : State) (w : List Bool),
    R5StarOutgoingSource.bitRun (Engine.delta .lift1) s w = tableRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_lift1 (step s b) w
      simp only [R5StarOutgoingSource.bitRun, tableRun, Engine.delta]
      rw [ih]
      rfl

theorem engine_lift1_eq (w : List Bool) :
    Engine.output .lift1 w = (tableRun initial w).1 ∧
      Engine.finalState .lift1 w = (tableRun initial w).2 := by
  have h := bitRun_lift1 initial w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-! ## 2. Composing runs -/

/-- The table, from `s`, reads `l`, writes `o` and ends at `s'`. -/
def Runs (s : State) (l o : List Bool) (s' : State) : Prop := tableRun s l = (o, s')

theorem tableRun_append (s : State) (l₁ l₂ : List Bool) :
    tableRun s (l₁ ++ l₂) =
      ((tableRun s l₁).1 ++ (tableRun (tableRun s l₁).2 l₂).1,
        (tableRun (tableRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tableRun, ih]

theorem Runs.append {s s₁ s₂ : State} {l₁ l₂ o₁ o₂ : List Bool} (h₁ : Runs s l₁ o₁ s₁)
    (h₂ : Runs s₁ l₂ o₂ s₂) : Runs s (l₁ ++ l₂) (o₁ ++ o₂) s₂ := by
  unfold Runs at *
  rw [tableRun_append, h₁]
  simp only
  rw [h₂]

theorem Runs.nil (s : State) : Runs s [] [] s := rfl

theorem Runs.state {s s₁ s₂ : State} {l o : List Bool} (h : Runs s l o s₁) (e : s₁ = s₂) :
    Runs s l o s₂ := e ▸ h

/-! ## 3. Symbols as source six-bit words -/

theorem encF_S (b : Bool) : encF (.S b) = R5StarSourceBits.bits (R5StarSourceBits.separator b) := by
  cases b <;> rfl
theorem encF_D (b : Bool) : encF (.D b) = R5StarSourceBits.bits (R5StarSourceBits.digit b) := by
  cases b <;> rfl
theorem encF_P (b : Bool) : encF (.P b) = R5StarSourceBits.bits (R5StarSourceBits.bit b) := by
  cases b <;> rfl
theorem encF_cnt (b a : Bool) :
    encF (.cnt b a) = R5StarSourceBits.bits (R5StarSourceBits.bit b) ++
      R5StarSourceBits.bits (R5StarSourceBits.bit a) := by
  cases b <;> cases a <;> rfl
theorem encF_B (s d : Bool) : encF (.B s d) = R5StarSourceBits.bits (R5StarSourceBits.record s d) := by
  cases s <;> cases d <;> rfl
theorem encF_SEG (l : Bool) : encF (.SEG l) = R5StarSourceBits.bits (R5StarSourceBits.segment l) := by
  cases l <;> rfl
theorem encF_E : encF .E = R5StarSourceBits.bits R5StarSourceBits.endSymbol := rfl
theorem encF_flag (m : Mark) (em t : Bool) :
    encF (.flag m em t) = R5StarSourceBits.bits
      (R5StarSourceBits.make true (decide (m ≠ Mark.n)) (decide (m = Mark.f)) em t false) := by
  cases m <;> cases em <;> cases t <;> rfl

/-! ## 4. The phases -/

/-- The two turn digits lead to the `pre` row of distance `sTarget k`. -/
theorem digits_run (d₁ d₂ : Bool) (hk : (d₁, d₂) ≠ (true, false)) :
    Runs (phi .d00) (bits [.D d₁, .D d₂]) (bits [.D d₁, .D d₂])
      (preRow ⟨sTarget (digVal (d₁, d₂)), by cases d₁ <;> cases d₂ <;> decide⟩) := by
  have e : bits [CarriedWord.Sym.D d₁, .D d₂] = encF (.D d₁) ++ encF (.D d₂) := by
    simp [bits]
  rw [e, encF_D, encF_D]
  cases d₁ <;> cases d₂
  · exact Runs.append (R5StarLftCodebook.d00_digit false) (R5StarLftCodebook.d10_digit false)
  · exact Runs.append (R5StarLftCodebook.d00_digit false) (R5StarLftCodebook.d10_digit true)
  · exact absurd rfl hk
  · exact Runs.append (R5StarLftCodebook.d00_digit true) R5StarLftCodebook.d12_digit

theorem pre_cnts (dist : Fin 11) : ∀ (c : List (Bool × Bool)),
    Runs (preRow dist) (bits (c.map fun x => CarriedWord.Sym.cnt x.1 x.2))
      (bits (c.map fun x => CarriedWord.Sym.cnt x.1 x.2)) (preRow dist)
  | [] => Runs.nil _
  | (b, a) :: c => by
      rw [List.map_cons, R5SelectSiteIndex.bits_cons, encF_cnt, List.append_assoc]
      exact Runs.append (R5StarLftCodebook.pre_bit dist b)
        (Runs.append (R5StarLftCodebook.pre_bit dist a) (pre_cnts dist c))

/-- `pre` skips unstarred counters, one distance step per counter. -/
theorem pre_cbs : ∀ (cs : List (List (Bool × Bool))) (i d : ℕ) (hd : d < 11)
    (hlen : cs.length ≤ d),
    Runs (preRow ⟨d, hd⟩) (bits (CarriedWord.cbSyms none i cs))
      (bits (CarriedWord.cbSyms none i cs)) (preRow ⟨d - cs.length, by omega⟩)
  | [], _, d, hd, _ => by
      simp only [CarriedWord.cbSyms, List.length_nil, Nat.sub_zero]
      exact Runs.nil _
  | c :: cs, i, d, hd, hlen => by
      simp only [List.length_cons] at hlen
      have hS := R5StarLftCodebook.pre_sep_nonhit ⟨d, hd⟩ (by simp; omega)
      have ih := pre_cbs cs (i + 1) (d - 1) (by omega) (by omega)
      have hcb : CarriedWord.cbSyms none i (c :: cs) = .S false ::
          ((c.map fun x => CarriedWord.Sym.cnt x.1 x.2) ++ CarriedWord.cbSyms none (i + 1) cs) := by
        simp [CarriedWord.cbSyms]
      rw [hcb, R5SelectSiteIndex.bits_cons, R5SelectSiteIndex.bits_append, encF_S]
      refine Runs.state (Runs.append hS (Runs.append (pre_cnts _ c) ih)) ?_
      congr 1
      ext
      simp only [List.length_cons]
      omega

/-- `scan` reads the target counter and records a nonzero working digit. -/
theorem scan_cnts : ∀ (c : List (Bool × Bool)) (nz : Bool),
    Runs (phi (.scan false nz)) (bits (c.map fun x => CarriedWord.Sym.cnt x.1 x.2))
      (bits (c.map fun x => CarriedWord.Sym.cnt x.1 x.2))
      (phi (.scan false (nz || c.any Prod.snd)))
  | [], nz => by simpa using Runs.nil (phi (.scan false nz))
  | (b, a) :: c, nz => by
      rw [List.map_cons, R5SelectSiteIndex.bits_cons, encF_cnt, List.append_assoc]
      have h1 := R5StarLftCodebook.scan_bit false nz b
      have h2 := R5StarLftCodebook.scan_bit true nz a
      simp only [Bool.not_false, Bool.false_and, Bool.or_false, Bool.not_true, Bool.true_and]
        at h1 h2
      refine Runs.state (Runs.append h1 (Runs.append h2 (scan_cnts c (nz || a)))) ?_
      simp only [List.any_cons, Bool.or_assoc]

/-- Symbols the `post` phase copies. -/
def Safe (s : CarriedWord.Sym) : Prop := s ≠ .E ∧ s ≠ .S true

theorem post_sym (m : Bool) (s : CarriedWord.Sym) (h : Safe s) :
    Runs (phi (.post m)) (encF s) (encF s) (phi (.post m)) := by
  cases s with
  | cnt b a =>
      rw [encF_cnt]
      exact Runs.append (R5StarLftCodebook.post_bit m b) (R5StarLftCodebook.post_bit m a)
  | S st =>
      cases st
      · rw [encF_S]; exact R5StarLftCodebook.post_separator m
      · exact absurd rfl h.2
  | P x => rw [encF_P]; exact R5StarLftCodebook.post_bit m x
  | D x => rw [encF_D]; exact R5StarLftCodebook.post_digit m x
  | E => exact absurd rfl h.1
  | B st dg => rw [encF_B]; exact R5StarLftCodebook.post_record m st dg
  | SEG l => rw [encF_SEG]; exact R5StarLftCodebook.post_segment m l
  | flag f em t => rw [encF_flag]; exact R5StarLftCodebook.post_flag m _ _ _ _ _

theorem post_list (m : Bool) : ∀ (l : List CarriedWord.Sym), (∀ s ∈ l, Safe s) →
    Runs (phi (.post m)) (bits l) (bits l) (phi (.post m))
  | [], _ => Runs.nil _
  | s :: l, h => by
      rw [R5SelectSiteIndex.bits_cons]
      exact Runs.append (post_sym m s (h s (by simp))) (post_list m l fun x hx => h x (by simp [hx]))

theorem safe_cbSyms : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    ∀ s ∈ CarriedWord.cbSyms none i cs, Safe s
  | _, [] => by simp [CarriedWord.cbSyms]
  | i, c :: cs => by
      intro s hs
      simp only [CarriedWord.cbSyms, List.mem_cons, List.mem_append, List.mem_map] at hs
      rcases hs with rfl | ⟨x, _, rfl⟩ | hs
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact safe_cbSyms (i + 1) cs s hs

theorem safe_recsFrom (c : Content) (mk : Marks) (k r : ℕ) :
    ∀ s ∈ recsFrom c mk r k, Safe s := by
  intro s hs
  have := R5StarTravelWord.recSym_recsFrom c mk k r s hs
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact this

/-- After the target counter: a separator, then copied symbols, then `E`. -/
theorem rest_shape (c : Content) (mk : Marks) (i : ℕ) (cs : List (List (Bool × Bool))) :
    ∃ m, CarriedWord.cbSyms none i cs ++ R5ChainWord.tailSyms c mk =
      .S false :: (m ++ [.E]) ∧ ∀ s ∈ m, Safe s := by
  have htail : R5ChainWord.tailSyms c mk = .S false ::
      ((CarriedWord.Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
        recsFrom c mk 1 c.n) ++ .S false :: (c.probe.map .P ++ [.S false])) ++ [.E] := by
    simp [R5ChainWord.tailSyms, postSyms]
  have hsafe : ∀ s ∈ (CarriedWord.Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
        recsFrom c mk 1 c.n) ++ .S false :: (c.probe.map .P ++ [.S false]), Safe s := by
    intro s hs
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | ⟨y, _, rfl⟩ | rfl
    · exact ⟨by simp, by simp⟩
    · exact safe_recsFrom c mk _ _ s hs
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  rw [htail]
  cases cs with
  | nil => exact ⟨_, rfl, hsafe⟩
  | cons x cs =>
      refine ⟨(x.map fun y => CarriedWord.Sym.cnt y.1 y.2) ++ CarriedWord.cbSyms none (i + 1) cs ++
        (.S false :: ((CarriedWord.Sym.B (decide (mk.bstar = some 0))
          (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
            .S false :: (c.probe.map .P ++ [.S false]))), ?_, ?_⟩
      · simp [CarriedWord.cbSyms]
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs
            exact ⟨by simp, by simp⟩
          · exact safe_cbSyms _ _ s hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨by simp, by simp⟩
          · exact hsafe s hs

theorem cbSyms_congr (ss ss' : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → (ss = some j ↔ ss' = some j)) →
    CarriedWord.cbSyms ss i cs = CarriedWord.cbSyms ss' i cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have h0 := h i le_rfl (by simp)
      have ih := cbSyms_congr ss ss' (i + 1) cs (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [CarriedWord.cbSyms, ih, decide_eq_decide.mpr h0]

/-! ## 5. W3 -/

theorem final_key (b : Bool) :
    finalKey (phi (.final b)) = some (if b then .D else .T) := by
  cases b <;> rfl

/-- **W3 (LIFT₁ word).** -/
theorem lift1_word (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hk : c.dig ≠ (true, false)) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    Engine.output .lift1 (true :: bits (render c mk)) =
        true :: bits (render c { mk with sstar := some (sTarget (digVal c.dig)) }) ∧
      finalKey (Engine.finalState .lift1 (true :: bits (render c mk))) =
        some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T) := by
  set T := sTarget (digVal c.dig) with hT
  set ctr := c.cb.getD T [] with hctr
  have hT11 : T < 11 := by
    have key : ∀ d : Bool × Bool, d ≠ (true, false) → sTarget (digVal d) < 11 := by
      rintro ⟨_ | _, _ | _⟩ h <;> first | decide | exact absurd rfl h
    exact key c.dig hk
  have hsplit : c.cb = c.cb.take T ++ ctr :: c.cb.drop (T + 1) := by
    rw [hctr, R5StarTravelWord.getD_eq_getElem' hcb, ← List.drop_eq_getElem_cons hcb,
      List.take_append_drop]
  have hpl : (c.cb.take T).length = T := by simp; omega
  obtain ⟨m, hm, hms⟩ := rest_shape c mk (T + 1) (c.cb.drop (T + 1))
  have hin : render c mk = [.D c.dig.1, .D c.dig.2] ++ CarriedWord.cbSyms none 0 (c.cb.take T) ++
      (.S false :: ((ctr.map fun x => CarriedWord.Sym.cnt x.1 x.2) ++ (.S false :: (m ++ [.E])))) := by
    rw [R5ChainWord.render_eq, hs]
    conv_lhs => rw [hsplit]
    rw [R5StarTravelWord.cw_cbSyms_append, hpl, ← hm]
    simp [CarriedWord.cbSyms, List.append_assoc]
  have hout : render c { mk with sstar := some T } =
      [.D c.dig.1, .D c.dig.2] ++ CarriedWord.cbSyms none 0 (c.cb.take T) ++
      (.S true :: ((ctr.map fun x => CarriedWord.Sym.cnt x.1 x.2) ++ (.S false :: (m ++ [.E])))) := by
    have hts : R5ChainWord.tailSyms c { mk with sstar := some T } = R5ChainWord.tailSyms c mk := by
      simp only [R5ChainWord.tailSyms, R5ChainWord.recsFrom_sstar]
    rw [R5ChainWord.render_eq, hts]
    change [CarriedWord.Sym.D c.dig.1, .D c.dig.2] ++ CarriedWord.cbSyms (some T) 0 c.cb ++
      R5ChainWord.tailSyms c mk = _
    conv_lhs => rw [hsplit]
    rw [R5StarTravelWord.cw_cbSyms_append, hpl,
      cbSyms_congr (some T) none 0 (c.cb.take T) (fun j _ h2 => by simp; omega)]
    have hpost := cbSyms_congr (some T) none (T + 1) (c.cb.drop (T + 1))
      (fun j h1 _ => by simp; omega)
    simp only [CarriedWord.cbSyms, decide_true, Nat.zero_add, List.append_assoc,
      List.cons_append]
    rw [hpost, hm]
  have hpre : Runs (preRow ⟨T, hT11⟩) (bits (CarriedWord.cbSyms none 0 (c.cb.take T)))
      (bits (CarriedWord.cbSyms none 0 (c.cb.take T))) (preRow 0) :=
    Runs.state (pre_cbs (c.cb.take T) 0 T hT11 (by omega)) (by congr 1; ext; simp [hpl])
  have hrun := Runs.append (digits_run c.dig.1 c.dig.2 hk)
    (Runs.append hpre (Runs.append R5StarLftCodebook.pre_sep_hit
      (Runs.append (scan_cnts ctr false) (Runs.append (R5StarLftCodebook.scan_separator (ctr.any Prod.snd))
        (Runs.append (post_list (ctr.any Prod.snd) m hms) (R5StarLftCodebook.post_end _))))))
  have hrun' : Runs (phi .d00) (bits (render c mk)) (bits (render c { mk with sstar := some T }))
      (phi (.final (ctr.any Prod.snd))) := by
    convert hrun using 1
    · rw [hin]
      simp only [R5SelectSiteIndex.bits_append, R5SelectSiteIndex.bits_cons,
        R5SelectSiteIndex.bits_nil, encF_S, encF_E, List.append_assoc, List.append_nil]
    · rw [hout]
      simp only [R5SelectSiteIndex.bits_append, R5SelectSiteIndex.bits_cons,
        R5SelectSiteIndex.bits_nil, encF_S, encF_E, List.append_assoc, List.append_nil]
  have hfull : Runs initial (true :: bits (render c mk))
      (true :: bits (render c { mk with sstar := some T })) (phi (.final (ctr.any Prod.snd))) := by
    unfold Runs at hrun' ⊢
    simp only [tableRun, R5StarLftCodebook.header_facts.1, R5StarLftCodebook.header_facts.2.1,
      hrun']
  obtain ⟨eo, ef⟩ := engine_lift1_eq (true :: bits (render c mk))
  unfold Runs at hfull
  rw [eo, ef, hfull]
  exact ⟨rfl, final_key _⟩

/-- W3 through the route-key reader of a `lift1` piece. -/
theorem lift1_routeKey (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hk : c.dig ≠ (true, false)) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    _root_.Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey
        (Engine.finalState .lift1 (true :: bits (render c mk))) =
      some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T) := by
  unfold _root_.Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey
  rw [(lift1_word c mk hs hk hcb).2]
  cases (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd <;> rfl

/-! ## 6. FirstModeD -/

theorem any_snd_eq_anyW : ∀ (c : List (Bool × Bool)), c.any Prod.snd = R5TravelRouteOK.anyW c
  | [] => rfl
  | (_, a) :: c => by simp [R5TravelRouteOK.anyW, any_snd_eq_anyW c]

/-- **FirstModeD.** On the canonical block the target counter of chain `k` has a nonzero working
digit (its stored value `stageVal N k 0` is positive and fits the width). -/
theorem seedCB_target_any (N k : ℕ) : ((seedCB N).getD (sTarget k) []).any Prod.snd = true := by
  have h0 : 0 < (R5StarTravelWord.chainVals N k).length := by
    rcases R5StarTravelWord.chain_shape N k with h | h | h <;> omega
  have hs := R5StarTravelWord.slot_lt N k 0 h0
  have hslot := R5StarTravelWord.seedCB_slot N k 0 hs
  simp only [R5StarTravelWord.slot, Nat.add_zero] at hslot
  have hfit : R5StarTravelWord.stageVal N k 0 < 2 ^ (R5StarTravelWord.pbOf N k 0).length :=
    (R5StarTravelWord.stageOK_canonical ⟨0, (false, false), [], fun _ _ => [], []⟩
      ⟨none, none, none, none, none, none⟩ N k 0 h0).fits
  rw [hslot, any_snd_eq_anyW, R5TravelRouteOK.anyW_ctrOf _ _ hfit]
  simpa using (R5StarTravelWord.stageVal_pos N k 0 h0).ne'

/-- **W3 on canonical content.** On a word with the canonical block, LIFT₁ writes the first
TRAVEL word of chain `k = digVal c.dig` and ends with key `D`. -/
theorem lift1_canonical (c : Content) (mk : Marks) (N : ℕ) (hcb : c.cb = seedCB N)
    (hs : mk.sstar = none) (hk : c.dig ≠ (true, false)) :
    Engine.output .lift1 (true :: bits (render c mk)) =
        R5StarTravelWord.stageWord c mk N (digVal c.dig) 0 0 ∧
      finalKey (Engine.finalState .lift1 (true :: bits (render c mk))) = some .D ∧
      _root_.Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey
        (Engine.finalState .lift1 (true :: bits (render c mk))) = some .D := by
  have hlen : sTarget (digVal c.dig) < c.cb.length := by
    rw [hcb, R5StarTravelWord.seedCB_length]
    rcases R5StarTravelWord.chain_shape N (digVal c.dig) with h | h | h <;> omega
  have hany : (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd = true := by
    rw [hcb]; exact seedCB_target_any N _
  obtain ⟨ho, hkey⟩ := lift1_word c mk hs hk hlen
  have hr := lift1_routeKey c mk hs hk hlen
  rw [hany, if_pos rfl] at hkey hr
  refine ⟨?_, hkey, hr⟩
  rw [ho, R5StarTravelWord.stageWord_first c mk N _ hcb]

/-! ## 7. The two COPY passes after LIFT₁ -/

theorem bitRun_copy (j : _root_.Tile.Section4.U4.LiftCopyR5Family.Pass) : ∀ (w : List Bool),
    (R5StarOutgoingSource.bitRun (Engine.delta (.copy j)) () w).1 = w
  | [] => rfl
  | b :: w => by
      have ih := bitRun_copy j w
      simp only [R5StarOutgoingSource.bitRun, Engine.delta]
      rw [ih]

/-- **COPY passes** (§1.3): the installed copy engine writes its input word unchanged. -/
theorem copy_output (j : _root_.Tile.Section4.U4.LiftCopyR5Family.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  bitRun_copy j w

end Tile.Section4.Round3.R5StarLiftWord

#print axioms Tile.Section4.Round3.R5StarLiftWord.engine_lift1_eq
#print axioms Tile.Section4.Round3.R5StarLiftWord.lift1_word
#print axioms Tile.Section4.Round3.R5StarLiftWord.lift1_routeKey
#print axioms Tile.Section4.Round3.R5StarLiftWord.seedCB_target_any
#print axioms Tile.Section4.Round3.R5StarLiftWord.lift1_canonical
#print axioms Tile.Section4.Round3.R5StarLiftWord.copy_output
