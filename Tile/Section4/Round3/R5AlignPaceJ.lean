/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AttributionSlots2
public import Tile.Section4.Round3.R5Lift1J

@[expose] public section


/-!
# ALIGN and PACE in the joint system: the passes between SELECT's exit and FUP

an earlier analysis §2 found that no slot covers the passes between the selected SELECT exit (an
ALIGN head, `R5SelectRegionalRun.exitMoveJ`) and the native dispatch chain, which starts at
FUP (`R5DispatchTransaction2.chainS`).  This file supplies those passes as J-form pieces
(decision D: runs of the world system itself, through receiver laws), following the OUT
template of `R5OutStationsJ` / `R5OutRotated`.

## 1. The pass sequence (§1, pure, proved)

From `CarriedWord.carried_word_protocol` (`CarriedWord.lean:1885`) and
`CarriedWord.cursor_invariant` (`CarriedWord.lean:800`): SELECT on
`render c (selInMarks (p, s))` writes `render c (stage (p, s) j n 0)` and exposes `ALIGN`;
then exactly `n + 1` post-SELECT passes `i = 0, …, n` run, pass `i` reading
`render c (stage … i)` and exposing `stageKey j n (i + 1)` (`CarriedWord.lean:786`):

* `i ≤ j − 1`: ALIGN, exposing ALIGN; `i = j`: ALIGN (the FOUND pass), exposing PACE;
* `j < i < n`: PACE, exposing PACE; `i = n`: PACE, exposing `OUT`, whose physical key on the
  BF tables is `FUP` (`PassDriverBFTable.kidOf`, `PassDriverBFGenerated.lean:13`).

So the native word path is **SELECT → ALIGN^(j+1) → PACE^(n−j) → FUP → FAN**, and
`native_j_lt` shows `j < n` for every native SELECT argument, so PACE always occurs
(`pace_count_pos`).  Each pass is a row of the BF choice driver of a certified table
(`PassDriverBFTable.BFTable`) from `phaseStart j i` (`alignS` for `i ≤ j`, `paceS` after),
key ids `keyALIGN`, `keyPACE`, `keyFUP` (on the generated tables `0, 2, 1`, `bterm = 3`,
`PassDriverBFGenerated.lean:38-41`).  Between two passes runs the **keyed return** of the
exposed key (`U4.FamilySelectKeyedRouteStructural`, source `cbp_stock.keyed_route`): its head
`(31, 2, 0)` is the last station's exit, and its launch face is spelled at the **opposite**
parity (`launchSpell side parity key` uses `parityName (!parity)`,
`FamilySelectKeyedRouteStructural.lean:244-252`), so consecutive passes alternate parity:
pass `i` runs at parity `p₀` flipped `i + 1` times (`passParity`), `p₀` SELECT's parity, and
FUP at `passParity p₀ (n + 1)`.

## 2. The phase rows in `U` (§2–3, proved)

`phase_table` (pure): pass `i` writes the header bit and `render c (stage … (i+1))` and ends on
the table key `phaseKid` (the id of `stageKey j n (i+1)`); hence its last station is live and
its final exit is the key's head at `(31, 2, 0)` (`phase_live`, `phase_finalExit`).
`phase_regionalJ`: the row of pass `i`, placed at `u`, moved by an affine frame `F`, renamed by
`f`, runs from its regional cut as a `RegionalDeclRun` in a window `V`, ending with the key's
renamed head the only move inside `V` — under the certificate `CertBF` (temperature one, the
driver's obligations in a source system, the receiver image law; the ALIGN/PACE analogue of
`CertSel`/`OutCert`) and `XSafeBF`.  `phaseSegR` is the row as a `SegJ` piece with the
occupancy/vacancy bookkeeping of `outStationsSegJ`, under the carried table fact
**`PhaseNoChoice`** (no entry of the row has a declared alternative; a finite fact of the
generated option table, stated, not decided).

## 3. The keyed returns and the seams (§4–6)

The return of any key is `R5OutRotated.btermSegR` (the keyed-return route does not depend on
the key except through the renaming `fb`).  Proved, for any certified table and any frame:

* `seam_row_ret`: the exit of a phase row is the entry of its keyed return, in the leg frame
  `legFrame D F u m` (`m + 1` stations), from `RowRetGeom` — itself proved
  (`rowRetGeom`) from the two station-slot codebook facts `GuideSlot`, `BtermClear` of
  `R5OutBtermGeom` and the head guard in `Occ`;
* `seam_ret_row`: the exit of a keyed return is the regional cut of the next BF row in the
  frame `nextFrame Fb w` (17 rows up), with the launch cell and the launch parent proved, and
  carried: `hLU` (the return's launch stand-in is the next row's renamed LU), `RowGuardsIn`
  (the next row's read and exit guards are occupied: written by the previous row), and
  `RowCellsIn` (its cells and final exit are vacant);
* `seam_select_ret`: SELECT's regional exit (`R5SelectRegionalRun.exitJR`) gives the entry of
  the ALIGN keyed return on the whole chain window `V`, given what SELECT's exit cannot know:
  `OffSelectQuiet` (nothing attaches in `V \ VJ`), the return's blockers occupied and its
  cells vacant.  The exit move itself is proved to be the ALIGN key's renamed head at
  `ρ (u + (31, 2, 0))` (`exitMoveJ_eq`).

## Model limits found here

* The FUP and FAN J-forms of the dispatch chain (`R5FamNativeDispatch.fupSegJ`,
  `R5FanStructuralJ2.DispDataS`) are stated in **translated** frames only, while the SELECT row
  of side `d` is placed by the quarter turn `rhoSel D b d`.  So the PACE → FUP seam can only be
  a carried fact (`R5AlignChain.PaceFupSeam`) on sides `d ≠ 0` until FUP has an affine-frame
  form.
* The odd elbowed SELECT tables are pending; nothing here fixes the parity of a table: every
  row takes its table and its certificate as data.

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or a generated table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5AlignPaceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord

/-- The launch face of a keyed-return head (`FamilySelectKeyedRouteStructural.zp`). -/
abbrev KZ : Direction 3 := Tile.Section4.U4.FamilySelectKeyedRouteStructural.zp

/-! ## 1. The pass sequence -/

section Sequence

/-- The key exposed by post-SELECT pass `i` (`i = 0 … n`): `stageKey j n (i + 1)`. -/
abbrev passKey (j n i : ℕ) : Key := stageKey j n (i + 1)

theorem passKey_align {j n i : ℕ} (h : i + 1 ≤ j) : passKey j n i = Key.ALIGN := by
  simp [passKey, stageKey, h]

theorem passKey_pace {j n i : ℕ} (h1 : j < i + 1) (h2 : i + 1 ≤ n) : passKey j n i = Key.PACE := by
  simp [passKey, stageKey, show ¬ i + 1 ≤ j by omega, h2]

/-- **The last post-SELECT pass exposes `OUT`**, the physical `FUP` key. -/
theorem passKey_last (j n : ℕ) (hj : j < n) : passKey j n n = Key.OUT := by
  simp [passKey, stageKey, show ¬ n + 1 ≤ j by omega]

/-- The pass read by post-SELECT pass `i` is ALIGN exactly for `i ≤ j`. -/
theorem stageKey_pass_align {j n i : ℕ} (h : i ≤ j) : stageKey j n i = Key.ALIGN := by
  simp [stageKey, h]

theorem stageKey_pass_pace {j n i : ℕ} (h1 : j < i) (h2 : i ≤ n) : stageKey j n i = Key.PACE := by
  simp [stageKey, show ¬ i ≤ j by omega, h2]

/-- **The number of PACE passes is positive** whenever `j < n`. -/
theorem pace_count_pos {j n : ℕ} (hj : j < n) : 0 < n - j := by omega

/-- The parity of post-SELECT pass `i`: `p₀` (SELECT's parity) flipped `i + 1` times, one flip
per keyed return. -/
def passParity (p₀ : Bool) : ℕ → Bool
  | 0 => !p₀
  | i + 1 => !(passParity p₀ i)

theorem passParity_succ (p₀ : Bool) (i : ℕ) : passParity p₀ (i + 1) = !passParity p₀ i := rfl

/-- Two consecutive post-SELECT passes have opposite parities. -/
theorem passParity_ne (p₀ : Bool) (i : ℕ) : passParity p₀ (i + 1) ≠ passParity p₀ i := by
  rw [passParity_succ]; cases passParity p₀ i <;> decide

end Sequence

/-! ## 2. The phase tables (pure) -/

namespace BFTableJ

variable (T : BFTable)

/-- The driver word of post-SELECT pass `i`. -/
abbrev phaseWord (c : Content) (lv : ℕ × Fin 4) (j i : ℕ) : List (Bool × Bool) :=
  bitsF (render c (stage lv j c.n i))

/-- The id of the key exposed by pass `i`. -/
def phaseKid (j n i : ℕ) : ℕ :=
  if i + 1 ≤ j then T.keyALIGN else if i + 1 ≤ n then T.keyPACE else T.keyFUP

theorem kid_passKey (j n i : ℕ) (hi : i ≤ n) : T.kid (passKey j n i) = some (phaseKid T j n i) := by
  rw [T.kid_stageKey j n (i + 1) (by omega)]
  rfl

/-- The table run of a word of the ALIGN alphabet ends on a key (pure). -/
theorem align_word_table (body : List Sym) (hb : ∀ s ∈ body, s ∈ alignAlphabet)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin)
    (hadm : AdmRun alignStep alignAdm aq0 body) (out : List Sym) (k : Key)
    (hpass : alignPass (body ++ [Sym.E]) = (out, k)) :
    (T.data.tableScan T.alignStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      T.data.keyOK T.kid k (T.data.keyOf (Data.tableRun T.data T.alignStart
        ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data alignStep alignAdm alignAlphabet T.align_scan
    T.align_end T.align_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan alignStep aq0 (body ++ [Sym.E])).1,
      alignKey (scan alignStep aq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, hk⟩

/-- The table run of a word of the PACE alphabet ends on a key (pure). -/
theorem pace_word_table (body : List Sym) (hb : ∀ s ∈ body, s ∈ paceAlphabet)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin)
    (hadm : AdmRun paceStep paceAdm pq0 body) (out : List Sym) (k : Key)
    (hpass : pacePass (body ++ [Sym.E]) = (out, k)) :
    (T.data.tableScan T.paceStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      T.data.keyOK T.kid k (T.data.keyOf (Data.tableRun T.data T.paceStart
        ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data paceStep paceAdm paceAlphabet T.pace_scan
    T.pace_end T.pace_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan paceStep pq0 (body ++ [Sym.E])).1,
      paceKey (scan paceStep pq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, hk⟩

/-- **The table facts of post-SELECT pass `i`** (pure): from `phaseStart j i` on the word of
`stage … i`, the stations write the header bit and `render c (stage … (i+1))`, and the table
run ends on the key id `phaseKid j n i`. -/
theorem phase_table (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    (T.data.tableScan (T.phaseStart j i).val ((true, false) :: phaseWord c (p, s) j i)).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      T.data.keyOf (Data.tableRun T.data (T.phaseStart j i).val
        ((true, false) :: phaseWord c (p, s) j i)) = phaseKid T j c.n i := by
  have hstep := BF.stage_step c hwf p hp1 hpn s j hj i hi
  have hkid := kid_passKey T j c.n i hi
  have hph := render_phRun c hc (stage (p, s) j c.n i) (BF.stage_sstar _ j c.n i)
  by_cases hij : i ≤ j
  · have hkey : stageKey j c.n i = Key.ALIGN := stageKey_pass_align hij
    rw [hkey] at hstep
    have hpass : alignPass (render c (stage (p, s) j c.n i)) =
        (render c (stage (p, s) j c.n (i + 1)), passKey j c.n i) := hstep
    simp only [BFTable.phaseStart, hij, if_true]
    show (T.data.tableScan T.alignStart ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 = _ ∧
      T.data.keyOf (Data.tableRun T.data T.alignStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) = _
    rw [render_eq_rowF c (stage (p, s) j c.n i)] at hpass ⊢
    obtain ⟨hph1, hfin1⟩ := hph
    obtain ⟨hw, hk⟩ := align_word_table T _ (rowF_align c _ (BF.stage_sstar _ j c.n i)
      (BF.stage_bdag_align _ j c.n i hij)) hph1 hfin1 (admRun_rowF_align c _) _ _ hpass
    refine ⟨hw, ?_⟩
    unfold Data.keyOK at hk
    rw [hkid] at hk
    simpa using hk
  · have hkey : stageKey j c.n i = Key.PACE := stageKey_pass_pace (by omega) hi
    rw [hkey] at hstep
    have hpass : pacePass (render c (stage (p, s) j c.n i)) =
        (render c (stage (p, s) j c.n (i + 1)), passKey j c.n i) := hstep
    simp only [BFTable.phaseStart, hij, if_false]
    show (T.data.tableScan T.paceStart ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 = _ ∧
      T.data.keyOf (Data.tableRun T.data T.paceStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) = _
    rw [render_eq_rowF c (stage (p, s) j c.n i)] at hpass ⊢
    obtain ⟨hph1, hfin1⟩ := hph
    obtain ⟨hw, hk⟩ := pace_word_table T _ (rowF_pace c _ (BF.stage_sstar _ j c.n i)) hph1
      hfin1 (admRun_rowF_pace c _) _ _ hpass
    refine ⟨hw, ?_⟩
    unfold Data.keyOK at hk
    rw [hkid] at hk
    simpa using hk

/-- The key of every pass has a live receiver. -/
theorem phaseKid_live (j n i : ℕ) : phaseKid T j n i ∈ T.data.liveKeys := by
  obtain ⟨ha, hp, hf⟩ := T.live
  unfold phaseKid
  split_ifs <;> assumption

/-- **The last station of pass `i` is live.** -/
theorem phase_live (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    T.data.driver.live (T.data.driver.lastStation (T.phaseStart j i) (true, false)
        (phaseWord c (p, s) j i)).1
      (T.data.driver.lastStation (T.phaseStart j i) (true, false) (phaseWord c (p, s) j i)).2 =
      true := by
  rw [Data.live_last_iff T.wf, (phase_table T c hc hwf p hp1 hpn s j hj i hi).2]
  exact phaseKid_live T j c.n i

/-- **The final exit of pass `i` is the head of its key at `(31, 2, 0)`.** -/
theorem phase_finalExit (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    T.data.driver.finalExit (T.phaseStart j i) (true, false) (phaseWord c (p, s) j i) =
      (pos 31 2 0, T.data.head (phaseKid T j c.n i)) := by
  rw [Data.finalExit_eq T.wf, (phase_table T c hc hwf p hp1 hpn s j hj i hi).2]

end BFTableJ

/-! ### The native SELECT argument selects `j < n` -/


/-! ## 3. The phase rows in a joint system -/

section Rows

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open BFTableJ

/-- **The ALIGN/PACE source certificate** (the analogue of `R5SelectCertSel.CertSel` and
`R5OutStationsJ.OutCert` for a certified BF table): temperature one in `U`, the BF driver's
obligations in a source system `S`, and the receiver image law off the exception faces `X`. -/
structure CertBF (T : BFTable) (S : System 3 Label) (f : PTile → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (U : System 3 String) (X : PTile → Direction 3 → Prop) :
    Prop where
  temp : U.temperature = 1
  source : T.data.driver.Obligations S (selIndex S)
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f

/-- SELECT's certificate on a table is the ALIGN/PACE certificate of its base table. -/
theorem certBF_of_certSel {T : BFSelectTable} {S : System 3 Label}
    {f : PTile → PhysicalTile 3 String} {σ : Direction 3 → Direction 3} {U : System 3 String}
    {X : PTile → Direction 3 → Prop} (h : R5SelectCertSel.CertSel T S f σ U X) :
    CertBF T.base S f σ U X :=
  ⟨h.temp, h.source, h.recv⟩

/-- **The source field is a theorem**: in any temperature-one source system on the BF physics
containing the stock, whose other tiles are foreign (`Data.driver_obligations`).  Only the
receiver law `hrecv` in `U` is a real obligation. -/
theorem certBF_of_source (T : BFTable) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : T.data.stock ⊆ S.tileSet) (hfor : T.data.Foreign S)
    {f : PTile → PhysicalTile 3 String} {σ : Direction 3 → Direction 3} {U : System 3 String}
    {X : PTile → Direction 3 → Prop} (hτ : U.temperature = 1)
    (hrecv : ∀ t e, ¬ X t e → incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f) :
    CertBF T S f σ U X :=
  ⟨hτ, Data.driver_obligations T.wf S hS hstock hfor, hrecv⟩

/-- Exception faces face a carried or parent blocker (source frame). -/
def XSafeBF (T : BFTable) (X : PTile → Direction 3 → Prop) : Prop :=
  ∀ s b final, ∀ m ∈ T.data.driver.template s b, ∀ e, X m.1.2 e →
    nbr m.1.1 e ∈ T.data.driver.carried s b final ∪ T.data.driver.parent s b final

/-- **A BF row placed at `u`, moved by the frame `F`, renamed by `f`.** -/
abbrev rowDriver (D : Data) (F : AffineFrame) (u : Position 3)
    (f : PTile → PhysicalTile 3 String) : Driver 3 String :=
  (D.driver.offset u).mapRot F.ρ F.σ f F.L

/-- The offset driver has the source driver's last station. -/
theorem offset_lastStation (D : Data) (u : Position 3) :
    ∀ (w : List (Bool × Bool)) (q : Fin D.n) (b : Bool × Bool),
      (D.driver.offset u).lastStation q b w = D.driver.lastStation q b w
  | [], _, _ => rfl
  | _ :: w, _, _ => offset_lastStation D u w _ _

set_option backward.isDefEq.respectTransparency false in
/-- The final exit of a transported row is the source final exit, moved and renamed. -/
theorem rowDriver_finalExit (D : Data) (F : AffineFrame) (u : Position 3)
    (f : PTile → PhysicalTile 3 String) (s : Fin D.n) (σ : Bool × Bool) (w : List (Bool × Bool)) :
    (rowDriver D F u f).finalExit s σ w =
      mapMoveR F.ρ f (translateMove u (D.driver.finalExit s σ w)) := by
  change mapMoveR F.ρ f (translateMove u (D.driver.exit
    ((rowDriver D F u f).lastStation s σ w).1 ((rowDriver D F u f).lastStation s σ w).2 true)) = _
  rw [Driver.mapRot_lastStation, offset_lastStation]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transported live flag of a row is the source one. -/
theorem rowDriver_live (D : Data) (F : AffineFrame) (u : Position 3)
    (f : PTile → PhysicalTile 3 String) (s : Fin D.n) (σ : Bool × Bool) (w : List (Bool × Bool))
    (h : D.driver.live (D.driver.lastStation s σ w).1 (D.driver.lastStation s σ w).2 = true) :
    (rowDriver D F u f).live ((rowDriver D F u f).lastStation s σ w).1
      ((rowDriver D F u f).lastStation s σ w).2 = true := by
  rw [Driver.mapRot_lastStation, offset_lastStation]
  exact h

/-- The obligations of a transported BF row in `U`, from the certificate. -/
theorem rowDriver_obligations {T : BFTable} {S : System 3 Label} {U : System 3 String}
    {F : AffineFrame} {f : PTile → PhysicalTile 3 String} {X : PTile → Direction 3 → Prop}
    (cert : CertBF T S f F.σ U X) (hX : XSafeBF T X) (u : Position 3) :
    (rowDriver T.data F u f).Obligations U (canonicalIndex U.tileSet) :=
  Driver.Obligations.mapTilesR (cert.source.offset u) U F.ρ F.inj F.σ F.surj F.step f F.L F.lin X
    (by
      intro q b m hm e he
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact cert.recv m0.1.2 e he)
    (by
      intro q b final m hm e he
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      have hx := hX q b final m0 hm0 e he
      simpa only [Driver.offset, translateEntry, translateMove, route_nbr_translate,
        ← Finset.image_union] using Finset.mem_image.mpr ⟨nbr m0.1.1 e, hx, rfl⟩)

/-- The renamed head of the key of pass `i`, at `F.ρ (u + (31, 2, 0))`. -/
def phaseExit (T : BFTable) (F : AffineFrame) (u : Position 3) (f : PTile → PhysicalTile 3 String)
    (j n i : ℕ) : Position 3 × TileType 3 (GluePort String) :=
  (F.ρ (Position.translate u (pos 31 2 0)), f (T.data.head (phaseKid T j n i)))

/-- The exit of the transported row of pass `i` is `phaseExit`. -/
theorem phase_rowExit (T : BFTable) (F : AffineFrame) (u : Position 3)
    (f : PTile → PhysicalTile 3 String) (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ)
    (hp1 : 1 ≤ p) (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    (rowDriver T.data F u f).finalExit (T.phaseStart j i) (true, false) (phaseWord c (p, s) j i) =
      phaseExit T F u f j c.n i := by
  rw [rowDriver_finalExit, phase_finalExit T c hc hwf p hp1 hpn s j hj i hi]
  rfl

/-- **`PhaseNoChoice`** (carried table fact): no entry of the row of pass `i` carries a
declared alternative (the ALIGN/PACE states read with one option; the two-option rows of the
source table are SELECT's take/skip rows). -/
def PhaseNoChoice (T : BFTable) (F : AffineFrame) (u : Position 3)
    (f : PTile → PhysicalTile 3 String) (c : Content) (lv : ℕ × Fin 4) (j i : ℕ) : Prop :=
  ∀ e ∈ (rowDriver T.data F u f).passSchedule (T.phaseStart j i)
    ((true, false) :: phaseWord c lv j i), e.2 = none

end Rows

/-! ## 4. The row → keyed-return frame certificate (any BF data, any affine frame)

The proofs of `R5OutRotated` §3, stated for the BF data `D` of any certified table instead of
`T.base.data` of an OUT table (they use nothing else). -/

section RowGeom

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5OutBtermLiftJ (P sh headCell blockersL cellsM mem_segsC)

variable (D : Data) (F : AffineFrame) (u : Position 3) (f : PTile → PhysicalTile 3 String)

theorem rowDriver_origin (k : ℕ) (p : Position 3) :
    F.ρ (Position.translate (D.driver.origin k) p) =
      Position.translate ((rowDriver D F u f).origin k) (F.ρ p) := by
  have h := Driver.mapRot_origin (D := D.driver.offset u) F.ρ F.σ f F.L F.lin k p
  rwa [Driver.offset_origin] at h

/-- The transported cells of a row. -/
def rowCells (s : Fin D.n) (wd : List (Bool × Bool)) : Set (Position 3) :=
  {q | ∃ e ∈ (rowDriver D F u f).passSchedule s wd, e.1.1 = q}

end RowGeom

/-! ## 5. The seam row → keyed return -/


/-! ## 6. The seam keyed return → next BF row -/

section SeamRetRow

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5OutBtermLiftJ (P sh luEntry luTile toMove tileOf)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port sourceFaces)

/-- **The static entry certificate of a choice row**: its carried guards and launch parent in
`Occ`, its placed cells and final exit in `Vac`, the final exit inside the window, and the
incoming launch move its translated first move. -/
structure ChoiceEntryGeom (Dr : Driver 3 String) (V : Set (Position 3)) (s : Dr.State)
    (σ : Dr.Sym) (w : List Dr.Sym) (Occ Vac : Set (Position 3))
    (launch : Position 3 × TileType 3 (GluePort String)) : Prop where
  carried : ∀ z ∈ Dr.stations s (σ :: w), ∀ q ∈ Dr.carried z.1 z.2.1 z.2.2.isEmpty,
    Position.translate (Dr.origin z.2.2.length) q ∈ Occ
  parent : ∀ q ∈ Dr.parent s σ w.isEmpty, Position.translate (Dr.origin w.length) q ∈ Occ
  placed : ∀ z ∈ Dr.stations s (σ :: w), ∀ m ∈ Dr.placed z.1 z.2.1 z.2.2.length, m.1.1 ∈ Vac
  final : (Dr.finalExit s σ w).1 ∈ Vac
  inside : (Dr.finalExit s σ w).1 ∈ V
  launch_eq : launch = translateMove (Dr.origin w.length) (Dr.first s σ)

/-- **The carried part of the next row's entry** (named): its read and exit guards are in
`Occ` (written by the previous pass: station-slot codebook), its placed cells and final exit in
`Vac`, and its final exit inside the window. -/
structure RowEntryCarried (Dr : Driver 3 String) (V : Set (Position 3)) (s : Dr.State)
    (σ : Dr.Sym) (w : List Dr.Sym) (Occ Vac : Set (Position 3)) : Prop where
  guards : ∀ z ∈ Dr.stations s (σ :: w), ∀ q ∈ Dr.carried z.1 z.2.1 z.2.2.isEmpty,
    Position.translate (Dr.origin z.2.2.length) q ∈ Occ
  placed : ∀ z ∈ Dr.stations s (σ :: w), ∀ m ∈ Dr.placed z.1 z.2.1 z.2.2.length, m.1.1 ∈ Vac
  final : (Dr.finalExit s σ w).1 ∈ Vac
  inside : (Dr.finalExit s σ w).1 ∈ V

end SeamRetRow

/-! ## 7. SELECT's exit → the ALIGN keyed return

The SELECT row of argument `a` in block `b` is the BF row `rowDriver a.T.base.data
(selFrame D b a.d) a.u a.f` (`R5FamNativeSelect.drvJ`, definitionally).  Its declared exit is
the head of the ALIGN key (`exitMoveJ_eq`), i.e. the head of the ALIGN keyed return in the leg
frame `selLeg D b a` (`exitMoveJ_eq_head`).  What SELECT's regional exit `exitJR` cannot know
is the content of the chain window outside SELECT's window `VJ`; `seam_select_ret` names it. -/


end Tile.Section4.Round3.R5AlignPaceJ

#print axioms Tile.Section4.Round3.R5AlignPaceJ.passKey_last
#print axioms Tile.Section4.Round3.R5AlignPaceJ.passParity_ne
#print axioms Tile.Section4.Round3.R5AlignPaceJ.BFTableJ.phase_table
#print axioms Tile.Section4.Round3.R5AlignPaceJ.BFTableJ.phase_live
#print axioms Tile.Section4.Round3.R5AlignPaceJ.BFTableJ.phase_finalExit
#print axioms Tile.Section4.Round3.R5AlignPaceJ.certBF_of_source