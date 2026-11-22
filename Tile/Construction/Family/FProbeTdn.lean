/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeHeadsL
import Tile.Construction.Family.ProbeTailOwnStrings

/-!
# F source exclusion against the combined PROBE/reset/CHAIN heads: the TDN component

`tdn_source_exclusion`: every face label of every tile of the R5 F0 TDN component
(`Tile.Construction.Family.F0Tdn.componentFamily`: sheared copy stations with their bridges, the
63-cell guide, the decision fork and the keyed return route) satisfies
`Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
Tile.Construction.Family.ProbeTailFCombinedTransport.heads`, the TDN producer of
`Tile.Construction.Family.ProbeTailFSourceExclusion.source_ok_of_components`.

Two leaf kinds (the walk is that of `Tile.Construction.Family.OwnedFamFTdn`):

* **stem** (`Stem.ok`): the station, bridge, guide, fork, reset-start, launch and shear labels
  begin with a literal prefix-incomparable with every head.  At both parities the literal runs
  through the pass root `T` of `TDN.<n>` (or the key `TDN<n>`/`Q6SER-land`), against the root
  `PROBE6.` / the reset tokens `continue`, `terminal`, `dormant-PROBE6.` of the heads.
* **keyed** (`keyed_ok`): the keyed route labels `c43-r1-edge[tail,…]#TDN<n>` share their
  prefix with the PROBE reset heads `HReset`, so they use the unframed nonclosed branch on the
  literal key suffix (`Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK`).

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

open Lean Elab Tactic in
/-- Succeeds exactly when the argument of the goal is syntactically an append. -/
elab "fq_is_append" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp && t.appArg!.isAppOf ``HAppend.hAppend do
    throwError "fq_is_append: the argument is not an append"

/-- Peel a left-associated spelling down to its head literal; never unfold a literal. -/
macro "fq_peel" : tactic =>
  `(tactic| repeat (first
      | exact Stem.lit (by fpl_stem_lit)
      | (fq_is_append; apply Stem.append)))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fq_fold" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); fq_peel))

/-! ## Tile-level closure -/

/-- Every present face of the tile carries an `OK` label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → OK l

/-- An optional face value is absent or `OK`. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → OK l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : OK g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label leaves -/

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) = "TDN." by decide]⟩

/-- Unfolded TDN spelling with a decided parity: substitute the pass-name root, fold, peel. -/
macro "tdn_fold" ht:ident : tactic =>
  `(tactic| (simp only [Tile.Construction.Passes.Tdn.Core.parityName, $ht:ident, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
      String.reduceAppend]; fq_peel))

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName]; tdn_fold ht)

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; fq_fold

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; tdn_fold ht)

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; tdn_fold ht)

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; tdn_fold ht)

/-- The key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem keyName_root (j : Pass) : (∃ r, keyName j = "T" ++ r) ∨ keyName j = "Q6SER-land" := by
  unfold keyName
  split
  · exact Or.inl ⟨"DN" ++ toString (j.val + 1), by
      rw [← String.append_assoc, show ("T" ++ "DN" : String) = "TDN" by decide]⟩
  · exact Or.inr rfl

/-- The reset start at either parity: the key root `T`, or the literal `Q6SER-land`. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  rcases keyName_root j with ⟨t, ht⟩ | ht <;>
    cases p <;> (dsimp only [resetStart]; tdn_fold ht)

/-- The gate launch after a pass, or the Q6SER HEAD launch on pass twelve. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       fq_peel)

/-- A TDN station label: `north17[base,<family>[<p>,<p>:kTDN.…` at either parity `p`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family
        (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.baseLab northBase
      Tile.Construction.Passes.Tdn.Station.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) :=
  localLab_stem _ _ _ _ (by fpl_pre_tac) (by fpl_pre_tac)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdn.Station.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdn.Core.stateName]
     tdn_fold ht)

/-- The literal key suffix `#TDN<n>` / `#Q6SER-land`: last character not `]`, second-to-last
not `F`. -/
theorem keySuffix_facts (j : Pass) :
    2 ≤ ("#" ++ keyName j).toList.length ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult ("#" ++ keyName j) ≠ some 'F' ∧
      Tile.Construction.Family.ProbeTailOwnStrings.lastChar ("#" ++ keyName j) ≠ some ']' := by
  fin_cases j <;> decide

/-- **A keyed route label is `OK`** on the unframed nonclosed branch of its key suffix,
whatever its (possibly reset-head) prefix and fields. -/
theorem keyed_ok (j : Pass) (base : String) : OK (Tile.Construction.Passes.Tdn.Route.keyed j
    base) := by
  obtain ⟨h1, h2, h3⟩ := keySuffix_facts j
  unfold Tile.Construction.Passes.Tdn.Route.keyed
  rw [String.append_assoc]
  exact Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK H base _ h1 h2 h3

theorem routeLabel_ok (j : Pass) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel
  exact keyed_ok j _

theorem tailEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := routeLabel_ok _ _ _
theorem tailFork_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.tailFork j p) := routeLabel_ok _ _ _
theorem lowerStart_ok (j : Pass) (p : Parity) (f : Bool) :
    OK (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) := routeLabel_ok _ _ _
theorem lowerEdge_ok (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := routeLabel_ok _ _ _
theorem westIn_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.westIn j p) := routeLabel_ok _ _ _
theorem westEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := routeLabel_ok _ _ _
theorem westArrive_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.westArrive j p) := routeLabel_ok _ _ _
theorem upperStart_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.upperStart j p) := routeLabel_ok _ _ _
theorem headEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := routeLabel_ok _ _ _

/-- Close every `OK`/`TS`/`OS` goal built from the TDN constructors. -/
macro "tdn_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact (lo_stem _ _ _).ok
      | exact (shear_stem _ _).ok
      | exact (guideIn_stem _ _).ok
      | exact (guideEdge_stem _ _ _).ok
      | exact (guideFork_stem _ _).ok
      | exact (resetStart_stem _ _).ok
      | exact (nextLaunch_stem _ _).ok
      | exact (localLab_stem _ _ _ _ (by fpl_pre_tac) (by fpl_pre_tac)).ok
      | exact (transitionLab_stem _ _ _ _ _ (by fpl_pre_tac) (by fpl_pre_tac)).ok
      | exact (sa_stem _ _ _).ok
      | exact (bridgeLab_stem _ _ _ _ _).ok
      | exact tailEdge_ok _ _ _
      | exact tailFork_ok _ _
      | exact lowerStart_ok _ _ _
      | exact lowerEdge_ok _ _ _ _
      | exact westIn_ok _ _
      | exact westEdge_ok _ _ _
      | exact westArrive_ok _ _
      | exact upperStart_ok _ _
      | exact headEdge_ok _ _ _
      | assumption))

/-! ## Stations -/

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;>
    tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> tdn_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    tdn_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;>
        tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact (transitionLab_stem _ _ _ _ _ (by fpl_pre_tac) (by fpl_pre_tac)).ok
  · split
    · exact (transitionLab_stem _ _ _ _ _ (by fpl_pre_tac) (by fpl_pre_tac)).ok
    · exact (lo_stem _ _ _).ok

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
  · subst hm; (try dsimp only); tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; tdn_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; tdn_ts_tac)

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  tdn_ts_tac

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> tdn_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> tdn_ts_tac

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  tdn_ts_tac

/-! ## Keyed return route -/

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _).ok (tailEdge_ok _ _)
        (fun d g h => by cases h; exact tailFork_ok _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_ok _ _ _) (lowerEdge_ok _ _ _)
        (fun d g h => by cases h; exact westIn_ok _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_ok _ _ _) (lowerEdge_ok _ _ _)
        (fun d g h => by cases h; exact westIn_ok _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_ok _ _) (headEdge_ok _ _)
        (fun d g h => by cases h; exact (nextLaunch_stem _ _).ok)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact (shear_stem _ _).ok
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> tdn_ts_tac

/-! ## Assembly -/

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end FTdn

/-- **TDN source exclusion.** Every face label of every tile of the R5 F0 TDN component meets
the combined PROBE/reset/CHAIN source grammar `SourceOK heads`: a separated literal prefix, or
(keyed route labels) an unframed nonclosed key suffix. -/
theorem tdn_source_exclusion :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) := by
  intro i e l h
  exact FTdn.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.tdn_source_exclusion
