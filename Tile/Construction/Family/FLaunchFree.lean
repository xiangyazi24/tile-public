/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FEdgeFree
import Tile.Construction.Labels.WorldAtActCensusFrameZero

/-!
# The fixed F-family pieces of the OUT body are SELECT-inert, except the LFT launch reader

`Tile.Construction.Labels.WorldAtActCensus.LabelInert ℓ`: `ℓ` is prefix-incomparable with
`c43-r1-BF` (so no side-digit BF label) and is none of the sixteen framed `FUP`/`LFT` launch labels
`Tile.Construction.Select.StoreSpelling.launchSet`. This is the label half of `InertMove` for OUT
placements (`Tile.Construction.Labels.WorldAtActCensus.outgoing_inertMove` already proves every cell
condition statically).

**Results** (statements about the fixed component families of `Tile.Construction.Family.F0`, not
about the open OUT contract):

* `trv_inert`, `delay_inert`, `tdm_inert`, `tdn_inert`: every face label of the TRV, DELAY, TDM
  and TDN (legs, stations, routes) components is inert, in every frame (`render` appends the
  frame tag); every face of the odd-frame TDN.12 runtime image is inert too (the runtime branch
  of `f_inert_or_lft`).
* `f_inert_or_lft`: every face label of the installed `.f j` family is inert, or is a label of the
  LFT component (`Tile.Construction.Passes.Lift.CopyFamily.lftFamily`).
* **`.f` is not inert as a whole** (`lft_reader_launch`): the LIFT_1 reader LU at the initial state
  source tile (`Tile.Construction.Passes.Lift.Lft1Reader.readerTile .even initial b .lu`) carries
  `northPortSpell (.lo .even initial 3) = c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]` on its
  `−z` face, which is the side-0 `LFT` launch of `launchSet 0` (stated at the source-tile level;
  its membership in the installed sheared LFT stock is not re-derived here).  It is the receiver of
  the SELECT `bterm` launch, so an LFT head is placed by a `DoneMove` (sender block complete), never
  as an `InertMove`.

**Method**: the five structural traversals of `Tile.Construction.Family.FEdgeFree` (themselves from
`Tile.Construction.Seed.ForeignLabelCensusHard`) with the leaf predicate replaced by `CentreSep` =
BF-incomparable and a prefix of no launch label. A source launch-family cover reduces separation to
fixed FUP/LFT head clashes, uniformly in the side and frame suffix. The LFT traversal is not
re-run (its header port is a launch label).

Checked on the 4.33 overlay: 0 errors, axioms standard.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal heads.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FLaunchFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep)

namespace FLaunchStructuralProof

/-- A head that separates from `c43-r1-BF` (prefix-incomparable) and begins none of the sixteen
framed `FUP`/`LFT` launch labels (`Z10BInert.launchChars`). -/
private def CentreSep (p : String) : Prop :=
  Tile.Construction.Prefix.Q6ECodebook.incomparable Tile.Construction.FrameZero.Z10BInert.bfLit
      p.toList = true ∧
    ∀ L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars, ¬ p.toList <+: L

private instance (p : String) : Decidable (CentreSep p) := by
  unfold CentreSep
  infer_instance

/-- A literal centre-separating head followed by an arbitrary suffix. -/
private def CentreStem (ℓ : String) : Prop :=
  ∃ p rest, CentreSep p ∧ ℓ = p ++ rest

private theorem CentreStem.lit {ℓ : String} (h : CentreSep ℓ) : CentreStem ℓ :=
  ⟨ℓ, "", h, by simp⟩

private theorem CentreStem.append {ℓ : String} (h : CentreStem ℓ) (x : String) :
    CentreStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- The side digit follows this common FUP launch prefix. -/
private def fupLaunchPrefix : String := "c43-r1-FUP"

/-- The unframed LFT launch head depends only on parity. -/
private def lftLaunchHead (par : Bool) : String :=
  if par then "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]"
  else "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]"

/-- The canonical-side source rule is independent of every frame suffix. -/
private def lftLaunchRule (par : Bool) : String :=
  Tile.Construction.Family.SelectKeyedRoute.launchSpell 0 par .bterm

/-- The two literal heads are the rendering of the original source rule. -/
private theorem lftLaunchHead_eq_rule (par : Bool) :
    lftLaunchHead par = lftLaunchRule par := by
  cases par <;> rfl

private theorem fup_launch_prefix (side : Fin 4) (par : Bool) :
    fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup).toList := by
  let q := Tile.Construction.Family.SelectKeyedRoute.parityName (!par)
  let rest := toString side.val ++ ":north[north17[base,lo[" ++ q ++ "," ++ q ++
    ":kFUP.1,3]]]"
  refine ⟨rest.toList, ?_⟩
  rw [← String.toList_append]
  apply congrArg String.toList
  change ("c43-r1-" ++ "FUP") ++ rest = _
  simp [fupLaunchPrefix, rest, q, Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    String.append_assoc]
  simp only [← String.append_assoc, String.reduceAppend]

private theorem bterm_launch_eq (side : Fin 4) (par : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm = lftLaunchHead par := by
  rw [lftLaunchHead_eq_rule]
  rfl

/-- Every launch extends the FUP prefix or one parity-specific LFT head.
The proof eliminates source constructors and preserves an arbitrary frame suffix. -/
private theorem launchChars_prefix_cover (L : List Char)
    (hL : L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars) :
    fupLaunchPrefix.toList <+: L ∨ ∃ par : Bool, (lftLaunchHead par).toList <+: L := by
  rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.launchChars_eq_flatMap] at hL
  obtain ⟨side, _, hside⟩ := List.mem_flatMap.mp hL
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hside
  unfold Tile.Construction.Select.StoreSpelling.launchSet at hs
  obtain ⟨par, _, hmem⟩ := List.mem_flatMap.mp hs
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hmem
  have hk : key = Tile.Construction.Family.SelectKeyedRoute.Key.fup ∨
      key = Tile.Construction.Family.SelectKeyedRoute.Key.bterm := by
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hkey
  rcases hk with rfl | rfl
  · left
    change fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup ++ _).toList
    rw [String.toList_append]
    exact (fup_launch_prefix side par).trans (List.prefix_append _ _)
  · right
    refine ⟨par, ?_⟩
    change (lftLaunchHead par).toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm ++ _).toList
    rw [bterm_launch_eq, String.toList_append]
    exact List.prefix_append _ _

/-- Incomparable prefixes cannot both extend to the same word. -/
private theorem launch_prefix_excluded {p q L : List Char}
    (h : Tile.Construction.Prefix.Q6ECodebook.incomparable p q = true) (hq : q <+: L) : ¬ p <+:
        L := by
  intro hp
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.2

/-- Fixed source heads exclude every side and every appended frame label. -/
private theorem CentreSep.of_clashes {p : String}
    (hbf : Tile.Construction.Prefix.Q6ECodebook.incomparable
        Tile.Construction.FrameZero.Z10BInert.bfLit p.toList = true)
    (hfup : Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList fupLaunchPrefix.toList =
        true)
    (hlft : ∀ par : Bool,
      Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList (lftLaunchRule par).toList =
          true) :
    CentreSep p := by
  refine ⟨hbf, ?_⟩
  intro L hL
  rcases launchChars_prefix_cover L hL with hp | ⟨par, hp⟩
  · exact launch_prefix_excluded hfup hp
  · rw [lftLaunchHead_eq_rule] at hp
    exact launch_prefix_excluded (hlft par) hp

/-- A list-level prefix gives a string-level head. -/
private theorem eq_append_of_prefix {P ℓ : String} (h : P.toList <+: ℓ.toList) :
    ∃ r, ℓ = P ++ r := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

private theorem prefix_lit_append {A B : String} (x : String) (h : A.toList <+: B.toList) :
    A.toList <+: (B ++ x).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

private theorem intercalate_head (s b : String) (l : List String) :
    ∃ r, String.intercalate s (b :: l) = b ++ r := by
  cases l with
  | nil => exact ⟨"", by simp [String.intercalate_singleton]⟩
  | cons c l =>
    exact ⟨s ++ String.intercalate s (c :: l), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

macro "r5fl_stem_tac" : tactic =>
  `(tactic| repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))

/-- Unfold each listed definition wherever it occurs, as often as it occurs. (`simp only` on
these String spellings would realize their equation lemmas, which times out in Lean 4.33.) -/
syntax "r5fl_unfold " "[" ident,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| r5fl_unfold [$ids,*] $[$loc]?) => do
    let ids := ids.getElems
    let mut alt ← `(tactic| fail "r5fl_unfold: nothing to unfold")
    for id in ids.reverse do
      alt ← `(tactic| first | unfold $id:ident $[$loc]? | $alt:tactic)
    `(tactic| repeat $alt:tactic)

/-! ## Structural source traversals

The next four namespaces retain the constructor walks of Hard.lean. Their
new leaf obligations are all `CentreSep`, including the rename-stable heads
in the LFT copy spelling.
-/

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
private def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
private def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

private theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

private theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

private theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

private theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

private theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-! ## TRAVEL label spellings -/

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
private theorem trv_name (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  apply eq_append_of_prefix
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact prefix_lit_append _ (by decide : ("TRV.":String).toList <+:
                                          ("TRV.q":String).toList)
  | header m => cases m <;> decide
  | final key =>
    exact prefix_lit_append _ (by decide : ("TRV.":String).toList <+: ("TRV.END.":String).toList)

private theorem trv_northPort_stem (g : NorthPort) : CentreStem (northPortSpell g) := by
  cases g
  case lo p s n =>
    obtain ⟨r, hr⟩ := trv_name s
    unfold northPortSpell northBase Tile.Construction.Travel.TrvSpelling.sourceStateName
    dsimp only
    rw [hr]
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  all_goals ((try simp only [← String.append_assoc]) <;>
    r5fl_unfold [northPortSpell, northBase] <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])) <;>
    (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
private theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : CentreStem (guidePortSpell p next g) := by
  cases g <;>
    ((try simp only [← String.append_assoc]) <;>
    r5fl_unfold [guidePortSpell] <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])) <;>
    (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    CentreStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;>
    r5fl_unfold [resetStartSpell] <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (resetStart p k) := by
  ((try simp only [← String.append_assoc]) <;>
    r5fl_unfold [resetStart] <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
private theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (routeLabel k family fields) := by
  ((try simp only [← String.append_assoc]) <;> r5fl_unfold
                                                  [routeLabel,
                                                  keyed] <;> (try dsimp only) <;> (try simp only [←
      String.append_assoc]))
  repeat (first | exact CentreStem.lit h | apply CentreStem.append)

private theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [tailEdge, routeLabel, keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))
private theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (tailFork p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
private theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (b : Bool) :
    CentreStem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
private theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    CentreStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [lowerEdge, routeLabel, keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))
private theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westIn p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
private theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [westEdge, routeLabel, keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))
private theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westArrive p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
private theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (upperStart p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
private theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [headEdge, routeLabel, keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
private theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (nextLaunch p k) := by
  cases k <;> cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl
open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore
  Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide
      Tile.Construction.Travel.TrvStation

private theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

private theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

private theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

private theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

private theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

private theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

private theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

private theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

private theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

private theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
private theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

/-! ## TRAVEL keyed return routes -/

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

private theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

private theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

private theorem trv_twoTile_stem (a b : String) (ha : CentreStem a) (hb : CentreStem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

private theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

private theorem trv_threeTile_stem (a b c : String) (ha : CentreStem a) (hb : CentreStem b)
    (hc : CentreStem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
private theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
private theorem trv_stem :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open Tile.Construction.Passes.Delay.Core

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
private theorem dly_name (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  apply eq_append_of_prefix
  unfold Tile.Construction.Passes.Delay.Control.stateName
  split
  · exact prefix_lit_append _ (by decide : ("DLY.":String).toList <+: ("DLY.I":String).toList)
  · simp only [String.toList_append, List.append_assoc]
    exact (by decide : ("DLY.":String).toList <+: ("DLY.O":String).toList).trans
      (List.prefix_append _ _)

private theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port
    case lo p s n =>
      obtain ⟨r, hr⟩ := dly_name s
      r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName]
      (try dsimp only)
      rw [hr]
      cases p <;> (simp only [← String.append_assoc]; (repeat (first
          | exact CentreStem.lit (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
          | apply CentreStem.append)))
    all_goals
      (r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.northBase] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | guide μ p next port =>
    cases port <;>
      (r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | excursion μ p k port =>
    r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    (try dsimp only)
    exact CentreStem.lit (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
  | resetStart μ p token =>
    (r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc]))
    (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | route μ p k port =>
    cases port <;>
      (r5fl_unfold [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> (repeat (first
            | exact CentreStem.lit (by
                exact CentreSep.of_clashes (by decide) (by decide)
                  (by intro par; cases par <;> decide))
            | apply CentreStem.append))
  | gate μ p =>
    cases μ <;> cases p <;> exact CentreStem.lit (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
private theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


end FLCTrv





/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared
keyed return route) begins with a separating literal stem in the sense of
`CentreStem`.  The proof is structural: each label constructor of the TDM source
grammar is shown to begin with one of the literals
`c43-r1-north[`, `c43-r1-guide-in[`, `c43-r1-edge[`, `c43-r1-guide-fork[`,
`c43-r1-shear[`, `c43-r1-reset-…`, and each tile constructor is shown to
place only such labels on its faces.  No stock or index type is enumerated.
-/


namespace FLCTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-! ## Label constructors -/

private theorem modeSpell_stem {a : String} (h : CentreStem a) (μ : Mode) :
    CentreStem (modeSpell μ a) :=
  h.append _

/-- A north17 label of a family other than `lo` separates by its family head. -/
private theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact CentreStem.lit hf | apply CentreStem.append)

/-- The `lo` family: the head runs through the TDM state name `…:kTDM.`. -/
private theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : family = "lo" ∨ CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) := by
  rcases hf with rfl | hf
  · obtain ⟨r, hr⟩ := intercalate_head "," (Tile.Construction.Passes.Tdm.North.stateName j p) fields
    unfold Tile.Construction.Passes.Tdm.North.localLab Tile.Construction.Passes.Tdm.North.baseLab
        Tile.Construction.Passes.Tdm.North.rawLab
    apply modeSpell_stem
    rw [String.intercalate_cons_cons, hr]
    unfold Tile.Construction.Passes.Tdm.North.stateName passName
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  · exact baseLab_stem _ _ _ hf

private theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

private theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    CentreStem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
        localLab_stem _ _ _ _ _ (Or.inl rfl)

private theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdm.North.sa j μ p b) :=
        localLab_stem _ _ _ _ _ (Or.inr (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide)))

private theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : CentreStem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    CentreStem (guidePortSpell j p g) := by
  cases g <;> (r5fl_unfold [guidePortSpell] <;> (try dsimp only)) <;> (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem shearSpelling_stem (c : String) (k : Nat) :
    CentreStem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · cases μ <;> cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
private def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

private theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

private theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : CentreStem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

private theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

private theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

private theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

private theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, CentreStem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

private theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n)) (hg : CentreStem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
private def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L,
    TileStem m.2

private theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

private theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

private theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

private theorem MovesStem.map {α : Type} (L : List α)
    (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

private theorem MovesStem.flatMap {α : Type} (L : List α)
    (f : α → List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "r5fl_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by first | exact Or.inl rfl | exact Or.inr (by decide))
    | exact transitionLab_stem _ _ _ _ _ _ (by decide)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "r5fl_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | r5fl_lab_tac))

/-- Peel a list of placed tiles. -/
macro "r5fl_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; r5fl_tile_tac)))

/-! ## Station -/

private theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
   
        | exact localLab_stem _ _ _ _ _ (by first
        | exact Or.inl rfl
        | exact Or.inr (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide)))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

private theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
    · dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

private theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )
  · split <;> (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )

private theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

private theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

private theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

private theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

private theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

private theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

private theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

private theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append))

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "r5fl_route_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       r5fl_stem_tac))

private theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))

private theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

private theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
private theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h


end FLCTdm


/-! ### Component `TDN` (separating stems on every face) -/
/-! # Separating stems for the R5 F0 TDN component

Every face label of every tile of the F0 TDN component
(`Tile.Construction.Family.F0Tdn.componentFamily`: the sheared copy stations, the
63-cell guide, the decision fork and the keyed return route) begins with a
separating literal stem in the sense of `CentreSep`.

All TDN spellings are source formulas whose head is one of the literals
`c43-r1-north[north17[base,` (the `northBase` wrapping of every station
label, including `lo` launches and the pass-12 `Q6SER` launch),
`c43-r1-north[north17[bridge,` (cut bridges), `c43-r1-shear[tdn,` (outer
shear chains), `c43-r1-guide-in[`, `c43-r1-edge[guide,`, `c43-r1-guide-fork[`,
`c43-r1-reset-start[`, and `c43-r1-<family>` for the keyed route families
`edge`, `reset-tail-fork`, `reset-lower`, `reset-west-in`, `reset-arrive`,
`reset-upper`.  Each displayed head is prefix-incomparable with
`c43-r1-R5-centre-port[`.

The proof is structural: a tile predicate `TS` ("every present face is
`CentreStem`") is closed under the tile constructors (`tile2`, `tile3`, `withFace`,
`serialTile`, `if`), and each source generator is walked by its definition.
-/


namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
private def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → CentreStem l

/-- An optional face value is absent or a stemmed label. -/
private def OS (v : Option String) : Prop := ∀ l, v = some l → CentreStem l

private theorem OS_none : OS none := fun _ h => by cases h

private theorem OS_some {g : String} (h : CentreStem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

private theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

private theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

private theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
private theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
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

/-! ## Label stems -/

private theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : CentreStem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo northBase Tile.Construction.Passes.Tdn.Core.stateName
      Tile.Construction.Passes.Tdn.Core.passName
  cases p <;> (simp only [← String.append_assoc]; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append)))

private theorem q6serLaunch_stem (p : Parity) : CentreStem (q6serLaunch p) := by
  cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem nextLaunch_stem (j : Pass) (p : Parity) : CentreStem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

private theorem shear_stem (crossed : String) (k : Nat) : CentreStem (shearSpelling crossed k) := by
  unfold shearSpelling; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem guideIn_stem (j : Pass) (p : Parity) : CentreStem (guideIn j p) := by
  unfold guideIn; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) :
    CentreStem (guideEdge j p k) := by
  unfold guideEdge; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem guideFork_stem (j : Pass) (p : Parity) : CentreStem (guideFork j p) := by
  unfold guideFork; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem resetStart_stem (j : Pass) (p : Parity) : CentreStem (resetStart j p) := by
  unfold resetStart; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem baseLab_stem (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab Tile.Construction.Passes.Tdn.Station.rawLab
      northBase
  simp only [← String.append_assoc]
  repeat (first | exact CentreStem.lit hf | apply CentreStem.append)

private theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (hf : family = "lo" ∨ CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  rcases hf with rfl | hf
  · obtain ⟨r, hr⟩ := intercalate_head "," (Tile.Construction.Passes.Tdn.Core.stateName j p) fields
    unfold Tile.Construction.Passes.Tdn.Station.localLab
        Tile.Construction.Passes.Tdn.Station.baseLab Tile.Construction.Passes.Tdn.Station.rawLab
      northBase
    rw [String.intercalate_cons_cons, hr]
    unfold Tile.Construction.Passes.Tdn.Core.stateName Tile.Construction.Passes.Tdn.Core.passName
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  · unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _ hf

private theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _ hf

private theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _ (Or.inr (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide)))

private theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
private theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((CentreStem.lit h).append _).append _).append _).append _).append _

private theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [Tile.Construction.Passes.Tdn.Route.tailEdge,
        Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem tailFork_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [Tile.Construction.Passes.Tdn.Route.lowerEdge,
        Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem westIn_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [Tile.Construction.Passes.Tdn.Route.westEdge,
        Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

private theorem westArrive_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem upperStart_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

private theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    r5fl_unfold [Tile.Construction.Passes.Tdn.Route.headEdge,
        Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed] <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- Close every `CentreStem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "r5fl_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by first | exact Or.inl rfl | exact Or.inr (by decide))
      | exact transitionLab_stem _ _ _ _ _ (by decide)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

open Tile.Construction.Passes.Tdn.Station in
private theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h
        | h
        | h
        | h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
     
          | exact localLab_stem _ _ _ _ (by first
          | exact Or.inl rfl
          | exact Or.inr (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide)))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
    · rcases hfinish with h
        | h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))
  · split
    · exact transitionLab_stem _ _ _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
private theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · subst hm; (try dsimp only); (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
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
private theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
private theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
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
      | (apply patchLo3_TS; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
private theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

private theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

private theorem stationBridge_TS
    (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;>
    split <;>
    simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;>
    (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Guide and fork -/

private theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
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
      cases g <;>
        (r5fl_unfold [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;>
        (try dsimp only)) <;>
        (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

private theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Keyed return route -/

open Tile.Construction.Passes.Tdn.Route in
private theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
private theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> ((try simp only [baseTile,
                  clearAndSet]) <;> r5fl_unfold
                                      [shearLabel] <;> (try
                                                          dsimp only) <;> (try simp only [baseTile,
                  clearAndSet])) <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
private theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> (repeat (with_reducible
            first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Assembly -/

private theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

private theorem component_stock_TS :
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

end TdnStem

/-- **TDN stems.** Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route)
begins with a separating literal stem.  Proof: each generator index produces a
stock tile, and every stock tile satisfies `TdnStem.TS` by the structural walk
above. -/
private theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h


end FLCTdn

/-! ## Installed family, including the odd-frame runtime extension -/

open Tile.Construction.Family.F0TaggedCore

private theorem render_stem {g : FGlue} (h : CentreStem g.1) :
    CentreStem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- A label with a separating head is inert. -/
theorem CentreStem.inert {ℓ : String} (h : CentreStem ℓ) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  have hp : p.toList <+: (p ++ rest).toList := ⟨rest.toList, String.toList_append.symm⟩
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h1
  refine ⟨fun hb => ?_, fun i hl => ?_⟩
  · rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.bfLit_eq] at hb
    rcases List.prefix_or_prefix_of_prefix hb hp with h' | h'
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.1
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.2
  · have hc := Tile.Construction.Labels.WorldAtActCensusFrameZero.launch_chars i _ hl
    exact h2 _ hc hp

/-- **TRV is inert** (every frame). -/
theorem trv_inert (j : Fin 4) (k : Tile.Construction.Travel.TrvFamily.trvFamily.Index)
    (d : Direction 3) (s : String)
    (hs : Tile.Construction.Travel.TrvFamily.trvFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTrv.trv_stem k _ s hs)).inert

/-- **DELAY is inert** (every frame). -/
theorem delay_inert (j : Fin 4) (k : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index)
    (d : Direction 3)
    (a : Tile.Construction.Passes.Delay.Core.Label) (ha :
        Tile.Construction.Passes.Delay.Inventory.delayFamily.gen k d = some a) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (Tile.Construction.Family.F0DelayTagged.taggedSpell a))) :=
  (render_stem (g := (FrameAction.standard String).rotLabel j
      (Tile.Construction.Family.F0DelayTagged.taggedSpell a)) (FLCTrv.delay_stem k _ a ha)).inert

/-- **TDM is inert** (every frame). -/
theorem tdm_inert (j : Fin 4) (k : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index)
    (d : Direction 3)
    (s : String) (hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTdm.tdm_stem k _ s hs)).inert

/-- **TDN (legs, stations, routes) is inert** (every frame). -/
theorem tdn_inert (j : Fin 4) (k : Tile.Construction.Family.F0Tdn.componentFamily.Index)
    (d : Direction 3)
    (s : String) (hs : Tile.Construction.Family.F0Tdn.componentFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTdn.tdn_stem k _ s hs)).inert

end FLaunchStructuralProof

end Tile.Construction.Family.FLaunchFree

#print axioms Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.trv_inert
#print axioms Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.delay_inert
#print axioms Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.tdm_inert
#print axioms Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.tdn_inert
